;   Copyright (c) 2026 Christian Weilbach. All rights reserved.
;   The use and distribution terms for this software are covered by the
;   Eclipse Public License 1.0 (http://opensource.org/licenses/eclipse-1.0.php)
;   which can be found in the file epl-v10.html at the root of this distribution.
;   By using this software in any fashion, you are agreeing to be bound by
;   the terms of this license.
;   You must not remove this notice, or any other, from this software.

(ns build
  "Build the EPL-1.0 CljCore module, org.replikativ/ansatz-clj-core. The jar ships the
   sources and resources (no AOT: CljCore loads lazily, see doc/clj-core-design.md) and the
   licence files; its POM depends on org.replikativ/ansatz at the same coordinated version.
   Run from modules/clj-core."
  (:require [clojure.tools.build.api :as b]
            [clojure.edn :as edn]
            [clojure.java.io :as io])
  (:import [java.security MessageDigest]
           [java.util.zip ZipFile]))

(def lib 'org.replikativ/ansatz-clj-core)
(def class-dir "target/classes")
(def jar-file "target/ansatz-clj-core.jar")
(def receipt-file "target/release.edn")
(def licence-files ["LICENSE" "NOTICE" "epl-v10.html"])

(defn coordinated-version
  "Same git-count version rule as the root build (and modules/lean-jvm)."
  []
  (format "0.2.%s" (b/git-count-revs {:dir "../.."})))

(defn- need [ok message data]
  (when-not ok (throw (ex-info message (assoc data :stage :clj-core-release)))))

(defn- check-version! [version]
  (need (and (string? version) (re-matches #"0\.2\.[0-9]+" version))
        "Expected the coordinated root release version 0.2.<git-count>" {:version version})
  version)

(defn- allowed-entry?
  "The jar holds CljCore's namespaces and resources, the licence files and the Maven metadata."
  [entry]
  (or (re-matches #"META-INF/.*" entry)
      (contains? (set licence-files) entry)
      (= "ansatz/" entry)
      (re-matches #"ansatz/(clj_core\.clj|clj_core/.*)" entry)))

(defn- jar-entries [path]
  (with-open [z (ZipFile. (io/file path))]
    (mapv #(.getName ^java.util.zip.ZipEntry %) (enumeration-seq (.entries z)))))

(defn check-jar
  "The built jar holds only CljCore and its licence files (and its LICENSE/NOTICE in META-INF)."
  [_]
  (let [entries (jar-entries jar-file)
        stray (remove allowed-entry? entries)]
    (need (empty? stray) "Unexpected entries in the CljCore jar" {:entries stray})
    (doseq [f licence-files]
      (need (some #{f} entries) "A licence file is missing from the CljCore jar" {:file f})
      (need (some #{(str "META-INF/" f)} entries) "A licence file is missing from META-INF" {:file f}))
    (need (some #{"ansatz/clj_core/prelude.edn"} entries) "The prelude is missing" {})
    {:jar jar-file :entries (count entries)}))

(defn jar
  "Build target/ansatz-clj-core.jar at `:version` (default: the coordinated version)."
  [{:keys [version]}]
  (let [version (check-version! (or version (coordinated-version)))
        basis (b/create-basis {:project "deps.edn"})
        ;; the published POM names Ansatz by its Maven coordinate, never the local checkout
        pom-basis (assoc basis :libs {'org.clojure/clojure {:mvn/version "1.12.0"}
                                      'org.replikativ/ansatz {:mvn/version version}})]
    (b/delete {:path "target"})
    (b/copy-dir {:src-dirs ["src" "resources"] :target-dir class-dir})
    (doseq [f licence-files]
      (b/copy-file {:src f :target (str class-dir "/" f)})
      (b/copy-file {:src f :target (str class-dir "/META-INF/" f)}))
    (b/write-pom {:class-dir class-dir :lib lib :version version :basis pom-basis :src-dirs ["src"]
                  :scm {:url "https://github.com/replikativ/ansatz"
                        :connection "scm:git:git://github.com/replikativ/ansatz.git"
                        :developerConnection "scm:git:ssh://git@github.com/replikativ/ansatz.git"
                        :tag (str "v" version)}
                  :pom-data [[:description "CljCore: a kernel model of Clojure's core language for Ansatz (EPL-1.0 module)"]
                             [:url "https://github.com/replikativ/ansatz/tree/main/modules/clj-core"]
                             [:licenses [:license [:name "Eclipse Public License 1.0"]
                                         [:url "https://www.eclipse.org/legal/epl-v10.html"]]]
                             [:developers [:developer [:id "whilo"] [:name "Christian Weilbach"]]]]})
    (b/jar {:class-dir class-dir :jar-file jar-file})
    (check-jar nil)
    {:jar jar-file :version version}))

(defn- sha256 [path]
  (let [d (MessageDigest/getInstance "SHA-256")]
    (.update d (java.nio.file.Files/readAllBytes (.toPath (io/file path))))
    (apply str (map #(format "%02x" (bit-and 255 %)) (.digest d)))))

(defn- describe [version]
  (let [pom-file (b/pom-path {:lib lib :class-dir class-dir})]
    {:schema "ansatz-clj-core-release/1" :coordinate lib :version version
     :jar {:path jar-file :sha256 (sha256 jar-file)}
     :pom {:path pom-file :sha256 (sha256 pom-file)}}))

(defn prepare-release
  "Build the jar and write a receipt of its exact bytes (target/release.edn). No deployment."
  [options]
  (let [{:keys [version]} (jar options)
        receipt (describe version)]
    (spit receipt-file (str (pr-str receipt) "\n"))
    receipt))

(defn deploy-prepared
  "Deploy exactly the bytes recorded by prepare-release, at the expected `:version`. Does not
   rebuild."
  [{:keys [version]}]
  (check-version! version)
  (let [receipt (edn/read-string (slurp receipt-file))]
    (need (= "ansatz-clj-core-release/1" (:schema receipt)) "Unknown release receipt schema" {})
    (need (= version (:version receipt)) "Expected coordinated release version differs"
          {:expected version :receipt (:version receipt)})
    (need (= receipt (describe version)) "Prepared release bytes changed" {})
    (check-jar nil)
    ((requiring-resolve 'deps-deploy.deps-deploy/deploy)
     {:installer :remote :artifact (get-in receipt [:jar :path]) :pom-file (get-in receipt [:pom :path])})
    receipt))

import Malgo.Core.Prelude

/-! Small deterministic source digest used for `.mlgi` freshness checks.

FNV-1a over the UTF-8 bytes of the source text. This is not a security
mechanism; it only needs to be stable across runs and change when the
source changes. -/

namespace Malgo

def sourceDigest (text : String) : String :=
  let bytes := text.toUTF8
  let h := bytes.foldl
    (fun h b => (h ^^^ UInt64.ofNat b.toNat) * 0x100000001b3)
    0xcbf29ce484222325
  toString h.toNat

/-- Digest of a module's `.mlgi` freshness closure: its own source text plus
the `(module name, source digest)` pairs of all its dependencies, sorted by
name. Including dependency digests keeps an unchanged module's `.mlgi` from
being reused after an imported module changes. -/
def interfaceDigest (text : String) (deps : List (String × String)) : String :=
  let entries := sortAssocAscending deps
  let payload := entries.foldl (init := "mlgi-v1\n" ++ sourceDigest text)
    (fun acc (name, digest) => acc ++ "\n" ++ name ++ ":" ++ digest)
  sourceDigest payload

#guard sourceDigest "abc" == "16654208175385433931"
#guard sourceDigest "abc" != sourceDigest "abd"
#guard interfaceDigest "x" [("b", "2"), ("a", "1")] ==
  interfaceDigest "x" [("a", "1"), ("b", "2")]
#guard interfaceDigest "x" [("a", "1")] !=
  interfaceDigest "x" [("a", "2")]

end Malgo

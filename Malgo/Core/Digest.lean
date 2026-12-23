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

#guard sourceDigest "abc" == sourceDigest "abc"
#guard sourceDigest "abc" != sourceDigest "abd"

end Malgo

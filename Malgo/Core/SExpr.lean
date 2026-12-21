import Malgo.Data.ShowFloat

/-! S-expression rendering uses two-space swing indentation and an 80-column
line width. A list breaks when its flat width plus ambient indentation
exceeds that limit. Golden files pin this output byte-for-byte. -/

namespace Malgo

/-- Readable names for control characters with codes from 0 through 31. -/
private def asciiTab : Array String :=
  #["NUL", "SOH", "STX", "ETX", "EOT", "ENQ", "ACK", "BEL",
    "BS", "HT", "LF", "VT", "FF", "CR", "SO", "SI",
    "DLE", "DC1", "DC2", "DC3", "DC4", "NAK", "SYN", "ETB",
    "CAN", "EM", "SUB", "ESC", "FS", "GS", "RS", "US"]

/-- Escape a character for use in an s-expression atom. -/
def showLitChar (c : Char) : String :=
  let n := c.toNat
  if n > 127 then "\\" ++ toString n
  else if n == 127 then "\\DEL"
  else if c == '\\' then "\\\\"
  else if n >= 32 then String.singleton c
  else if c == '\x07' then "\\a"
  else if c == '\x08' then "\\b"
  else if c == '\x0c' then "\\f"
  else if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c == '\x0b' then "\\v"
  else "\\" ++ asciiTab[n]!

inductive Atom where
  | symbol (s : String)
  | int (n : Int) (suffix : Option String)
  | float (n : Float32)
  | double (n : Float)
  | char (c : Char)
  | str (s : String)
  deriving BEq, Repr

-- Float literals use the shared shortest-decimal renderers so all output
-- paths produce the same representation.

namespace Atom

/-- `atomToText`. -/
def render : Atom → String
  | .symbol t => t
  | .int n none => toString n
  | .int n (some t) => toString n ++ "_" ++ t
  | .float n => showFloat32 n ++ "_f32"
  | .double n => showFloat n ++ "_f64"
  | .char c => "'" ++ showLitChar c ++ "'"
  | .str t => "\"" ++ String.join (t.toList.map showLitChar) ++ "\""

instance : Coe String Atom := ⟨.symbol⟩

end Atom

/-- S-expressions restricted to proper lists. -/
inductive SExpr where
  | atom (a : Atom)
  | list (xs : List SExpr)
  deriving BEq, Repr, Inhabited

namespace SExpr

/-- Intermediate layout data for a proper list. `contentWidth` is the flat
width of the head, items, and separating spaces, excluding parentheses. -/
private inductive Inter where
  | atom (text : String)
  | list (contentWidth : Nat) (head : Inter) (items : Array Inter)
  | empty

private instance : Inhabited Inter := ⟨.empty⟩

/-- Flat width including parentheses. Atom width is its codepoint count. -/
private def Inter.width : Inter → Nat
  | .atom t => t.length
  | .empty => 2
  | .list w _ _ => w + 2

private def toInter : SExpr → Inter
  | .atom a => .atom a.render
  | .list [] => .empty
  | .list (x :: xs) =>
    let hd := toInter x
    let items := xs.map toInter
    let w := items.foldl (fun acc i => acc + 1 + i.width) hd.width
    .list w hd items.toArray

/-- Lay out a proper list using swing indentation, two-space indentation,
and the configured line width. -/
private def pp (maxWidth ind : Nat) (i : Inter) : String :=
  match i with
  | .empty => "()"
  | .atom t => t
  | .list contentWidth hd items =>
    let hdStr := pp maxWidth (ind + 1) hd
    let body :=
      if items.isEmpty then ""
      else if contentWidth + ind > maxWidth then
        -- Swing: each item on its own line at ind + indentAmount + 1('(')
        let nextInd := ind + 2 + 1
        let pad := String.ofList (List.replicate nextInd ' ')
        String.join (items.toList.map fun i => "\n" ++ pad ++ pp maxWidth nextInd i)
      else
        " " ++ " ".intercalate (items.toList.map (pp maxWidth (ind + 1)))
    "(" ++ hdStr ++ body ++ ")"
termination_by i
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (rename_i h
       exact Nat.lt_of_lt_of_le (Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp h)) (by omega))

/-- Render one S-expression. -/
def encodeOne (e : SExpr) : String :=
  pp 80 0 (toInter e)

/-- Render S-expressions separated by blank lines. -/
def encode (es : List SExpr) : String :=
  "\n\n".intercalate (es.map encodeOne)

end SExpr

class ToSExpr (α : Type u) where
  toSExpr : α → SExpr

export ToSExpr (toSExpr)

/-- Render a value as one S-expression. -/
def sShow [ToSExpr α] (a : α) : String :=
  (toSExpr a).encodeOne

def sShowList [ToSExpr α] (as : List α) : String :=
  SExpr.encode (as.map toSExpr)

instance : ToSExpr Empty := ⟨fun e => nomatch e⟩
instance : ToSExpr SExpr := ⟨id⟩
instance : ToSExpr String := ⟨fun s => .atom (.symbol s)⟩
instance : ToSExpr Int := ⟨fun n => .atom (.int n none)⟩
instance : ToSExpr Nat := ⟨fun n => .atom (.int n none)⟩

instance [ToSExpr α] [ToSExpr β] : ToSExpr (α × β) :=
  ⟨fun (a, b) => .list [toSExpr a, toSExpr b]⟩

instance [ToSExpr α] [ToSExpr β] [ToSExpr γ] : ToSExpr (α × β × γ) :=
  ⟨fun (a, b, c) => .list [toSExpr a, toSExpr b, toSExpr c]⟩

instance [ToSExpr α] : ToSExpr (List α) :=
  ⟨fun xs => .list (xs.map toSExpr)⟩

-- Flat-fit and escaping sanity checks.
#guard SExpr.encodeOne (.list [.atom (.symbol "a"), .atom (.symbol "b")]) == "(a b)"
#guard SExpr.encodeOne (.list []) == "()"
#guard Atom.render (.int (-3) (some "Int64#")) == "-3_Int64#"
#guard Atom.render (.str "a\nb\"") == "\"a\\nb\"\""
#guard Atom.render (.char '\t') == "'\\t'"
#guard showLitChar '\x00' == "\\NUL"
#guard showLitChar 'あ' == "\\12354"

end Malgo

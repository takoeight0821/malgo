/-! Document combinators and a page-aware layout engine used by IR and
diagnostic rendering. Layout uses an 80-column width, supports flattening
groups, and evaluates alternatives lazily. Current callers do not require
annotations or configurable page-width options. -/

namespace Malgo.Doc

/-- Document nodes. `text` stores strings of length at least two without
embedded newlines; `fromString` enforces this invariant for arbitrary input. -/
inductive Doc where
  | fail
  | empty
  | char (c : Char)
  | text (len : Nat) (s : String)
  | rawLine
  | flatAlt (whenBroken whenFlat : Doc)
  | append (a b : Doc)
  | nest (i : Int) (d : Doc)
  | union (a b : Doc)
  | column (f : Int → Doc)
  | nesting (f : Int → Doc)

instance : Append Doc := ⟨Doc.append⟩

instance : Inhabited Doc := ⟨.empty⟩

/-- Re-export the common document constructors so callers can use them
without qualifying the nested `Doc` type. -/
def nest (i : Int) (d : Doc) : Doc := .nest i d
def column (f : Int → Doc) : Doc := .column f
def nesting (f : Int → Doc) : Doc := .nesting f
def flatAlt (whenBroken whenFlat : Doc) : Doc := .flatAlt whenBroken whenFlat

/-- Flatten a document by selecting the unbroken alternative. This helper
is used when the caller already knows flattening cannot fail. -/
partial def flatten : Doc → Doc
  | .flatAlt _ y => flatten y
  | .append x y => .append (flatten x) (flatten y)
  | .nest i x => .nest i (flatten x)
  | .rawLine => .fail
  | .union x _ => flatten x
  | .column f => .column (fun n => flatten (f n))
  | .nesting f => .nesting (fun n => flatten (f n))
  | .fail => .fail
  | .empty => .empty
  | .char c => .char c
  | .text l s => .text l s

/-- Result of attempting to flatten a document. -/
inductive FlattenResult where
  | flattened (d : Doc)
  | alreadyFlat
  | neverFlat

instance : Inhabited FlattenResult := ⟨.alreadyFlat⟩

/-- Determine whether flattening changes a document or is impossible. -/
partial def changesUponFlattening : Doc → FlattenResult
  | .flatAlt _ y => .flattened (flatten y)
  | .rawLine => .neverFlat
  | .union x _ => .flattened x
  | .nest i x =>
    match changesUponFlattening x with
    | .flattened x' => .flattened (.nest i x')
    | .alreadyFlat => .alreadyFlat
    | .neverFlat => .neverFlat
  | .column f => .flattened (.column (fun n => flatten (f n)))
  | .nesting f => .flattened (.nesting (fun n => flatten (f n)))
  | .append x y =>
    -- the `case (changesUponFlattening x, changesUponFlattening y) of
    -- (NeverFlat, _) -> NeverFlat; ...` is lazy: it never forces the second
    -- Tuple component once the first is `NeverFlat`. A direct implementation via
    -- a two-column `match` is STRICT — it always evaluates both sides —
    -- turning what should be an early-exit into an unconditional recursion
    -- into `y` on every `Cat`/`append` node, compounding into exponential
    -- blowup on any deeply Cat-chained document (e.g. a function body built
    -- from many `++`-joined statements). Nest the match on `x` first so `y`
    -- is only ever inspected when `x` didn't already decide the answer.
    match changesUponFlattening x with
    | .neverFlat => .neverFlat
    | .flattened x' =>
      match changesUponFlattening y with
      | .neverFlat => .neverFlat
      | .flattened y' => .flattened (.append x' y')
      | .alreadyFlat => .flattened (.append x' y)
    | .alreadyFlat =>
      match changesUponFlattening y with
      | .neverFlat => .neverFlat
      | .flattened y' => .flattened (.append x y')
      | .alreadyFlat => .alreadyFlat
  | .empty => .alreadyFlat
  | .char _ => .alreadyFlat
  | .text .. => .alreadyFlat
  | .fail => .neverFlat

/-- Add a choice between a flattened and broken layout. -/
def group (x : Doc) : Doc :=
  match x with
  | .union .. => x
  | .flatAlt a b =>
    match changesUponFlattening b with
    | .flattened b' => .union b' a
    | .alreadyFlat => .union b a
    | .neverFlat => a
  | _ =>
    match changesUponFlattening x with
    | .flattened x' => .union x' x
    | .alreadyFlat => x
    | .neverFlat => x

/-- Compiler behavior: wrap a
newline-free string in the smallest matching `Doc` constructor. -/
def atom (s : String) : Doc :=
  assert! !s.contains '\n'
  match s.toList with
  | [] => .empty
  | [c] => .char c
  | _ => .text s.length s

/-- Unconditional line break. -/
def hardline : Doc := .rawLine

/-- Compiler behavior: a line break that `group`
prefers to flatten to a single space. -/
def line : Doc := .flatAlt hardline (.char ' ')

/-- Compiler behavior: like `line`, but flattens to
nothing instead of a space. -/
def line' : Doc := .flatAlt hardline .empty

/-- `softline = Union (Char ' ') Line`. -/
def softline : Doc := .union (.char ' ') hardline

/-- `softline' = Union mempty Line`. -/
def softline' : Doc := .union .empty hardline

/-- Combine a non-empty list of documents. The tree shape does not affect
rendered characters because callers do not wrap individual elements in
`group` or `flatAlt`. -/
def concatWith (f : Doc → Doc → Doc) : List Doc → Doc
  | [] => .empty
  | [x] => x
  | x :: xs => f x (concatWith f xs)

/-- `(<+>) x y = x <> Char ' ' <> y`. -/
def appendSpace (x y : Doc) : Doc := x ++ .char ' ' ++ y

@[inherit_doc appendSpace] scoped infixr:60 " <+> " => appendSpace

def hsep : List Doc → Doc := concatWith (· <+> ·)
def vsep : List Doc → Doc := concatWith (fun x y => x ++ line ++ y)
def vcat : List Doc → Doc := concatWith (fun x y => x ++ line' ++ y)
def hcat : List Doc → Doc := concatWith (· ++ ·)

/-- `sep = group . vsep`. -/
def sep (xs : List Doc) : Doc := group (vsep xs)

/-- `cat = group . vcat`. -/
def cat (xs : List Doc) : Doc := group (vcat xs)

/-- Compiler behavior: append `p` to every element but the last. -/
def punctuate (p : Doc) : List Doc → List Doc
  | [] => []
  | [d] => [d]
  | d :: ds => (d ++ p) :: punctuate p ds

/-- `encloseSep`. -/
def encloseSep (l r s : Doc) (ds : List Doc) : Doc :=
  match ds with
  | [] => l ++ r
  | [d] => l ++ d ++ r
  | _ :: _ =>
    let seps := l :: List.replicate (ds.length - 1) s
    cat (List.zipWith (· ++ ·) seps ds) ++ r

/-- `list = group . encloseSep (flatAlt "[ " "[") (flatAlt " ]" "]") ", "`. -/
def list (ds : List Doc) : Doc :=
  group (encloseSep (.flatAlt (atom "[ ") (atom "[")) (.flatAlt (atom " ]") (atom "]")) (atom ", ") ds)

/-- `tupled = group . encloseSep (flatAlt "( " "(") (flatAlt " )" ")") ", "`. -/
def tupled (ds : List Doc) : Doc :=
  group (encloseSep (.flatAlt (atom "( ") (atom "(")) (.flatAlt (atom " )") (atom ")")) (atom ", ") ds)

def lbrace : Doc := .char '{'
def rbrace : Doc := .char '}'
def lparen : Doc := .char '('
def rparen : Doc := .char ')'

def dquotes (x : Doc) : Doc := .char '"' ++ x ++ .char '"'
def squotes (x : Doc) : Doc := .char '\'' ++ x ++ .char '\''
def parens (x : Doc) : Doc := lparen ++ x ++ rparen

/-- `instance Pretty Text where pretty = vsep . map
unsafeTextWithoutNewlines . T.splitOn "\n"` — the general "embed arbitrary
text, including embedded newlines, as a `Doc`" primitive. Every `pretty x`
call on a `Text`/`String`-shaped field (identifiers,
messages, string-literal contents, module names, ...) map to this. -/
def fromString (s : String) : Doc :=
  match s.splitOn "\n" with
  | [single] => atom single
  | parts => vsep (parts.map atom)

/-- A lazy stream of rendered document elements.

The recursive tail of every emitting constructor is a `Thunk`, not a bare
`SimpleDocStream`. This is load-bearing, not stylistic: the `best`
builds a `SimpleDocStream` lazily, so `let x' = best ...; let y' = best ...`
at a `Union` (= every `group`) only forces as much of each alternative as
`fits`/`initialIndentation` actually inspect before picking one — the
rejected branch's remainder is never materialized. A strict recursive tail (`rest : SimpleDocStream`) has no such cutoff:
constructing `.char c (best ...)` requires fully evaluating the
`best ...` argument (all of it, to the end of the document) before the
`.char` node can exist at all, since constructor arguments are call-by-value.
Since every `group` in a real document re-derives both alternatives this
way, and both alternatives typically contain further nested `group`s, the
cost compounds multiplicatively with nesting depth — genuinely exponential,
confirmed empirically (a 162-line rendered IR that hung for minutes). Wrapping
the `Thunk` tail restores the cutoff: `best`'s emitting cases stash
their continuation in `Thunk.mk (fun _ => ...)` instead of calling it inline,
so producing one node is O(depth to the next real token), not O(rest of
document) — `fits` (which walks node-by-node until it finds `w < 0` or a
`Line`) and `selectNicer` (which never inspects the branch it rejects beyond
what `fits` already touched) then get the same short-circuiting behavior
laziness gives them for free. -/
inductive SimpleDocStream where
  | fail
  | empty
  | char (c : Char) (rest : Thunk SimpleDocStream)
  | text (len : Nat) (s : String) (rest : Thunk SimpleDocStream)
  | line (indent : Int) (rest : Thunk SimpleDocStream)

instance : Inhabited SimpleDocStream := ⟨.empty⟩

/-- Pending document elements and their indentation levels. -/
inductive Pipeline where
  | nil
  | cons (indent : Int) (doc : Doc) (rest : Pipeline)

/-- Maximum line width used by the layout engine. -/
def lineLength : Int := 80

/-- `remainingWidth` with `ribbonFraction` fixed to `1.0`: the
ribbon width is then exactly `lineLength` (`floor (80 * 1.0) = 80`,
already within `[0, 80]`), so no `Float` arithmetic is needed. -/
def remainingWidth (lineIndent currentColumn : Int) : Int :=
  min (lineLength - currentColumn) (lineIndent + lineLength - currentColumn)

/-- Check whether a stream fits within the remaining line width. -/
partial def fitsSmart (lineIndent currentColumn : Int) (initialIndentY : Option Int)
    (sds : SimpleDocStream) : Bool :=
  let minNestingLevel := match initialIndentY with
    | some i => min i currentColumn
    | none => currentColumn
  let rec go (w : Int) (sds' : SimpleDocStream) : Bool :=
    if w < 0 then false
    else match sds' with
      | .fail => false
      | .empty => true
      | .char _ rest => go (w - 1) rest.get
      | .text l _ rest => go (w - (l : Int)) rest.get
      | .line i rest => if minNestingLevel < i then go (lineLength - i) rest.get else true
  go (remainingWidth lineIndent currentColumn) sds

/-- Return the indentation of the stream's first line, if present. -/
def initialIndentation : SimpleDocStream → Option Int
  | .line i _ => some i
  | _ => none

/-- Choose the first stream when it fits; otherwise choose the second. -/
def selectNicer (lineIndent currentColumn : Int) (x y : SimpleDocStream) : SimpleDocStream :=
  if fitsSmart lineIndent currentColumn (initialIndentation y) x then x else y

/-- Construct the best layout lazily, storing each emitted node's
continuation in a `Thunk`. -/
partial def best (nl cc : Int) : Pipeline → SimpleDocStream
  | .nil => .empty
  | .cons i d ds =>
    match d with
    | .fail => .fail
    | .empty => best nl cc ds
    | .char c => .char c (Thunk.mk fun _ => best nl (cc + 1) ds)
    | .text l t => .text l t (Thunk.mk fun _ => best nl (cc + (l : Int)) ds)
    | .rawLine =>
      -- `x` must be forced to (at least) WHNF regardless — its own shape
      -- decides `i'` — but under the `Thunk`-tailed representation, WHNF is
      -- cheap (O(depth to the next real token), not O(rest of document)).
      let x := best i i ds
      let i' := match x with
        | .empty => 0
        | .line .. => 0
        | _ => i
      .line i' (Thunk.mk fun _ => x)
    | .flatAlt x _ => best nl cc (.cons i x ds)
    | .append x y => best nl cc (.cons i x (.cons i y ds))
    | .nest j x => best nl cc (.cons (i + j) x ds)
    | .union x y =>
      -- Both alternatives are computed only to WHNF here (cheap, per the
      -- `SimpleDocStream` doc comment); `selectNicer`/`fitsSmart` may walk
      -- further into the accepted one, but the rejected one is returned
      -- (when `y` wins) or discarded (when `x` wins) without ever forcing
      -- past whatever `fitsSmart` itself already touched.
      selectNicer nl cc (best nl cc (.cons i x ds)) (best nl cc (.cons i y ds))
    | .column f => best nl cc (.cons i (f cc) ds)
    | .nesting f => best nl cc (.cons i (f i) ds)

/-- Lay out a document using the configured width. -/
def layoutSmart (d : Doc) : SimpleDocStream := best 0 0 (.cons 0 d .nil)

/-- Produce `n` spaces. Negative counts produce an empty string. -/
def textSpaces (n : Int) : String := String.ofList (List.replicate n.toNat ' ')

/-- Render the lazy stream as strict text. Accumulate into an `Array` and
join once to avoid repeated string concatenation. -/
partial def streamToString (sds : SimpleDocStream) : String :=
  let rec go (acc : Array String) : SimpleDocStream → Array String
    | .fail => panic! "Malgo.Doc: SFail reached the renderer (a hardline occurred inside a flattened branch)"
    | .empty => acc
    | .char c rest => go (acc.push (String.singleton c)) rest.get
    | .text _ t rest => go (acc.push t) rest.get
    | .line i rest => go ((acc.push "\n").push (textSpaces i)) rest.get
  String.join (go #[] sds).toList

/-- Render a document using the default layout. -/
def render (d : Doc) : String := streamToString (layoutSmart d)

end Malgo.Doc

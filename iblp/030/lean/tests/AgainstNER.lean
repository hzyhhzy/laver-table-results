import IBLP030

/-! Optional executable comparison with the TypeScript runner.
    Nothing in the proof imports or uses these finite examples. -/
open IBLP IBLP.WF030

def showSigned (r : Line) : String :=
  let pts := r.pts.reverse.map (fun x =>
    (if r.marks.contains x then "*" else "") ++ toString x)
  "(" ++ String.intercalate "," pts ++ ")" ++ toString r.period

def showKey (X : Diagram) :=
  String.intercalate "|" ((toShort X).map (fun l => String.intercalate "," (l.map toString)))

def getTest (kind : String) (ns : List Nat) (n : Nat) : Diagram :=
  let x := fromLimit (ns.headD 0) ns.tail
  match kind with
  | "op" => x
  | "FS" => fs x n
  | "FS_alter" => fsAlter x n
  | "FS_short" => fsShort x n
  | _ => []

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Supply the path to the test file.")
  let lines ← IO.FS.lines file
  let mut largest := 0
  let mut stars := 0
  let mut rows := 0
  for t in lines do
    let [kind,indices,n,signed,key] := t.splitOn "\t" | throw (IO.userError "Invalid record.")
    let ns := (indices.splitOn ",").map String.toNat!
    let x := getTest kind ns n.toNat!
    let out := String.join (x.map showSigned)
    if out != signed || showKey x != key then
      throw (IO.userError s!"Mismatch at {kind} {indices} / {n}\nLean {out}\nNER  {signed}")
    largest := max largest x.length
    rows := rows + x.length
    stars := stars + (x.map (fun r => r.marks.length)).sum
  IO.println s!"Matched {lines.size} outputs and their keys, {rows} rows, {stars} stars, largest diagram {largest} rows."

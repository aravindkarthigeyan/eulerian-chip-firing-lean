import ChipFiring.VerifyWords

/-!
Run with `lean --run Verify.lean`. Each input line contains the graph
and certificate as two binary strings separated by a space. Output is
REJECT or the bit string of the certified stabilization report.
The IO shell only handles text conversion. The computation on the pair
of words and its soundness and completeness are in VerifyWords.lean.
-/

private def parseBits (s : String) : Option (List Bool) :=
  s.toList.mapM fun c =>
    if c = '0' then some false else if c = '1' then some true else none

private def inspectLine (s : String) : String := Id.run do
  let [graph, proof] := s.trimAscii.toString.splitOn " " | return "REJECT"
  let some x := parseBits graph | return "REJECT"
  let some y := parseBits proof | return "REJECT"
  let v := ChipFiring.Pile.checkWords x y
  if v.isEmpty then return "REJECT"
  return String.ofList (v.map fun b => if b then '1' else '0')

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    IO.println (inspectLine line)

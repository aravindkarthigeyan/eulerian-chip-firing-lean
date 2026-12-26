import ChipFiring.Examples.Bottleneck
import ChipFiring.VerifyWords

/-! Executable smoke tests for the verified checker. -/
open ChipFiring ChipFiring.Examples

def checkPath (M : ℕ) : IO Unit := do
  let p := path M 0
  let f := path M 1
  let S := Potential.scale f.n f.system.problem.B
  let good := p.verifyCounts ![M+1,M,0,0]
  let extra := p.verifyCounts ![M+2,M+1,1,1]
  let never := f.verifyInfinite ![0,1,M*S+2,M*S+3]
  let falseClaim := p.verifyInfinite ![0,1,M*S+2,M*S+3]
  if !(good && !extra && never && !falseClaim) then
    throw (IO.userError s!"Certificate check failed at M={M}")
  let u := p.system.problem.print true ![M+1,M,0,0]
  let v := f.system.problem.print false ![0,1,M*S+2,M*S+3]
  let ans := Pile.encodeOutcome (G := p) (2*M+1) ![0,M,M,0] ![M+1,M,0,0]
  if Pile.checkWords p.encode u != ans || Pile.checkWords f.encode v != [false] ||
      !(Pile.checkWords p.encode (u ++ [false])).isEmpty ||
      !(Pile.checkWords (f.encode ++ [true]) v).isEmpty then
    throw (IO.userError s!"Word verification failed at M={M}")
  IO.println s!"M = {M}, legal length = {2*M+1}. Both answers and both negative controls passed."

def main : IO Unit := do
  for M in [1,2,17,2^100,2^256] do
    checkPath M

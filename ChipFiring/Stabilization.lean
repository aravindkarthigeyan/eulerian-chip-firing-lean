import ChipFiring.Output
import ChipFiring.Results

/-! # Stabilization with binary output on a polynomial-time Turing machine -/
namespace ChipFiring
open Machine OAI.Optimization.LinearProgramming.PriceGame

theorem stabilization_in_FP : FP Pile.output := fp (outputP extremalSignRecovery)

/-- One machine handles malformed words, infinite runs, and terminating
runs. In the last case it writes the exact length, per-site move counts,
and final piles, each in binary. -/
theorem explicit_stabilizer :
    ∃ f : List Bool → List Bool,
      (∀ w, f w = [] ↔ ¬ ∃ G : Pile, G.encode = w ∧ G.Balanced) ∧
      (∀ G : Pile, G.Balanced →
        (G.Infinite ∧ f G.encode = [false]) ∨
        ∃ k c x, G.Counted k c x ∧ G.Stable c ∧
          f G.encode = Pile.encodeOutcome (G := G) k c x) ∧
      ∃ M : Turing.TM2ComputableInPolyTime id id f, ∀ k, Finite (M.tm.Γ k) :=
  ⟨_,Pile.rejects,Pile.output_spec,stabilization_in_FP⟩

end ChipFiring

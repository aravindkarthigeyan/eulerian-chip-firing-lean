import ChipFiring.Encoding
import OAI.Optimization.LinearProgramming.PriceGame.ExtremalSign

/-! Unconditional bit-language results for Eulerian and undirected
chip-firing with binary initial piles and binary arc multiplicities. -/

namespace ChipFiring
open Machine OAI.Optimization.LinearProgramming.PriceGame

theorem eulerian_halting_in_P : RawP Pile.directed :=
  (directedP extremalSignRecovery).machine

theorem undirected_halting_in_P : RawP Pile.undirected :=
  (undirectedP extremalSignRecovery).machine

theorem eulerian_nontermination_in_P : RawP Pile.infinite :=
  (infiniteP extremalSignRecovery).machine

/-- One deterministic machine for all bit strings. -/
theorem explicit_machine :
    ∃ f : List Bool → Bool,
      (∀ w, f w = true ↔ ∃ G : Pile, G.encode = w ∧
        (∀ i, (∑ j, G.arc i j) = ∑ j, G.arc j i) ∧
        ∃ k c, G.Run k c ∧ ∀ i, ¬ G.Active c i) ∧
      ∃ M : Turing.TM2ComputableInPolyTime id Computability.encodeBool f,
        ∀ k, Finite (M.tm.Γ k) :=
  eulerian_halting_in_P

end ChipFiring

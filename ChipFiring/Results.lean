import ChipFiring.Halting
import ChipFiring.SystemCode

/-! Machine theorems for the signed-pile convention, the dollar game,
and disjunctive systems of integer inequalities. -/
namespace ChipFiring
open Machine OAI.Optimization.LinearProgramming.PriceGame

theorem signed_eulerian_halting_in_P : RawP Ledger.halting :=
  (signedP (C := Ledger.Balanced) LedgerP.raw.balanced (fun _ h => h) extremalSignRecovery).machine

theorem signed_undirected_halting_in_P : RawP Ledger.undirected :=
  (signedP (C := Ledger.Symmetric) LedgerP.raw.symmetric Ledger.balanced extremalSignRecovery).machine

theorem dollar_game_in_P : RawP Ledger.effective :=
  (dollarP (C := Ledger.Symmetric) LedgerP.raw.symmetric Ledger.balanced extremalSignRecovery).machine

theorem eulerian_effectivity_in_P : RawP Ledger.eulerianEffective :=
  (dollarP (C := Ledger.Balanced) LedgerP.raw.balanced (fun _ h => h) extremalSignRecovery).machine

theorem integer_potentials_in_P : RawP System.accepts :=
  (systemP extremalSignRecovery).machine

/-- Uniform theorem for every polynomially readable bounded system
of downward tests. -/
theorem potential_machine {G : Tape → Problem} (p : Access id G) :
    RawP (fun w => (G w).feasible) := (bounded_feasibility p extremalSignRecovery).machine

end ChipFiring

import ChipFiring.Peeling

/-!
# Executable certificate checkers

The search proof is existential at the machine level. These independent
checks can be evaluated directly. No call to price search is required
to check a positive or negative integer vector.
-/
namespace ChipFiring.Pile
open Potential
variable (G : Pile)

def rowBool (i : G.Vertex) (z : G.Vertex → ℤ) : Bool :=
  decide ((∑ j, (G.arc j i : ℤ)*z j) ≤ (G.inequality i).rhs)

theorem row_bool (i : G.Vertex) (z : G.Vertex → ℤ) :
    G.rowBool i z = true ↔ G.system.test i z := by
  rw [rowBool,decide_eq_true_eq]
  exact ⟨fun t _ => ⟨(0 : Fin 1),t⟩,fun f => (f (0 : Fin 1)).choose_spec⟩

def trim (x : G.Config) (S : Finset G.Vertex) :=
  S.filter fun i => G.rowBool i (diff (decrease x S) i) = true

theorem trim_eq (x : G.Config) : G.trim x = peel G.system.test x := by
  funext S
  ext i
  erw [trim,Finset.mem_filter,row_bool,mem_peel]
  rfl

def verifyCounts (x : G.Config) : Bool :=
  decide (∀ i, G.rowBool i (diff x i) = true) &&
    decide ((G.trim x)^[G.n] (support x) = ∅)

theorem verify_counts (b : G.Balanced) (x : G.Config) :
    G.verifyCounts x = true ↔ ∃ k c, G.Counted k c x ∧ G.Stable c := by
  rw [←G.check_odometer b x,verifyCounts,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,G.trim_eq]
  exact and_congr (forall_congr' fun i => G.row_bool _ _) Iff.rfl

def checkFail (c : G.Config) (i : G.Vertex) : Bool :=
  let z := G.system.problem.reflect (diff c i)
  !(G.rowBool i z && decide (∀ j, z j ≤ (G.system.problem.B : ℤ)))

def verifyInfinite (c : G.Config) : Bool := decide (∀ i, G.checkFail c i = true)

theorem verify_bad (c : G.Config) :
    G.verifyInfinite c = true ↔ Fits G.system.problem.refutation.test c := by
  rw [verifyInfinite,decide_eq_true_eq]
  apply forall_congr'
  intro i
  simp only [checkFail,Bool.not_eq_true',←Bool.not_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Machine.Problem.refutation,checked]
  exact not_congr (and_congr (G.row_bool _ _) Iff.rfl)

theorem verify_infinite (b : G.Balanced) :
    (∃ c, G.verifyInfinite c = true) ↔ G.Infinite := by
  constructor
  · rintro ⟨c,h⟩
    exact G.negative_verifier b c ((G.verify_bad c).mp h)
  · intro run
    have no : ¬G.system.problem.feasible :=
      fun f => (G.halts_iff_no_infinite.mp ((G.reduction b).mp f)) run
    obtain ⟨c,_,t⟩ := G.system.problem.alternative.mpr no
    exact ⟨c,(G.verify_bad c).mpr t⟩

end ChipFiring.Pile

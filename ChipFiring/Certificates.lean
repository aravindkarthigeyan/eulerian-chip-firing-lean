import ChipFiring.Machine.Solution

/-!
# Constructing short positive and negative certificates

On an infeasible instance, a bounded integer price vector simultaneously
refutes every local test with an appropriate rounding rule. The refutation
problem itself has downward tests. This yields an FP certificate on either
answer without reconstructing the possibly long increment history.
-/
namespace ChipFiring.Machine
open Potential
open OAI.Optimization.LinearProgramming.OracleSpec
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure

namespace Problem
variable (q : Problem)

def reflect (z : Fin q.n → ℤ) (j : Fin q.n) : ℤ := -⌊(z j : ℚ)/(scale q.n q.B : ℚ)⌋

def refutation : Problem where
  n := q.n
  pos := q.pos
  B := radius q.n q.B
  test i z := ¬ checked q.test q.B i (q.reflect z)
  down := by
    intro i u v le bad good
    refine bad (checked_down q.down i _ _ ?_ good)
    intro j
    unfold reflect
    apply neg_le_neg
    exact Int.floor_mono (div_le_div_of_nonneg_right
      (by exact_mod_cast le j) (Nat.cast_nonneg _))

theorem at_cost (c : Fin q.n → ℕ) (i : Fin q.n) :
    q.refutation.test i (diff c i) ↔ ¬Answer q.test q.B i (fun j => (c j : ℚ)) := by
  have eq : q.reflect (diff c i) = estimate q.B i (fun j => (c j : ℚ)) := by
    funext j
    simp only [reflect,estimate,diff,Int.cast_sub,Int.cast_natCast]
  simp only [refutation,Answer,eq]

theorem refutes {c : Fin q.n → ℕ} (h : Fits q.refutation.test c) : ¬ q.feasible := by
  intro f
  obtain ⟨x,_,yes⟩ := positive q.down f
  let p (j) := (c j : ℚ)
  obtain ⟨i,_,least⟩ := Finset.exists_min_image Finset.univ
    (adjustedCost true x p) ⟨⟨0,q.pos⟩,Finset.mem_univ _⟩
  exact (q.at_cost c i).mp (h i) ((yes i p (fun j => least j (Finset.mem_univ j))).mpr rfl)

theorem alternative : q.refutation.feasible ↔ ¬q.feasible := by
  refine ⟨fun ⟨_,_,f⟩ => q.refutes f,?_⟩
  intro no
  obtain ⟨c,b,t⟩ := negative q.down no
  refine ⟨c,b,fun i => (q.at_cost c i).mpr ?_⟩
  intro h
  have e : false = true :=
    (t i (fun j => (c j : ℚ)) (fun j => by simp [adjustedCost])).mp h
  contradiction

def print (b : Bool) (x : Fin q.n → ℕ) : Tape := b :: Wire.table (fun i => (x i).bits)

open Classical in
noncomputable def certificate :=
  if q.feasible then q.print true q.solution else q.print false q.refutation.solution

theorem certificate_spec :
    (∃ x, q.certificate = q.print true x ∧ (∀ i, x i ≤ q.B) ∧ Fits q.test x ∧
      (∀ y, Fits q.test y → ∀ i, x i ≤ y i)) ∨
    (∃ c, q.certificate = q.print false c ∧ (∀ i, c i ≤ radius q.n q.B) ∧
      Fits q.refutation.test c ∧ ¬q.feasible) := by
  classical
  by_cases ok : q.feasible
  · rw [certificate,ite_eq_left ok]
    exact .inl ⟨_,rfl,q.solution_le,q.solution_ok ok⟩
  rw [certificate,ite_eq_right ok]
  exact .inr ⟨_,rfl,q.refutation.solution_le,
    (q.refutation.solution_ok (q.alternative.mpr ok)).1,ok⟩

end Problem

namespace Access
variable {X : Type} {e : X → Tape} {Q : X → Problem} (g : Access e Q)
include g

theorem refutation : Access e (fun x => (Q x).refutation) := by
  refine ⟨g.size,g.factor.mul (g.bound.add (num e 2)),?_⟩
  intro Y d j i v a b r
  have t : VectorP d (fun y => (Q (j y)).reflect (v y)) := by
    intro Z f l k h c
    have s := ((r l k h c).thenDo intToRat).pair
      ((g.factor.comp (a.comp h)).thenDo natToRat)
    exact ((s.thenDo ratDiv).thenDo ratFloor).opp
  apply Decides.neg
  refine (g.run j i _ a b t).conj ?_
  refine (g.size.comp a).allFin (fun y => (Q (j y)).pos) ?_
  intro Z f l k h c
  exact (t l k h c).zle (g.bound.comp (a.comp h)).int

end Access

theorem certificates {Q : Tape → Problem} (g : Access id Q) (esr : ExtremalSignRecovery) :
    WordP id (fun v => (Q v).certificate) := by
  classical
  have write {R : Tape → Problem} (p : Access id R) :
      WordP id (fun v => Wire.table fun i => ((R v).solution i).bits) :=
    p.size.dump (fun v => (R v).pos) (f := fun v i => ((R v).solution i).bits)
      (fun _ i a b => (p.solveAt esr a i b).encoded)
  apply ((bounded_feasibility g esr).flag.pick ((bit id true).prepend (write g))
    ((bit id false).prepend (write g.refutation))).congr
  intro v
  simp only [decide_eq_true_eq,Problem.certificate,Problem.print]
  rfl

end ChipFiring.Machine

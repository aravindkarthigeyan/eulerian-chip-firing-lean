import ChipFiring.Output

/-!
# The Laplacian with a distinguished root

An edge j → i has multiplicity aⱼᵢ. The operator below uses incoming
multiplicity at the diagonal. On a balanced graph it is exactly the
operator subtracted by legal firings. Rooted means every vertex is
reachable from the root. A strictly increasing rank along a spanning
arborescence is a finite witness.
-/
namespace ChipFiring.Ledger
open Potential

variable (G : Ledger)
abbrev Script := G.Vertex → ℕ
def ints (x : G.Script) : G.State := fun i => (x i : ℤ)
def incoming (i : G.Vertex) := ∑ j, G.arc j i

def delta (x : G.State) (i : G.Vertex) : ℤ :=
  ∑ j, (G.arc j i : ℤ) * (x i - x j)

theorem delta_eq (x : G.State) (i : G.Vertex) :
    G.delta x i = (G.incoming i : ℤ) * x i - ∑ j, (G.arc j i : ℤ) * x j := by
  simp only [delta,incoming,mul_sub,Finset.sum_sub_distrib,Nat.cast_sum,Finset.sum_mul]

theorem delta_add (x y : G.State) (i : G.Vertex) :
    G.delta (fun j => x j + y j) i = G.delta x i + G.delta y i := by
  simp only [delta,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem delta_sub (x y : G.State) (i : G.Vertex) :
    G.delta (fun j => x j - y j) i = G.delta x i - G.delta y i := by
  simp only [delta,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem delta_shift (x : G.State) (b : ℤ) (i : G.Vertex) :
    G.delta (fun j => x j - b) i = G.delta x i := by
  simp [delta]

theorem transfer_eq (h : G.Balanced) (x : G.State) (i : G.Vertex) :
    G.transfer x i = G.start i - G.delta x i := by
  unfold transfer
  rw [delta_eq,show G.incoming i = G.degree i from (h i).symm]
  omega

variable (q : G.Vertex)

def Rooted := ∃ r : G.Script, ∀ i, i ≠ q → ∃ j, 0 < G.arc j i ∧ r j < r i

inductive Path : G.Vertex → Prop
  | base : Path q
  | step {i j} : Path i → 0 < G.arc i j → Path j

theorem rooted_path (h : G.Rooted q) : ∀ i, G.Path q i := by
  obtain ⟨r,h⟩ := h
  have e : ∀ k, ∀ i, r i < k → G.Path q i := by
    intro k
    induction k with
    | zero => intro i p; omega
    | succ k ih =>
      intro i hi
      by_cases u : i = q
      · subst i; exact .base
      obtain ⟨j,a,b⟩ := h i u
      exact .step (ih j (by omega)) a
  exact fun i => e _ i (Nat.lt_succ_self _)

def Free (D x : G.State) := ∀ i, i ≠ q → 0 ≤ D i + G.delta x i

def constraintAt (D : G.State) (i : G.Vertex) : Row G.n where
  rhs := if i = q then 0 else D i
  weight j := if i = q then 0 else G.arc j i

def grounded (D : G.State) := System.plain G.pos (G.constraintAt q D)

theorem grounded_iff (D : G.State) (x : G.Script) :
    Fits (G.grounded q D).test x ↔ G.Free q D (G.ints x) := by
  have rule (i : G.Vertex) :
      (G.constraintAt q D i).holds (diff x i) ↔
        (i ≠ q → 0 ≤ D i + G.delta (G.ints x) i) := by
    by_cases t : i = q
    · simp [t,constraintAt,Row.holds]
    simp only [Row.holds,constraintAt,t,↓reduceIte,diff,ne_eq,not_false_eq_true,true_implies]
    have h : (∑ j, (G.arc j i : ℤ)*((x j : ℤ)-x i)) = -G.delta (G.ints x) i := by
      rw [delta,←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp [ints,←mul_neg]
    rw [h]
    omega
  constructor
  · exact fun f i => (rule i).mp (f i (0 : Fin 1)).choose_spec
  · exact fun a i _ => ⟨(0 : Fin 1),(rule i).mpr (a i)⟩

theorem solvable (D : G.State) :
    (G.grounded q D).problem.feasible ↔ ∃ x, G.Free q D (G.ints x) :=
  (G.grounded q D).feasible_nat.trans (exists_congr fun x => G.grounded_iff q D x)

noncomputable def least (D : G.State) : G.Script := (G.grounded q D).problem.solution

theorem least_ok {D : G.State} (h : (G.grounded q D).problem.feasible) :
    G.Free q D (G.ints (G.least q D)) ∧
    ∀ y, G.Free q D (G.ints y) → ∀ i, G.least q D i ≤ y i := by
  obtain ⟨f,l⟩ := (G.grounded q D).problem.solution_ok h
  exact ⟨(G.grounded_iff q D _).mp f,fun y t => l y ((G.grounded_iff q D _).mpr t)⟩

theorem at_root {D : G.State} (h : (G.grounded q D).problem.feasible) :
    G.least q D q = 0 := by
  obtain ⟨f,l⟩ := G.least_ok q h
  let x := G.least q D
  let y := fun i => if i = q then 0 else x i
  have g : G.Free q D (G.ints y) := by
    intro i hi
    have b : G.delta (G.ints x) i ≤ G.delta (G.ints y) i := by
      apply Finset.sum_le_sum
      intro j _
      refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
      simp only [ints,y,hi,↓reduceIte]
      split <;> omega
    exact (f i hi).trans (add_le_add_right b _)
  exact Nat.eq_zero_of_le_zero (by simpa [y] using l y g q)

end ChipFiring.Ledger

import ChipFiring.Sandpile.Barrier
import ChipFiring.Machine.Power

/-!
# A sufficiently large root coordinate

To make a nonnegativity lower bound irrelevant, start with a large
positive coordinate at the root. If a nonsink coordinate were zero,
the inequalities would force successively more coordinates to be
small, including the root within n steps.
-/

namespace ChipFiring.Ledger
variable (G : Ledger) (q : G.Vertex)

def liftSize (D : G.State) := (G.mass D)^G.n

def shifted (D : G.State) : G.State :=
  fun i => D i - (G.arc q i : ℤ)*G.liftSize D

def put (L : ℕ) (x : G.Script) : G.Script :=
  fun i => x i + if i = q then L else 0

theorem change_root (D : G.State) (x : G.Script) :
    G.Free q (G.shifted q D) (G.ints x) ↔
      G.Free q D (G.ints (G.put q (G.liftSize D) x)) := by
  have eq (i) (ne : i ≠ q) :
      G.delta (G.ints (G.put q (G.liftSize D) x)) i =
        G.delta (G.ints x) i - (G.arc q i : ℤ)*G.liftSize D := by
    have cast : G.ints (G.put q (G.liftSize D) x) =
        fun j => G.ints x j + (if j = q then (G.liftSize D : ℤ) else 0) := by
      funext j
      simp [put,ints]
    rw [cast,delta_add,delta_eq (x := fun j => if j = q then (G.liftSize D : ℤ) else 0)]
    simp [ne,mul_ite,sub_eq_add_neg]
  unfold Free
  refine forall_congr' fun i => imp_congr_right fun ne => ?_
  rw [eq i ne,shifted]
  omega

theorem adjacent_bound {D : G.State} {x : G.Script} (h : G.Free q D (G.ints x))
    {i j : G.Vertex} (ne : i ≠ q) (p : 0 < G.arc j i) :
    x j + 1 ≤ G.mass D * (x i + 1) := by
  have lo : x j ≤ ∑ k, G.arc k i * x k :=
    (Nat.le_mul_of_pos_left (x j) p).trans (Finset.single_le_sum
      (f := fun k => G.arc k i * x k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have t := h i ne
  rw [delta_eq] at t
  simp only [ints,←Nat.cast_mul,←Nat.cast_sum] at t
  have a := G.mass_bound D i
  have u := Nat.mul_le_mul_right (x i) (show G.incoming i ≤ G.mass D by omega)
  rw [Nat.mul_succ]
  omega

theorem strict_nonsink (r : G.Rooted q) {D : G.State} {x : G.Script}
    (h : G.Free q D (G.ints x)) (big : G.liftSize D ≤ x q) : ∀ i, 0 < x i := by
  classical
  obtain ⟨d,dr⟩ := r
  let H := G.mass D
  let S (k : ℕ) := Finset.univ.filter (fun i => x i < H^k)
  have mem (i : G.Vertex) (k : ℕ) : i ∈ S k ↔ x i < H^k := by simp [S]
  have h1 : 0 < H := G.mass_pos D
  intro a
  by_contra! no
  have init : ∀ k, a ∈ S k := fun k => (mem a k).mpr (by
    have : 0 < H^k := Nat.pow_pos h1
    omega)
  have grow : ∀ k ≤ G.n, k < (S k).card := by
    intro k bound
    induction k with
    | zero => exact Finset.card_pos.mpr ⟨a,init _⟩
    | succ k ih =>
      have le : k ≤ G.n := by omega
      obtain ⟨i,inside,lo⟩ := Finset.exists_min_image (S k) d ⟨a,init _⟩
      have small := (mem i k).mp inside
      have ne : i ≠ q := by
        intro e
        subst i
        exact (not_lt_of_ge big) (small.trans_le (Nat.pow_le_pow_right h1 le))
      obtain ⟨j,p,lt⟩ := dr i ne
      have adj := G.adjacent_bound q h ne p
      have sub : S k ⊂ S (k+1) := by
        constructor
        · intro l hl
          exact (mem _ _).mpr (((mem _ _).mp hl).trans_le
            (Nat.pow_le_pow_right h1 (Nat.le_succ k)))
        · intro back
          have b : j ∈ S (k+1) := by
            rw [mem,pow_succ']
            exact adj.trans (Nat.mul_le_mul_left _ small)
          exact lt.not_ge (lo j (back b))
      exact lt_of_le_of_lt (ih le) (Finset.card_lt_card sub)
  have t : (S G.n).card ≤ G.n := by simpa using Finset.card_le_univ (S G.n)
  exact (grow _ le_rfl).not_ge t

end ChipFiring.Ledger

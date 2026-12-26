import ChipFiring.Sandpile.Code

/-!
# Constructive dollar game and signed stabilization

The unrestricted integer-transfer problem has a canonical solution using
borrowing alone. Each move of the resulting script can be taken at a
vertex that is actually in debt. The proof does not construct the long
play inside the polynomial-time procedure.
-/

namespace ChipFiring.Ledger
open Potential
variable (G : Ledger)

/-- A legal loan takes one unit per outgoing edge from its other end. -/
def borrow (c : G.State) (i : G.Vertex) : G.State :=
  fun j => c j - G.arc i j + if j = i then (G.degree i : ℤ) else 0

inductive Borrow : G.State → G.Script → Prop
  | start : Borrow G.start (fun _ => 0)
  | step {c x i} : Borrow c x → c i < 0 → Borrow (G.borrow c i) (bump x i)

def balanceAfter (x : G.Script) : G.State := fun i => G.start i + G.delta (G.ints x) i
def Clears (x : G.Script) := ∀ i, 0 ≤ G.balanceAfter x i

noncomputable def loans : G.Script := G.divisor.problem.solution
noncomputable def assets : G.State := G.balanceAfter G.loans

theorem loan_equation (b : G.Balanced) (x : G.Script) (i : G.Vertex) :
    G.balanceAfter x i = G.transfer (-G.ints x) i := by
  rw [transfer_eq _ b,delta_neg,sub_neg_eq_add]
  rfl

theorem clears_iff (x : G.Script) : Fits G.divisor.test x ↔ G.Clears x := by
  have row (i : G.Vertex) :
      (∑ j, (G.arc j i : ℤ) * diff x i j) = -G.delta (G.ints x) i := by
    rw [delta,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp [ints,diff,←mul_neg]
  have rule (i : G.Vertex) : (G.divisor.row i (0 : Fin 1) (0 : Fin 1)).holds (diff x i) ↔
      0 ≤ G.balanceAfter x i := by
    change (∑ j, (G.arc j i : ℤ) * diff x i j) ≤ G.start i ↔ _
    rw [row,balanceAfter]
    omega
  constructor
  · intro f i
    obtain ⟨_,p⟩ := f i (0 : Fin 1)
    exact (rule i).mp p
  · exact fun yes i _ => ⟨(0 : Fin 1),(rule i).mpr (yes i)⟩

theorem least_loans (b : G.Balanced) (win : G.Winnable) :
    G.Clears G.loans ∧ ∀ x, G.Clears x → ∀ i, G.loans i ≤ x i := by
  obtain ⟨f,l⟩ := G.divisor.problem.solution_ok ((G.divisor_iff b).mpr win)
  exact ⟨(G.clears_iff _).mp f,fun x h => l x ((G.clears_iff _).mpr h)⟩

variable {G} {c : G.State} {x : G.Script}

theorem Borrow.account (r : G.Borrow c x) (b : G.Balanced) :
    ∀ i, c i = G.balanceAfter x i := by
  induction r with
  | start => simp [balanceAfter,delta,ints]
  | @step c x i _ legal ih =>
    intro j
    have add : G.ints (bump x i) = fun k => G.ints x k + G.indicator {i} k := by
      funext k
      simp [ints,bump,indicator]
    have e : G.delta (G.indicator {i}) j =
        (if j = i then (G.degree i : ℤ) else 0) - G.arc i j := by
      rw [delta_eq,show G.incoming j = G.degree j from (b j).symm]
      by_cases same : j = i <;> simp [same,indicator,mul_ite]
    rw [borrow,ih,balanceAfter,balanceAfter,add,delta_add,e]
    omega

theorem Borrow.limited (r : G.Borrow c x) (b : G.Balanced)
    {y : G.Script} (f : G.Clears y) : ∀ i, x i ≤ y i := by
  induction r with
  | start => exact fun _ => Nat.zero_le _
  | @step c x j r poor ih =>
    intro i
    by_cases eq : i = j
    · subst i
      simp only [bump,↓reduceIte]
      by_contra! no
      have same : x j = y j := by have := ih j; omega
      have cmp : G.delta (G.ints y) j ≤ G.delta (G.ints x) j := by
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
        have := ih k
        unfold ints
        omega
      have ok := f j
      rw [r.account b] at poor
      unfold balanceAfter at poor ok
      omega
    · simpa [bump,eq] using ih i

theorem Borrow.wins (r : G.Borrow c x) (b : G.Balanced)
    (debtFree : ∀ i, 0 ≤ c i) : G.Winnable := by
  refine ⟨-G.ints x,fun i => ?_⟩
  rw [←G.loan_equation b,←r.account b]
  exact debtFree i

theorem Borrow.exact (r : G.Borrow c x) (b : G.Balanced)
    (debtFree : ∀ i, 0 ≤ c i) : x = G.loans ∧ c = G.assets := by
  obtain ⟨f,l⟩ := G.least_loans b (r.wins b debtFree)
  have ok : G.Clears x := fun i => (debtFree i).trans_eq (r.account b i)
  have eq := funext fun i => le_antisymm (r.limited b f i) (l x ok i)
  subst x
  exact ⟨rfl,funext (r.account b)⟩

variable (G)

theorem legal_loans (b : G.Balanced) (win : G.Winnable) :
    G.Borrow G.assets G.loans ∧ ∀ i, 0 ≤ G.assets i := by
  classical
  let N := ∑ i, G.loans i
  have e : ∃ k, ∃ d y, G.Borrow d y ∧ N - (∑ i, y i) = k := ⟨_,_,_,.start,rfl⟩
  obtain ⟨d,y,r,eq⟩ := Nat.find_spec e
  have ok : ∀ i, 0 ≤ d i := by
    intro i
    by_contra! poor
    have step := Borrow.step r poor
    have lim : (∑ j, bump y i j) ≤ N :=
      Finset.sum_le_sum fun j _ => step.limited b (G.least_loans b win).1 j
    have min := Nat.find_min' e ⟨_,_,step,rfl⟩
    rw [←eq] at min
    rw [bump_total] at min lim
    exact (show ∀ n a : ℕ, a+1 ≤ n → n-a ≤ n-(a+1) → False by omega) N (∑ j, y j) lim min
  obtain ⟨hy,hd⟩ := r.exact b ok
  subst y d
  exact ⟨r,ok⟩

end ChipFiring.Ledger

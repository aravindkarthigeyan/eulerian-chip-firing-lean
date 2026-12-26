import ChipFiring.Encoding

/-!
# Signed chip distributions and effective divisors

This model uses the literal threshold cᵢ ≥ dᵢ even at isolated vertices.
A diagonal shift makes every initial pile nonnegative and every degree
positive, without changing the legal moves. The dollar-game predicate
allows debts and arbitrary integer transfers and has no legality constraint.
-/

namespace ChipFiring

structure Ledger where
  n : ℕ
  pos : 0 < n
  arc : Fin n → Fin n → ℕ
  start : Fin n → ℤ

namespace Ledger
open Potential
variable (G : Ledger)
abbrev Vertex := Fin G.n
abbrev State := G.Vertex → ℤ

def degree (i : G.Vertex) := ∑ j, G.arc i j
def Balanced := ∀ i, G.degree i = ∑ j, G.arc j i
def Symmetric := ∀ i j, G.arc i j = G.arc j i

theorem balanced (h : G.Symmetric) : G.Balanced :=
  fun i => Finset.sum_congr rfl (fun j _ => h i j)

def fire (c : G.State) (i : G.Vertex) : G.State :=
  fun j => c j + G.arc i j - if j = i then (G.degree i : ℤ) else 0

inductive Reach : G.State → Prop
  | start : Reach G.start
  | step {c i} : Reach c → (G.degree i : ℤ) ≤ c i → Reach (G.fire c i)

def Halts := ∃ c, G.Reach c ∧ ∀ i, c i < G.degree i

def offset (i : G.Vertex) : ℕ := (-G.start i).toNat + 1

abbrev lift : Pile where
  n := G.n
  pos := G.pos
  arc i j := G.arc i j + if j = i then G.offset i else 0
  initial i := (G.start i).toNat + 1

theorem degree_lift (i : G.Vertex) : G.lift.degree i = G.degree i + G.offset i := by
  simp [Pile.degree,lift,degree,Finset.sum_add_distrib]

theorem balance_lift : G.lift.Balanced ↔ G.Balanced := by
  simp only [Pile.Balanced,Balanced]
  apply forall_congr'
  intro i
  rw [degree_lift]
  simp [Pile.incoming,lift,Finset.sum_add_distrib]

def Represents (c : G.State) (d : G.lift.Config) := ∀ i : G.Vertex, (d i : ℤ) = c i + G.offset i

theorem initial : G.Represents G.start G.lift.initial := by
  intro i
  change (↑((G.start i).toNat + 1) : ℤ) = G.start i + ↑((-G.start i).toNat + 1)
  omega

theorem active {c : G.State} {d : G.lift.Config} (h : G.Represents c d) (i : G.Vertex) :
    G.lift.Active d i ↔ (G.degree i : ℤ) ≤ c i := by
  rw [Pile.Active,degree_lift]
  have hi := h i
  have u : 0 < G.offset i := Nat.succ_pos _
  omega

theorem next {c : G.State} {d : G.lift.Config} {i : G.Vertex}
    (h : G.Represents c d) (p : G.lift.Active d i) :
    G.Represents (G.fire c i) (G.lift.fire d i) := by
  intro j
  have hj := h j
  have a := p.2
  rw [degree_lift] at a
  change (↑(d j + (G.arc i j + if j = i then G.offset i else 0) -
    if j = i then G.lift.degree i else 0) : ℤ) = G.fire c i j + G.offset j
  rw [degree_lift,fire]
  by_cases eq : j = i
  · subst j; simp only [↓reduceIte]; omega
  · simp only [eq,↓reduceIte]; omega

theorem forward {c : G.State} (r : G.Reach c) : ∃ k d, G.lift.Run k d ∧ G.Represents c d := by
  induction r with
  | start => exact ⟨0,_,.start,G.initial⟩
  | @step c i _ p ih =>
    obtain ⟨k,d,r,h⟩ := ih
    have a := (G.active h i).mpr p
    exact ⟨k+1,_,.step r a,G.next h a⟩

theorem backward {k : ℕ} {d : G.lift.Config} (r : G.lift.Run k d) :
    ∃ c, G.Reach c ∧ G.Represents c d := by
  induction r with
  | start => exact ⟨_,.start,G.initial⟩
  | @step k d i _ p ih =>
    obtain ⟨c,r,h⟩ := ih
    exact ⟨_,.step r ((G.active h i).mp p),G.next h p⟩

theorem halts_lift : G.lift.Halts ↔ G.Halts := by
  constructor
  · rintro ⟨k,d,r,s⟩
    obtain ⟨c,q,h⟩ := G.backward r
    exact ⟨c,q,fun i => lt_of_not_ge fun a => s i ((G.active h i).mpr a)⟩
  · rintro ⟨c,q,s⟩
    obtain ⟨k,d,r,h⟩ := G.forward q
    exact ⟨k,d,r,fun i a => (s i).not_ge ((G.active h i).mp a)⟩

/-- Signed firings. A negative entry means borrowing, the inverse of
lending along all outgoing edges. -/
def transfer (x : G.State) (i : G.Vertex) :=
  G.start i + (∑ j, (G.arc j i : ℤ) * x j) - (G.degree i : ℤ) * x i

def Winnable := ∃ x : G.State, ∀ i, 0 ≤ G.transfer x i

abbrev divisor := System.plain G.pos (fun i => ⟨fun j => G.arc j i,G.start i⟩)

theorem negated (h : G.Balanced) (x : G.State) :
    G.divisor.Satisfied (-x) ↔ ∀ i, 0 ≤ G.transfer x i := by
  have t (i : G.Vertex) :
      (∑ j, (G.arc j i : ℤ) * (-x j - -x i)) ≤ G.start i ↔ 0 ≤ G.transfer x i := by
    unfold transfer
    rw [h i,Nat.cast_sum,Finset.sum_mul]
    simp only [mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    omega
  constructor
  · intro p i
    obtain ⟨_,q⟩ := p i (0 : Fin 1)
    exact (t i).mp q
  · exact fun p i _ => ⟨(0 : Fin 1),(t i).mpr (p i)⟩

theorem divisor_iff (h : G.Balanced) : G.divisor.problem.feasible ↔ G.Winnable := by
  rw [System.feasible_iff]
  constructor
  · rintro ⟨x,p⟩
    exact ⟨-x,(G.negated h (-x)).mp (by
      have e : - -x = x := neg_neg _
      exact e.symm ▸ p)⟩
  · rintro ⟨x,p⟩
    exact ⟨-x,(G.negated h x).mpr p⟩

end Ledger
end ChipFiring

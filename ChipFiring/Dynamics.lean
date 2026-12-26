import ChipFiring.Potential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra

/-!
# Ordinary chip-firing

An arc multiplicity counts parallel directed edges. A vertex with no
outgoing arcs is inert. The semantics below refer only to actual moves
on nonnegative configurations. The comparison with arbitrary scripts
is a theorem, and does not require balance.
-/

namespace ChipFiring

structure Pile where
  n : ℕ
  pos : 0 < n
  arc : Fin n → Fin n → ℕ
  initial : Fin n → ℕ

namespace Pile
open Potential
variable (G : Pile)

abbrev Vertex := Fin G.n
abbrev Config := G.Vertex → ℕ

def degree (i : G.Vertex) := ∑ j, G.arc i j
def incoming (i : G.Vertex) := ∑ j, G.arc j i
def Balanced := ∀ i, G.degree i = G.incoming i
def Symmetric := ∀ i j, G.arc i j = G.arc j i

theorem symmetric_balanced (h : G.Symmetric) : G.Balanced :=
  fun i => Finset.sum_congr rfl (fun j _ => h i j)

def Active (c : G.Config) (i : G.Vertex) := 0 < G.degree i ∧ G.degree i ≤ c i
def Stable (c : G.Config) := ∀ i, ¬ G.Active c i

def fire (c : G.Config) (i : G.Vertex) : G.Config :=
  fun j => c j + G.arc i j - if j = i then G.degree i else 0

/-- Only active vertices may be fired. -/
inductive Run : ℕ → G.Config → Prop
  | start : Run 0 G.initial
  | step {k c i} : Run k c → G.Active c i → Run (k+1) (G.fire c i)

def Halts := ∃ k c, G.Run k c ∧ G.Stable c

def AllBounded := ∃ K, ∀ k c, G.Run k c → k ≤ K

def Infinite := ∃ (c : ℕ → G.Config) (v : ℕ → G.Vertex), c 0 = G.initial ∧
  ∀ k, G.Active (c k) (v k) ∧ c (k+1) = G.fire (c k) (v k)

/-- Total inflow at i when the script x is fired. -/
def arrivals (x : G.Config) (i : G.Vertex) := ∑ j, G.arc j i * x j

def Account (c x : G.Config) :=
  ∀ i, c i + G.degree i * x i = G.initial i + G.arrivals x i

/-- Only an upper bound on the putative final pile is imposed. A script
need not be legal, nor need the putative final pile be nonnegative. -/
def Stops (x : G.Config) := ∀ i, 0 < G.degree i →
    G.initial i + G.arrivals x i < G.degree i * (x i + 1)

theorem account_iff {c x : G.Config} (h : G.Account c x) : G.Stable c ↔ G.Stops x := by
  constructor
  · intro s i pos
    have a : c i < G.degree i := Nat.lt_of_not_ge (fun z => s i ⟨pos,z⟩)
    rw [←h i,Nat.mul_succ]
    omega
  · intro s i a
    have p := s i a.1
    rw [←h i,Nat.mul_succ] at p
    exact (not_lt_of_ge a.2) (by omega)

theorem more (x : G.Config) (a i : G.Vertex) :
    G.arrivals (bump x a) i = G.arrivals x i + G.arc a i := by
  simp [arrivals,bump,mul_add,Finset.sum_add_distrib,mul_ite]

theorem account_step {c x : G.Config} {a : G.Vertex}
    (h : G.Account c x) (p : G.Active c a) :
    G.Account (G.fire c a) (bump x a) := by
  intro i
  rw [more,←add_assoc,←h i]
  unfold fire bump
  by_cases t : i = a
  · subst i
    have e := p.2
    simp only [↓reduceIte,Nat.mul_succ]
    omega
  · simp [t]
    omega

theorem below {c x y : G.Config} {a : G.Vertex}
    (h : G.Account c x) (p : G.Active c a) (s : G.Stops y) (le : ∀ i, x i ≤ y i) :
    ∀ i, bump x a i ≤ y i := by
  intro i
  by_cases t : i = a
  · subst i
    have e : G.arrivals x a ≤ G.arrivals y a :=
      Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (le j))
    have u := s a p.1
    have v := h a
    have w := p.2
    rw [Nat.mul_succ] at u
    simp only [bump,↓reduceIte]
    by_contra! bad
    have z := Nat.mul_le_mul_left (G.degree a) (show y a ≤ x a by omega)
    omega
  · simpa [bump,t] using le i

/-- Least action for every finite legal prefix. -/
theorem least_action {k : ℕ} {c : G.Config} (r : G.Run k c) :
    ∃ x, G.Account c x ∧ (∑ i, x i) = k ∧ ∀ y, G.Stops y → ∀ i, x i ≤ y i := by
  induction r with
  | start =>
    exact ⟨fun _ => 0,by simp [Account,arrivals],by simp,by simp⟩
  | @step k c i _ a ih =>
    obtain ⟨x,h,t,l⟩ := ih
    exact ⟨bump x i,G.account_step h a,(bump_total ..).trans (by rw [t]),
      fun y s => G.below h a s (l y s)⟩

theorem stops_bounded {x : G.Config} (h : G.Stops x) :
    ∀ k c, G.Run k c → k ≤ ∑ i, x i := by
  intro k c a
  obtain ⟨y,_,t,l⟩ := G.least_action a
  rw [←t]
  exact Finset.sum_le_sum (fun i _ => l x h i)

theorem halts_stops (h : G.Halts) : ∃ x, G.Stops x := by
  obtain ⟨k,c,r,s⟩ := h
  obtain ⟨x,hx,_⟩ := G.least_action r
  exact ⟨x,(G.account_iff hx).mp s⟩

theorem endless_of_not (h : ¬ G.Halts) : G.Infinite := by
  classical
  let State := {c : G.Config // ∃ k, G.Run k c}
  have avail : ∀ a : State, ∃ i, G.Active a.val i := by
    rintro ⟨c,k,r⟩
    by_contra! e
    exact h ⟨k,c,r,e⟩
  let act := fun a => Classical.choose (avail a)
  let next : State → State := fun a => ⟨G.fire a.val (act a),by
    obtain ⟨k,hk⟩ := a.property
    exact ⟨k+1,.step hk (Classical.choose_spec (avail a))⟩⟩
  let s (k : ℕ) := next^[k] (⟨G.initial,0,.start⟩ : State)
  refine ⟨fun k => (s k).val,fun k => act (s k),rfl,fun k => ?_⟩
  have step : s (k+1) = next (s k) := Function.iterate_succ_apply' .. 
  exact ⟨Classical.choose_spec (avail (s k)),congrArg Subtype.val step⟩

theorem bounded_not_infinite (h : G.AllBounded) : ¬ G.Infinite := by
  rintro ⟨c,v,start,move⟩
  have pre (k : ℕ) : G.Run k (c k) := by
    induction k with
    | zero => rw [start]; exact .start
    | succ k ih => rw [(move k).2]; exact .step ih (move k).1
  obtain ⟨K,b⟩ := h
  exact Nat.not_succ_le_self _ (b _ _ (pre (K+1)))

theorem halts_iff_stops : G.Halts ↔ ∃ x, G.Stops x := by
  refine ⟨G.halts_stops,?_⟩
  rintro ⟨x,s⟩
  by_contra h
  exact G.bounded_not_infinite ⟨_,G.stops_bounded s⟩ (G.endless_of_not h)

theorem halts_iff_bounded : G.Halts ↔ G.AllBounded := by
  rw [halts_iff_stops]
  constructor
  · rintro ⟨x,s⟩
    exact ⟨_,G.stops_bounded s⟩
  · intro h
    rw [←halts_iff_stops]
    exact of_not_not (fun t => G.bounded_not_infinite h (G.endless_of_not t))

theorem halts_iff_no_infinite : G.Halts ↔ ¬ G.Infinite :=
  ⟨fun h => G.bounded_not_infinite (G.halts_iff_bounded.mp h),
    fun h => of_not_not (fun t => h (G.endless_of_not t))⟩

/-- Every legal stabilization has the same final piles and length. -/
theorem unique {k l : ℕ} {c d : G.Config} (r : G.Run k c) (s : G.Stable c)
    (r' : G.Run l d) (s' : G.Stable d) : k = l ∧ c = d := by
  obtain ⟨x,hx,tx,px⟩ := G.least_action r
  obtain ⟨y,hy,ty,py⟩ := G.least_action r'
  have e : x = y := funext fun i => le_antisymm (px y ((G.account_iff hy).mp s') i)
    (py x ((G.account_iff hx).mp s) i)
  subst y
  exact ⟨tx.symm.trans ty,funext fun i => Nat.add_right_cancel ((hx i).trans (hy i).symm)⟩

end Pile
end ChipFiring

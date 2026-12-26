import ChipFiring.Machine.Coordinates

/-!
# Recovering a stabilization

Counted runs refine the original move semantics. Independent coordinate
queries are consistent because legal stabilization realizes the least
nonnegative solution simultaneously at all coordinates.
-/
namespace ChipFiring.Pile
open Machine Potential

variable (G : Pile)

/-- Count the moves at each vertex in an actual legal run. -/
inductive Counted : ℕ → G.Config → G.Config → Prop
  | start : Counted 0 G.initial (fun _ => 0)
  | step {k c x i} : Counted k c x → G.Active c i →
      Counted (k+1) (G.fire c i) (bump x i)

theorem count_run {k : ℕ} {c : G.Config} (r : G.Run k c) : ∃ x, G.Counted k c x := by
  induction r with
  | start => exact ⟨_,.start⟩
  | @step k c i _ a ih =>
    obtain ⟨x,t⟩ := ih
    exact ⟨_,.step t a⟩

theorem counted_spec {k : ℕ} {c x : G.Config} (r : G.Counted k c x) :
    G.Run k c ∧ G.Account c x ∧ (∑ j, x j) = k ∧
      ∀ y, G.Stops y → ∀ i, x i ≤ y i := by
  induction r with
  | start => exact ⟨.start,by simp [Account,arrivals],by simp,by simp⟩
  | @step k c x i _ a ih =>
    obtain ⟨r,h,t,l⟩ := ih
    exact ⟨.step r a,G.account_step h a,(bump_total ..).trans (by rw [t]),
      fun y s => G.below h a s (l y s)⟩

noncomputable def odometer : G.Config := G.system.problem.solution

noncomputable def finalPiles : G.Config :=
  fun i => G.initial i + G.arrivals G.odometer i - G.degree i * G.odometer i

noncomputable def duration := ∑ i, G.odometer i

theorem counted_eq (bal : G.Balanced) {k : ℕ} {c x : G.Config}
    (r : G.Counted k c x) (s : G.Stable c) :
    x = G.odometer ∧ c = G.finalPiles ∧ k = G.duration := by
  obtain ⟨q,h,t,l⟩ := G.counted_spec r
  have hx := (G.account_iff h).mp s
  have sol := G.system.problem.solution_ok ((G.reduction bal).mpr ⟨k,c,q,s⟩)
  have stop : G.Stops G.odometer := fun i =>
    (G.row_spec bal i G.odometer).mp (sol.1 i (0 : Fin 1)).choose_spec
  have le : ∀ i, G.odometer i ≤ x i :=
    sol.2 x (fun i _ => ⟨(0 : Fin 1),(G.row_spec bal i x).mpr (hx i)⟩)
  have eq : x = G.odometer := funext fun i => le_antisymm (l _ stop i) (le i)
  subst x
  refine ⟨rfl,?_,t.symm⟩
  funext i
  rw [finalPiles,←h i,Nat.add_sub_cancel]

theorem exact_stabilization (bal : G.Balanced) (h : G.Halts) :
    G.Counted G.duration G.finalPiles G.odometer ∧ G.Stable G.finalPiles := by
  obtain ⟨k,c,q,s⟩ := h
  obtain ⟨x,r⟩ := G.count_run q
  obtain ⟨rfl,rfl,rfl⟩ := G.counted_eq bal r s
  exact ⟨r,s⟩

def encodeOutcome {G : Pile} (k : ℕ) (c x : G.Config) : Tape :=
  true :: Wire.pack k.bits (Wire.pack (Wire.table fun i => (x i).bits)
    (Wire.table fun i => (c i).bits))

open Classical in
noncomputable def output (w : Tape) : Tape :=
  let A := parse w
  if A.encode = w ∧ A.Balanced then
    if A.Halts then encodeOutcome (G := A) A.duration A.finalPiles A.odometer else [false]
  else []

theorem output_spec (bal : G.Balanced) :
    (G.Infinite ∧ output G.encode = [false]) ∨
    ∃ k c x, G.Counted k c x ∧ G.Stable c ∧
      output G.encode = encodeOutcome (G := G) k c x := by
  classical
  unfold output
  rw [parse_encode]
  simp only [bal,and_self,↓reduceIte]
  by_cases h : G.Halts
  · exact Or.inr ⟨_,_,_,(G.exact_stabilization bal h).1,
      (G.exact_stabilization bal h).2,ite_eq_left h⟩
  · rw [halts_iff_no_infinite,not_not] at h
    exact Or.inl ⟨h,ite_eq_right (fun u => (G.halts_iff_no_infinite.mp u) h)⟩

theorem rejects (w : Tape) :
    output w = [] ↔ ¬ ∃ A : Pile, A.encode = w ∧ A.Balanced := by
  classical
  have t : (parse w).encode = w ∧ (parse w).Balanced ↔ ∃ A : Pile, A.encode = w ∧ A.Balanced := by
    constructor
    · exact fun h => ⟨_,h⟩
    · rintro ⟨A,rfl,p⟩
      simp [p]
  rw [←t]
  simp only [output]
  split_ifs <;> simp_all [encodeOutcome]

end ChipFiring.Pile

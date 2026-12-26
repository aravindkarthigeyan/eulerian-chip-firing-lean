-- Reused from the local ChordalMatching project, with renamed imports and namespace.
import ChipFiring.Machine.Programs

/-! Bounded tables and concatenation with varying table sizes. -/
namespace ChipFiring.Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {X Y : Type} {e : X → Tape} {r : Y → Tape}
  {n : X → ℕ}

namespace Poly

theorem table {f : X → ℕ → Y} (p : Unary e n) (d : Y)
    (body : ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : Z → ℕ),
      Poly a e j → Bin a i → Poly a r (fun z => f (j z) (i z))) :
    ListP e r (fun x => (List.range (n x)).map (f x)) := by
  obtain ⟨u⟩ := body Prod.snd Prod.fst (sndP unaryCode e) (fstP unaryCode e).bits
  exact (p.pair (self e)).thenDo (tabulate (f := f) d u)

/-- The loop counter has no bound in the input type of a procedure.
Reduce it modulo the positive table length. This is the identity at
every argument that the tabulating machine will actually use. -/
theorem finTable {f : (x : X) → Fin (n x) → Y} (p : Unary e n)
    (pos : ∀ x, 0 < n x) (d : Y)
    (body : ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : ∀ z, Fin (n (j z))),
      Poly a e j → Bin a (fun z => (i z).val) → Poly a r (fun z => f (j z) (i z))) :
    ListP e r (fun x => (List.finRange (n x)).map (f x)) := by
  let g : X → ℕ → Y := fun x k => f x ⟨k % n x,Nat.mod_lt _ (pos x)⟩
  have h : ListP e r (fun x => (List.range (n x)).map (g x)) := by
    apply p.table d
    intro Z a j i q t
    exact body j (fun z => ⟨i z % n (j z),Nat.mod_lt _ (pos _)⟩) q
      (t.mod (p.bits.comp q))
  apply h.congr
  intro x
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have m : i < n x := by simpa using h₁
    simp [g,Nat.mod_eq_of_lt m]

private theorem fold_append (xs : List Y) (w : Tape) :
    xs.foldl (fun t y => t ++ r y) w = w ++ (xs.map r).flatten := by
  induction xs generalizing w with
  | nil => simp
  | cons y l ih => simp [ih]

private theorem flat_bound (xs : List Y) (i : ℕ) :
    (((xs.take i).map r).flatten).length ≤ (listCode r xs).length := by
  induction xs generalizing i with
  | nil => simp
  | cons y l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons,List.map_cons,List.flatten_cons,List.length_append,
        listCode_length_cons]
      have a := ih i
      omega

theorem flattenCode {f : X → List Y} (p : ListP e r f) (d : Y) :
    WordP e (fun x => ((f x).map r).flatten) := by
  have step : WordP (prodCode r (id : Tape → Tape)) (fun x => x.2 ++ r x.1) :=
    (sndP r id).cat (fstP r id).encoded
  obtain ⟨u⟩ := step
  let m := foldList d u Polynomial.X (by
    intro xs w i
    change (List.foldl _ w (xs.take i)).length ≤ _
    rw [fold_append]
    simp only [List.length_append,id_eq,Polynomial.eval_X]
    have a := flat_bound (r := r) xs i
    omega)
  exact ((p.pair (literal e [])).thenDo m).congr fun x => by
    change (f x).foldl (fun t y => t ++ r y) [] = _
    rw [fold_append,List.nil_append]

theorem flat {f : X → List Tape} (p : ListP e id f) :
    WordP e (fun x => (f x).flatten) :=
  (p.flattenCode []).congr fun _ => by simp

theorem blocks {f : (x : X) → Fin (n x) → Tape} (p : Unary e n)
    (pos : ∀ x, 0 < n x)
    (body : ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : ∀ z, Fin (n (j z))),
      Poly a e j → Bin a (fun z => (i z).val) → WordP a (fun z => f (j z) (i z))) :
    WordP e (fun x => (List.finRange (n x)).flatMap (f x)) :=
  (p.finTable (r := id) (f := f) pos [] body).flat.congr fun _ => by rw [List.flatMap_def]

private theorem concat_single (l : Tape) : (l.map boolCode).flatten = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons,List.flatten_cons,ih]; rfl

theorem unlist {w : X → Tape} (p : ListP e boolCode w) : WordP e w :=
  (p.flattenCode false).congr fun x => concat_single (w x)

end Poly
end ChipFiring.Machine

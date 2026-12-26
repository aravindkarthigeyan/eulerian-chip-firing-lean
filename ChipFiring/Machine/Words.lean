-- Reused from the local ChordalMatching project, with renamed imports and namespace.
import ChipFiring.Machine.Tables

/-! Word operations used for checking and reading raw encodings. -/
namespace ChipFiring.Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {X : Type} {e : X → Tape} {w t : X → Tape} {k : X → ℕ}

namespace Poly

private theorem fold_index (l : Tape) :
    l.reverse.foldl (bitAction Nat.succ (fun _ => 0)) 0 = l.idxOf true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [List.foldl_append,ih,bitAction]

theorem index (p : WordP e w) : Unary e (fun x => (w x).idxOf true) := by
  let v := foldBitsLinear unarySuccessor (constant unaryCode unaryCode 0) 1
    (by intro a; simp [unaryCode]) (by intro a; simp [unaryCode])
  exact ((p.rev.pair (tally e 0)).thenDo v).congr fun _ => fold_index _

private theorem fold_ones (l : Tape) (m : ℕ) :
    l.foldl (bitAction id Nat.succ) m = m + l.count true := by
  induction l generalizing m with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons,ih,List.count_cons]
    cases b <;> simp [bitAction]
    omega

theorem ones (p : WordP e w) : Unary e (fun x => (w x).count true) := by
  let v := foldBitsLinear (identity unaryCode) unarySuccessor 1
    (by intro a; simp [unaryCode]) (by intro a; simp [unaryCode])
  apply ((p.pair (tally e 0)).thenDo v).congr
  intro x
  exact (fold_ones (w x) 0).trans (Nat.zero_add _)

private theorem reverse_fold (w acc : Tape) :
    w.foldl (bitAction (List.cons false) (List.cons true)) acc = w.reverse ++ acc := by
  induction w generalizing acc with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc]
    cases b <;> rfl

private noncomputable def push (b : Bool) :
    Procedure (listCode boolCode) (listCode boolCode) (List.cons b) :=
  (listCons boolCode).comp ((constant (listCode boolCode) boolCode b).pair
    (identity (listCode boolCode)))

theorem asList (p : WordP e w) : ListP e boolCode w := by
  let rep := foldBitsLinear (push false) (push true) 4
    (by intro l; simp only [listCode_length_cons,boolCode,List.length_cons,List.length_nil]; omega)
    (by intro l; simp only [listCode_length_cons,boolCode,List.length_cons,List.length_nil]; omega)
  apply ((p.rev.pair (Poly.const e (listCode boolCode) [])).thenDo rep).congr
  intro x
  change (w x).reverse.foldl (bitAction (List.cons false) (List.cons true)) [] = w x
  rw [reverse_fold,List.reverse_reverse,List.append_nil]

private theorem drop_head (l : Tape) (i : ℕ) :
    (l.drop i).headD false = l.getD i false := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    cases i with
    | zero => rfl
    | succ i => simp

theorem atBit (p : WordP e w) (q : Bin e k) :
    Flag e (fun x => (w x).getD (k x) false) :=
  ((q.pair p.asList).thenDo (listGet boolCode false)).congr fun _ => drop_head _ _

theorem tabBits {f : X → ℕ → Bool} (p : Unary e k)
    (body : ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : Z → ℕ),
      Poly a e j → Bin a i → Flag a (fun z => f (j z) (i z))) :
    WordP e (fun x => (List.range (k x)).map (f x)) :=
  (p.table (f := f) (r := boolCode) false body).unlist

private theorem equality_test (u v : Tape) :
    (decide (u.length = v.length) &&
      decide (((List.range u.length).map
        (fun i => xor (u.getD i false) (v.getD i false))).count true = 0)) =
      decide (u = v) := by
  rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    decide_eq_true_eq,List.count_eq_zero]
  constructor
  · rintro ⟨l,h⟩
    apply List.ext_getElem l
    intro i a b
    have z : xor (u.getD i false) (v.getD i false) ≠ true :=
      fun eq => h (List.mem_map.mpr ⟨i,List.mem_range.mpr a,eq⟩)
    simp only [List.getD,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,
      Option.getD_some] at z
    cases s : u[i] <;> cases t : v[i] <;> simp [s,t] at z ⊢
  · rintro rfl
    refine ⟨rfl,?_⟩
    intro h
    obtain ⟨i,_,v⟩ := List.mem_map.mp h
    simp at v

theorem sameWord (p : WordP e w) (q : WordP e t) :
    Flag e (fun x => decide (w x = t x)) := by
  have h := p.len.tabBits
    (f := fun x i => xor ((w x).getD i false) ((t x).getD i false))
    (fun _ _ j i => ((((p.comp j).atBit i).pair ((q.comp j).atBit i)).thenDo boolXor))
  exact ((p.len.bits.eq q.len.bits).and (h.ones.bits.eq (num e 0))).congr
    fun _ => equality_test _ _

end Poly
end ChipFiring.Machine

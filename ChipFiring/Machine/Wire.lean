-- Reused from the local ChordalMatching project, with renamed imports and namespace.
import ChipFiring.Machine.LongBits

/-! Self-delimiting fields. A tag consists of a run of zeros and a
one. A framed word carries a tag specifying its bit length. -/
namespace ChipFiring.Machine
namespace Wire

def tag (n : ℕ) (w : Tape) : Tape := List.replicate n false ++ true :: w
def read (w : Tape) := w.idxOf true
def body (w : Tape) := w.drop (read w + 1)
def pack (a b : Tape) := tag a.length (a ++ b)
def fst (w : Tape) := (body w).take (read w)
def snd (w : Tape) := (body w).drop (read w)
def frame (w : Tape) := pack w []
def fields (l : List Tape) := l.flatMap frame
def item (w : Tape) (k : ℕ) := fst (snd^[k] w)

@[simp] theorem read_tag (n : ℕ) (w : Tape) : read (tag n w) = n := by
  unfold read tag
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih]

@[simp] theorem body_tag (n : ℕ) (w : Tape) : body (tag n w) = w := by
  rw [body,read_tag,tag,←List.drop_drop]
  simp

@[simp] theorem fst_pack (a b : Tape) : fst (pack a b) = a := by simp [fst,pack]

@[simp] theorem snd_pack (a b : Tape) : snd (pack a b) = b := by simp [snd,pack]

theorem snd_short (w : Tape) : (snd w).length ≤ w.length := by
  simp only [snd,body,List.length_drop]
  omega

theorem fields_cons (w : Tape) (l : List Tape) : fields (w :: l) = pack w (fields l) := by
  simp [fields,frame,pack,tag]

theorem item_fields (l : List Tape) (k : ℕ) (h : k < l.length) :
    item (fields l) k = l[k] := by
  unfold item
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at h
    | cons w l => simp [fields_cons]
  | succ k ih =>
    cases l with
    | nil => simp at h
    | cons w l =>
      rw [Function.iterate_succ_apply,fields_cons,snd_pack]
      exact ih l (by simpa using h)

def table {n : ℕ} (f : Fin n → Tape) := fields ((List.finRange n).map f)

@[simp] theorem item_table {n : ℕ} (f : Fin n → Tape) (i : Fin n) :
    item (table f) i.val = f i := by
  rw [table,item_fields _ _ (by simp),List.getElem_map,List.getElem_finRange]
  rfl

end Wire

open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure
theorem count_initial (m a : ℕ) :
    ((List.range m).map fun i => decide (i < a)).count true = min a m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.count_append,ih]
    by_cases h : m < a <;> simp [h] <;> omega

namespace Poly
variable {X : Type} {e : X → Tape} {n k : X → ℕ} {w v : X → Tape}

theorem bounded (h : Bin e k) (b : Unary e n) (hk : ∀ x, k x ≤ n x) : Unary e k := by
  have c := b.tabBits (f := fun x i => decide (i < k x))
    (fun _ _ j i => i.lt (h.comp j))
  exact c.ones.congr fun x => by rw [count_initial,Nat.min_eq_left (hk x)]

theorem take (p : WordP e w) (h : Bin e k) : WordP e (fun x => (w x).take (k x)) :=
  (p.rev.drop (p.len.bits.sub h)).rev.congr fun x => by rw [←List.reverse_take,List.reverse_reverse]

theorem tag (h : Unary e n) (p : WordP e w) :
    WordP e (fun x => Wire.tag (n x) (w x)) := by
  have c := h.tabBits (f := fun _ _ => false) (fun _ _ _ _ => bit _ false)
  exact (c.cat ((bit e true).prepend p)).congr fun x => by simp [Wire.tag,List.map_const']

theorem pack (p : WordP e w) (q : WordP e v) :
    WordP e (fun x => Wire.pack (w x) (v x)) := p.len.tag (p.cat q)

theorem dump {f : (x : X) → Fin (n x) → Tape} (p : Unary e n)
    (pos : ∀ x, 0 < n x)
    (body : ∀ {Z : Type} {a : Z → Tape} (j : Z → X) (i : ∀ z, Fin (n (j z))),
      Poly a e j → Bin a (fun z => (i z).val) → WordP a (fun z => f (j z) (i z))) :
    WordP e (fun x => Wire.table (f x)) := by
  have h := p.blocks (f := fun x i => Wire.frame (f x i)) pos
    (fun j i a b => (body j i a b).pack (literal _ []))
  exact h.congr fun _ => by simp [Wire.table,Wire.fields,List.flatMap_map]

theorem readTag (p : WordP e w) : Unary e (fun x => Wire.read (w x)) := p.index

theorem tailTag (p : WordP e w) : WordP e (fun x => Wire.body (w x)) :=
  p.drop (p.readTag.bits.add (num e 1))

theorem leftWord (p : WordP e w) : WordP e (fun x => Wire.fst (w x)) :=
  p.tailTag.take p.readTag.bits

theorem rightWord (p : WordP e w) : WordP e (fun x => Wire.snd (w x)) :=
  p.tailTag.drop p.readTag.bits

theorem item (p : WordP e w) (h : Unary e k) :
    WordP e (fun x => Wire.item (w x) (k x)) := by
  obtain ⟨u⟩ := (Poly.self (id : Tape → Tape)).rightWord
  let r := u.iterate Polynomial.X (by
    intro n a i hi
    have c : (Wire.snd^[i] a).length ≤ a.length := by
      clear hi
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (Wire.snd_short _).trans ih
    simp only [Polynomial.eval_X,id_eq]
    exact c.trans (Nat.le_add_left _ _))
  exact ((h.pair p).thenDo r).leftWord

end Poly
end ChipFiring.Machine

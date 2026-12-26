-- Reused from the local ChordalMatching project, with renamed imports and namespace.
import OAI.Computability.QuantumFactoring.BitStackUnary
import OAI.Computability.QuantumFactoring.BitStackDivision
import OAI.Computability.QuantumFactoring.BitStackTabulate
import OAI.Computability.QuantumFactoring.BitStackListIndex
import OAI.Computability.QuantumFactoring.BitStackListFold
import OAI.Computability.QuantumFactoring.BitStackListOps
import OAI.Computability.QuantumFactoring.BitStackBooleans
import OAI.Computability.QuantumFactoring.BitStackWords
import OAI.Computability.QuantumFactoring.BitStackFold
import OAI.Computability.QuantumFactoring.BitStackConstants
import OAI.Computability.QuantumFactoring.BitStackProducts
import OAI.Computability.QuantumFactoring.BitStackBasicProcedures

/-!
# Composing polynomial-time bit procedures

The inputs of a family may have different dimensions. Each closure
lemma records existence of a *single* finite procedure, uniformly
over the entire family. Binary integer size and unary loop bounds
are kept separate.
-/
namespace ChipFiring.Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.ExactQuantumFactoring.BitStackProgram.Procedure

abbrev Tape := List Bool

def Poly {X Y : Type} (e : X → Tape) (r : Y → Tape) (f : X → Y) : Prop :=
  Nonempty (Procedure e r f)

abbrev Bin {X : Type} (e : X → Tape) := Poly e Nat.bits
abbrev Unary {X : Type} (e : X → Tape) := Poly e unaryCode
abbrev Flag {X : Type} (e : X → Tape) := Poly e boolCode
abbrev WordP {X : Type} (e : X → Tape) := Poly e (id : Tape → Tape)
abbrev ListP {X Y : Type} (e : X → Tape) (r : Y → Tape) := Poly e (listCode r)

variable {X Y Z : Type} {e : X → Tape} {r : Y → Tape} {s : Z → Tape}
    {f g : X → Y} {a b : X → ℕ} {p q : X → Bool} {w t : X → Tape}

namespace Poly

theorem self (e : X → Tape) : Poly e e id := ⟨identity e⟩

theorem const (e : X → Tape) (r : Y → Tape) (y : Y) : Poly e r (fun _ => y) :=
  ⟨constant e r y⟩

theorem congr (h : Poly e r f) (eq : ∀ x, f x = g x) : Poly e r g := by
  obtain ⟨u⟩ := h
  exact ⟨u.congrFun eq⟩

theorem thenDo {j : Y → Z} (h : Poly e r f) (k : Procedure r s j) :
    Poly e s (fun x => j (f x)) := by
  obtain ⟨u⟩ := h
  exact ⟨k.comp u⟩

theorem comp {j : Z → X} (h : Poly e r f) (k : Poly s e j) :
    Poly s r (fun z => f (j z)) := by
  obtain ⟨u⟩ := h
  exact k.thenDo u

theorem pair {g : X → Z} (h : Poly e r f) (k : Poly e s g) :
    Poly e (prodCode r s) (fun x => (f x,g x)) := by
  obtain ⟨u⟩ := h
  obtain ⟨v⟩ := k
  exact ⟨u.pair v⟩

theorem fstP (e : X → Tape) (r : Y → Tape) : Poly (prodCode e r) e Prod.fst :=
  ⟨first e r⟩

theorem sndP (e : X → Tape) (r : Y → Tape) : Poly (prodCode e r) r Prod.snd :=
  ⟨second e r⟩

theorem reindex (h : Poly e r f) (j : Z → X) :
    Poly (fun z => e (j z)) r (fun z => f (j z)) := by
  obtain ⟨u⟩ := h
  exact ⟨{ K := u.K, finiteK := u.finiteK, decideK := u.decideK, input := u.input,
           output := u.output, program := u.program, bound := u.bound, runs := fun z => u.runs (j z) }⟩

theorem encoded (h : Poly e r f) : WordP e (fun x => r (f x)) := by
  obtain ⟨u⟩ := h
  exact ⟨{ K := u.K, finiteK := u.finiteK, decideK := u.decideK, input := u.input,
           output := u.output, program := u.program, bound := u.bound, runs := u.runs }⟩

theorem of_encoded (h : WordP e (fun x => r (f x))) : Poly e r f := by
  obtain ⟨u⟩ := h
  exact ⟨{ K := u.K, finiteK := u.finiteK, decideK := u.decideK, input := u.input,
           output := u.output, program := u.program, bound := u.bound, runs := u.runs }⟩

theorem pick (h : Flag e p) (yes : Poly e r f) (no : Poly e r g) :
    Poly e r (fun x => if p x then f x else g x) := by
  obtain ⟨u⟩ := yes
  obtain ⟨v⟩ := no
  exact (h.pair (self e)).thenDo (choose v u)

theorem test {P : X → Prop} [∀ x, Decidable (P x)] (h : Flag e (fun x => decide (P x)))
    (yes : Poly e r f) (no : Poly e r g) :
    Poly e r (fun x => if P x then f x else g x) :=
  (h.pick yes no).congr fun _ => by simp

theorem neg (h : Flag e p) : Flag e (fun x => !p x) := h.thenDo boolNot

theorem and (h : Flag e p) (k : Flag e q) : Flag e (fun x => p x && q x) :=
  (h.pair k).thenDo boolAnd

theorem or (h : Flag e p) (k : Flag e q) : Flag e (fun x => p x || q x) :=
  (h.pair k).thenDo boolOr

theorem prepend (h : Flag e p) (k : WordP e w) : WordP e (fun x => p x :: w x) :=
  (h.pair k).thenDo cons

theorem cat (h : WordP e w) (k : WordP e t) : WordP e (fun x => w x ++ t x) :=
  (h.pair k).thenDo append

theorem rev (h : WordP e w) : WordP e (fun x => (w x).reverse) := h.thenDo reverse

theorem len (h : WordP e w) : Unary e (fun x => (w x).length) := h.thenDo length

theorem bits (h : Unary e a) : Bin e a := h.thenDo unaryToBits

theorem uadd (h : Unary e a) (k : Unary e b) : Unary e (fun x => a x + b x) :=
  (h.pair k).thenDo unaryAdd

theorem umul (h : Unary e a) (k : Unary e b) : Unary e (fun x => a x * b x) :=
  (h.pair k).thenDo unaryMul

theorem usub (h : Unary e a) (k : Unary e b) : Unary e (fun x => a x - b x) :=
  (h.pair k).thenDo unarySub

theorem add (h : Bin e a) (k : Bin e b) : Bin e (fun x => a x + b x) :=
  (h.pair k).thenDo binaryAdd

theorem mul (h : Bin e a) (k : Bin e b) : Bin e (fun x => a x * b x) :=
  (h.pair k).thenDo binaryMul

theorem sub (h : Bin e a) (k : Bin e b) : Bin e (fun x => a x - b x) :=
  (h.pair k).thenDo binarySub

theorem div (h : Bin e a) (k : Bin e b) : Bin e (fun x => a x / b x) :=
  (h.pair k).thenDo binaryDiv

theorem mod (h : Bin e a) (k : Bin e b) : Bin e (fun x => a x % b x) :=
  (h.pair k).thenDo binaryMod

theorem le (h : Bin e a) (k : Bin e b) : Flag e (fun x => decide (a x ≤ b x)) :=
  (h.pair k).thenDo binaryLe

theorem lt (h : Bin e a) (k : Bin e b) : Flag e (fun x => decide (a x < b x)) :=
  (h.pair k).thenDo binaryLt

theorem eq (h : Bin e a) (k : Bin e b) : Flag e (fun x => decide (a x = b x)) := by
  apply ((h.le k).and (k.le h)).congr
  intro x
  rw [Bool.eq_iff_iff,Bool.and_eq_true]
  simp only [decide_eq_true_eq]
  omega

end Poly

theorem num (e : X → Tape) (a : ℕ) : Bin e (fun _ => a) := Poly.const e Nat.bits a
theorem tally (e : X → Tape) (a : ℕ) : Unary e (fun _ => a) := Poly.const e unaryCode a
theorem bit (e : X → Tape) (p : Bool) : Flag e (fun _ => p) := Poly.const e boolCode p
theorem literal (e : X → Tape) (w : Tape) : WordP e (fun _ => w) := Poly.const e id w

end ChipFiring.Machine

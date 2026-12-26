import ChipFiring.Ledger

namespace ChipFiring
open Machine
open OAI.ExactQuantumFactoring.BitStackProgram
open OAI.Optimization.LinearProgramming.OracleSpec

namespace Machine

def signedCode (z : ℤ) := Wire.pack z.toNat.bits (-z).toNat.bits
def readSigned (w : Tape) : ℤ := (binaryValue (Wire.fst w) : ℤ) - binaryValue (Wire.snd w)

@[simp] theorem read_signed (z : ℤ) : readSigned (signedCode z) = z := by
  simp only [signedCode,readSigned,Wire.fst_pack,Wire.snd_pack,binaryValue_bits]
  omega

theorem Poly.writeZ {X : Type} {e : X → Tape} {z : X → ℤ} (p : Signed e z) :
    WordP e (fun x => signedCode (z x)) := p.nonnegPart.encoded.pack p.opp.nonnegPart.encoded

theorem Poly.readZ {X : Type} {e : X → Tape} {w : X → Tape} (p : WordP e w) :
    Signed e (fun x => readSigned (w x)) := p.leftWord.value.int.minus p.rightWord.value.int

end Machine

namespace Ledger

def encode (G : Ledger) : Tape :=
  Wire.tag (G.n - 1) (Wire.table fun i =>
    Wire.pack (signedCode (G.start i)) (Wire.table fun j => (G.arc i j).bits))

def readTable (n : ℕ) (w : Tape) : Ledger where
  n := n + 1
  pos := Nat.succ_pos _
  start i := readSigned (Wire.fst (Wire.item w i.val))
  arc i j := binaryValue (Wire.item (Wire.snd (Wire.item w i.val)) j.val)

def parse (w : Tape) := readTable (Wire.read w) (Wire.body w)

@[simp] theorem parse_encode (G : Ledger) : parse G.encode = G := by
  obtain ⟨n,h,a,b⟩ := G
  cases n with
  | zero => omega
  | succ n =>
    simp only [parse,encode,Nat.add_sub_cancel,Wire.read_tag,Wire.body_tag]
    simp [readTable,binaryValue_bits]

def halting (w : Tape) := ∃ G : Ledger, G.encode = w ∧ G.Balanced ∧ G.Halts
def undirected (w : Tape) := ∃ G : Ledger, G.encode = w ∧ G.Symmetric ∧ G.Halts
def effective (w : Tape) := ∃ G : Ledger, G.encode = w ∧ G.Symmetric ∧ G.Winnable
def eulerianEffective (w : Tape) := ∃ G : Ledger, G.encode = w ∧ G.Balanced ∧ G.Winnable

end Ledger

namespace Machine

structure LedgerP {X : Type} (e : X → Tape) (G : X → Ledger) : Prop where
  size : Unary e (fun x => (G x).n)
  chips : VectorP e (fun x => (G x).start)
  arc : ∀ {Z : Type} {d : Z → Tape} (l : Z → X) (i j : ∀ z, (G (l z)).Vertex),
    Poly d e l → Bin d (fun z => (i z).val) → Bin d (fun z => (j z).val) →
      Bin d (fun z => (G (l z)).arc (i z) (j z))

namespace LedgerP
variable {X : Type} {e : X → Tape} {G : X → Ledger}

theorem raw : LedgerP id Ledger.parse := by
  have q := Poly.self (id : Tape → Tape)
  have s := q.readTag.uadd (tally id 1)
  refine ⟨s,?_,?_⟩
  · intro Z d l i h b
    have t := b.bounded (s.comp h) (fun z => (i z).isLt.le)
    exact ((q.tailTag.comp h).item t).leftWord.readZ
  · intro Z d l i j h b c
    have t := b.bounded (s.comp h) (fun z => (i z).isLt.le)
    have u := c.bounded (s.comp h) (fun z => (j z).isLt.le)
    exact (((q.tailTag.comp h).item t).rightWord.item u).value

variable (p : LedgerP e G)
include p

theorem writing : WordP e (fun x => (G x).encode) := by
  refine (p.size.usub (tally e 1)).tag ?_
  refine p.size.dump (fun x => (G x).pos) (f := fun x i =>
    Wire.pack (signedCode ((G x).start i)) (Wire.table fun j => ((G x).arc i j).bits)) ?_
  intro Y r l i h b
  refine (p.chips l i h b).writeZ.pack ?_
  refine (p.size.comp h).dump (fun y => (G (l y)).pos)
    (f := fun y j => ((G (l y)).arc (i y) j).bits) ?_
  intro Z d k j t c
  exact (p.arc _ _ j (h.comp t) (b.comp t) c).encoded

theorem lifted : PileP e (fun x => (G x).lift) := by
  refine ⟨p.size,?_,?_⟩
  · intro Z d l i h b
    exact (p.chips l i h b).nonnegPart.add (num d 1)
  · intro Z d l i j h b c
    have off := (p.chips l i h b).opp.nonnegPart.add (num d 1)
    apply ((p.arc l i j h b c).add ((c.eq b).test off (num d 0))).congr
    intro z
    simp [Ledger.lift,Ledger.offset,Fin.val_inj]

theorem balanced : Decides e (fun x => (G x).Balanced) :=
  p.lifted.balanced.ext fun x => (G x).balance_lift

theorem symmetric : Decides e (fun x => (G x).Symmetric) := by
  refine p.size.allFin (fun x => (G x).pos)
    (A := fun x i => ∀ j, (G x).arc i j = (G x).arc j i) ?_
  intro Y d l i h b
  refine (p.size.comp h).allFin (fun y => (G (l y)).pos)
    (A := fun y j => (G (l y)).arc (i y) j = (G (l y)).arc j (i y)) ?_
  intro Z f k j a c
  exact Decides.of_flag ((p.arc _ _ j (h.comp a) (b.comp a) c).eq
    (p.arc _ j _ (h.comp a) c (b.comp a)))

theorem divisor : SystemP e (fun x => (G x).divisor) := by
  refine plainP p.size (fun x => (G x).pos)
    (f := fun x i => ⟨fun j => (G x).arc j i,(G x).start i⟩) ?_
  intro Y d l i h b
  exact ⟨p.chips l i h b,fun k j a c => p.arc _ j _ (h.comp a) c (b.comp a)⟩

end LedgerP

theorem signedP {C : Ledger → Prop} (p : Decides id (fun w => C (Ledger.parse w)))
    (h : ∀ G, C G → G.Balanced) (esr : ExtremalSignRecovery) :
    Decides id (language Ledger.encode fun G => C G ∧ G.Halts) := by
  refine canonical (L := fun G => C G ∧ G.Halts) Ledger.parse_encode LedgerP.raw.writing ?_
  have f := bounded_feasibility LedgerP.raw.lifted.system.access esr
  apply (p.conj f).ext
  intro w
  apply and_congr_right
  intro a
  let G := Ledger.parse w
  exact (G.lift.reduction (G.balance_lift.mpr (h G a))).trans G.halts_lift

theorem dollarP {C : Ledger → Prop} (p : Decides id (fun w => C (Ledger.parse w)))
    (h : ∀ G, C G → G.Balanced) (esr : ExtremalSignRecovery) :
    Decides id (language Ledger.encode fun G => C G ∧ G.Winnable) := by
  refine canonical (L := fun G => C G ∧ G.Winnable) Ledger.parse_encode LedgerP.raw.writing ?_
  have f := bounded_feasibility LedgerP.raw.divisor.access esr
  exact (p.conj f).ext fun w => and_congr_right fun a => (Ledger.parse w).divisor_iff (h _ a)

end Machine
end ChipFiring

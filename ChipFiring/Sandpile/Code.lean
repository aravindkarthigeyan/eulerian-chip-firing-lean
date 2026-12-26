import ChipFiring.Sandpile.Procedures

/-! A single explicit input for the root-reduction, sandpile and
recurrence computations. -/

namespace ChipFiring
open Machine OAI.ExactQuantumFactoring.BitStackProgram

structure Sandpile where
  G : Ledger
  q : G.Vertex

namespace Sandpile
variable (A : Sandpile)

def encode : Tape := Wire.pack A.q.val.bits A.G.encode

def readAt (G : Ledger) (i : ℕ) : Sandpile := ⟨G,⟨i % G.n,Nat.mod_lt _ G.pos⟩⟩

def parse (v : Tape) := readAt (Ledger.parse (Wire.snd v)) (binaryValue (Wire.fst v))

@[simp] theorem parse_encode : parse A.encode = A := by
  cases A with
  | mk G q =>
    simp only [parse,encode,Wire.fst_pack,Wire.snd_pack,Ledger.parse_encode,binaryValue_bits]
    simp [readAt,Nat.mod_eq_of_lt q.isLt]

def Valid : Prop := A.G.Balanced ∧ A.G.Rooted A.q

def recurrent (v : Tape) :=
  ∃ A : Sandpile, A.encode = v ∧ A.Valid ∧ A.G.Recurrent A.q A.G.start

def reduced (v : Tape) :=
  ∃ A : Sandpile, A.encode = v ∧ A.Valid ∧ A.G.Reduced A.q A.G.start

def valid (v : Tape) := ∃ A : Sandpile, A.encode = v ∧ A.Valid

def vector {n : ℕ} (D : Fin n → ℤ) := Wire.table fun i => signedCode (D i)

@[simp] theorem read_vector {n : ℕ} (D : Fin n → ℤ) (i : Fin n) :
    readSigned (Wire.item (vector D) i.val) = D i := by
  rw [vector,Wire.item_table,read_signed]

def report (u : A.G.Script) (f D R I : A.G.State) :=
  true :: Wire.pack (Wire.table fun i => (u i).bits)
    (Wire.pack (vector f) (Wire.pack (vector D) (Wire.pack (vector R) (vector I))))

noncomputable def result :=
  A.report (A.G.counts A.q A.G.start) (A.G.settled A.q A.G.start)
    (A.G.reduce A.q A.G.start) (A.G.represent A.q A.G.start) (A.G.identity A.q)

open Classical in
noncomputable def output (v : Tape) :=
  let A := parse v
  if A.encode = v ∧ A.Valid then A.result else []

theorem rejects (v : Tape) : output v = [] ↔ ¬ valid v := by
  classical
  have e : (parse v).encode = v ∧ (parse v).Valid ↔ valid v := by
    constructor
    · exact fun h => ⟨_,h⟩
    · rintro ⟨A,rfl,h⟩
      simp [h]
  rw [←e]
  simp only [output]
  split <;> simp_all [result,report]

theorem specification (h : A.Valid) :
    ∃ u f D R I, output A.encode = A.report u f D R I ∧
      A.G.Topple A.q A.G.start f u ∧ A.G.Stable A.q f ∧
      (∀ x c, A.G.Topple A.q A.G.start c x → A.G.Stable A.q c → x = u ∧ c = f) ∧
      (∀ E, D = E ↔ A.G.Equivalent A.G.start E ∧ A.G.Reduced A.q E) ∧
      (A.G.Winnable ↔ 0 ≤ D A.q) ∧
      (∀ E, R = E ↔ A.G.Equivalent A.G.start E ∧ A.G.Recurrent A.q E) ∧
      A.G.Recurrent A.q I ∧
      ∀ c, A.G.Recurrent A.q c → A.G.settled A.q (fun i => c i + I i) = c := by
  obtain ⟨r,s⟩ := A.G.stabilization A.q h.1 h.2 A.G.start
  refine ⟨_,_,_,_,_,?_,r,s,fun _ _ p a => p.exact h.1 a,
    A.G.reduced_iff A.q h.2 _,A.G.effective_at_root A.q h.1 h.2,
    A.G.rep_iff A.q h.1 h.2 _,A.G.identity_spec A.q h.1 h.2⟩
  rw [output,parse_encode]
  simp [h,result]

end Sandpile

namespace Ledger
variable (G : Ledger)

theorem self_equiv (D : G.State) : G.Equivalent D D :=
  ⟨fun _ => 0,by simp [delta]⟩

theorem fixed_reduction (q : G.Vertex) (h : G.Rooted q) (D : G.State) :
    (∀ i, G.reduce q D i = D i) ↔ G.Reduced q D := by
  rw [← funext_iff,G.reduced_iff q h]
  exact and_iff_right (G.self_equiv D)

theorem fixed_recurrence (q : G.Vertex) (bal : G.Balanced) (h : G.Rooted q) (D : G.State) :
    (∀ i, G.represent q D i = D i) ↔ G.Recurrent q D := by
  rw [← funext_iff,G.rep_iff q bal h]
  exact and_iff_right (G.self_equiv D)

end Ledger
end ChipFiring

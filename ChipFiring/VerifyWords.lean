import ChipFiring.Check

/-!
# A verified executable interface on pairs of bit strings

The empty word means rejection. An accepted certificate produces precisely
the same stabilization report as the polynomial-time function. The proof
also checks that the polynomial certificate producer always suffices.
-/

namespace ChipFiring.Pile
open Machine OAI.ExactQuantumFactoring.BitStackProgram
variable (G : Pile)

def decodeVector (v : Tape) : G.Config := fun i => binaryValue (Wire.item v i.val)

def validated (b : Bool) (x : G.Config) : Tape :=
  if b then
    if G.verifyCounts x then
      encodeOutcome (G := G) (∑ i, x i)
        (fun i => G.initial i + G.arrivals x i - G.degree i * x i) x
    else []
  else if G.verifyInfinite x then [false] else []

def checkFor : Tape → Tape
  | [] => []
  | b :: v =>
    let x := G.decodeVector v
    if Wire.table (fun i => (x i).bits) = v then G.validated b x else []

def balancedBool : Bool := decide (∀ i, G.degree i = G.incoming i)

theorem bal_iff : G.balancedBool = true ↔ G.Balanced := by
  simp [balancedBool,Balanced]

def checkWords (w cert : Tape) : Tape :=
  let g := parse w
  if g.encode = w ∧ g.balancedBool = true then g.checkFor cert else []

@[simp] theorem decode_table (x : G.Config) :
    G.decodeVector (Wire.table fun i => (x i).bits) = x := by
  funext i
  simp [decodeVector,binaryValue_bits]

@[simp] theorem check_print (b : Bool) (x : G.Config) :
    G.checkFor (G.system.problem.print b x) = G.validated b x := by
  change G.checkFor (b :: Wire.table fun i => (x i).bits) = _
  simp only [checkFor,decode_table,↓reduceIte]

theorem check_valid (bal : G.Balanced) (b : Bool) (x : G.Config)
    (h : G.validated b x ≠ []) : G.validated b x = output G.encode := by
  classical
  unfold output
  rw [parse_encode,ite_eq_left (And.intro rfl bal)]
  cases b with
  | false =>
    have ok : G.verifyInfinite x = true := by
      by_contra no
      simp [validated,no] at h
    have bad := (G.verify_infinite bal).mp ⟨x,ok⟩
    have nh : ¬G.Halts := fun t => G.halts_iff_no_infinite.mp t bad
    simp [validated,ok,nh]
  | true =>
    have ok : G.verifyCounts x = true := by
      by_contra no
      simp [validated,no] at h
    obtain ⟨k,c,r,s⟩ := (G.verify_counts bal x).mp ok
    have yes : G.Halts := ⟨k,c,(G.counted_spec r).1,s⟩
    rw [ite_eq_left yes]
    simp only [validated,ok,↓reduceIte]
    rw [(G.counted_eq bal r s).1]
    rfl

/-- Soundness, including rejection of out-of-domain graph encodings. -/
theorem check_words_sound (w cert : Tape) (h : checkWords w cert ≠ []) :
    checkWords w cert = output w := by
  unfold checkWords at h ⊢
  dsimp only at h ⊢
  split
  · rename_i ok
    have e := (parse w).check_valid ((parse w).bal_iff.mp ok.2)
    rw [ok.1] at e
    rw [ite_eq_left ok] at h
    cases cert with
    | nil => simp [checkFor] at h
    | cons b v =>
      rw [checkFor]
      split
      · rename_i good
        apply e b _
        simp only [checkFor,good,↓reduceIte] at h
        exact h
      · rename_i bad
        simp only [checkFor,bad,↓reduceIte,ne_eq,not_true_eq_false] at h
  · rename_i bad
    simp only [bad,↓reduceIte,ne_eq,not_true_eq_false] at h

@[simp] theorem check_encoded (bal : G.Balanced) (v : Tape) :
    checkWords G.encode v = G.checkFor v := by
  simp [checkWords,G.bal_iff.mpr bal]

theorem generated_valid (bal : G.Balanced) :
    checkWords G.encode (certificate G.encode) ≠ [] := by
  rw [G.check_encoded bal]
  rcases G.certificates_correct bal with ⟨e,_,r,s⟩|⟨c,e,_,t,_⟩
  · have ok := (G.verify_counts bal _).mpr ⟨_,_,r,s⟩
    rw [e,G.check_print]
    simp [validated,ok,encodeOutcome]
  · have ok := (G.verify_bad c).mpr t
    rw [e,G.check_print false c]
    simp [validated,ok]

/-- Completeness on all words. Malformed graph encodings give empty output. -/
theorem check_generated (w : Tape) : checkWords w (certificate w) = output w := by
  by_cases ok : ∃ A : Pile, A.encode = w ∧ A.Balanced
  · obtain ⟨A,rfl,b⟩ := ok
    exact check_words_sound _ _ (A.generated_valid b)
  · rw [(rejects w).mpr ok]
    by_contra h
    exact h ((check_words_sound _ _ h).trans ((rejects w).mpr ok))

end ChipFiring.Pile

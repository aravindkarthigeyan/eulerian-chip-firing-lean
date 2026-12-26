import ChipFiring.Certifying
import ChipFiring.SignedReport
import ChipFiring.Stabilization

/-! # Polynomial-time witnesses on valid positive and negative inputs -/
namespace ChipFiring
open Machine OAI.Optimization.LinearProgramming.PriceGame

theorem potential_certificates_in_FP {Q : Tape → Problem} (p : Access id Q) :
    FP (fun v => (Q v).certificate) := fp (certificates p extremalSignRecovery)

theorem integer_potential_certificates_in_FP : FP System.output :=
  fp (System.outputP extremalSignRecovery)

theorem halting_certificates_in_FP : FP Pile.certificate :=
  fp (Pile.certificateP extremalSignRecovery)

theorem signed_stabilization_in_FP : FP Ledger.stabilize :=
  fp (signedFP extremalSignRecovery)

theorem dollar_game_in_FP : FP Ledger.dollar :=
  fp (dollarFP extremalSignRecovery)

end ChipFiring

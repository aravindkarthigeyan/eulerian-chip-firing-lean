import ChipFiring

/- Imported search theorem, instantiated by the machine results below. -/
#print axioms OAI.Optimization.LinearProgramming.PriceGame.extremalSignRecovery

-- ChipFiring.Halting
#print axioms ChipFiring.eulerian_halting_in_P
#print axioms ChipFiring.undirected_halting_in_P
#print axioms ChipFiring.eulerian_nontermination_in_P
#print axioms ChipFiring.explicit_machine

-- ChipFiring.Results
#print axioms ChipFiring.signed_eulerian_halting_in_P
#print axioms ChipFiring.signed_undirected_halting_in_P
#print axioms ChipFiring.dollar_game_in_P
#print axioms ChipFiring.eulerian_effectivity_in_P
#print axioms ChipFiring.integer_potentials_in_P
#print axioms ChipFiring.potential_machine

-- ChipFiring.Stabilization
#print axioms ChipFiring.stabilization_in_FP
#print axioms ChipFiring.explicit_stabilizer

-- ChipFiring.Constructive
#print axioms ChipFiring.potential_certificates_in_FP
#print axioms ChipFiring.integer_potential_certificates_in_FP
#print axioms ChipFiring.halting_certificates_in_FP
#print axioms ChipFiring.signed_stabilization_in_FP
#print axioms ChipFiring.dollar_game_in_FP

-- ChipFiring.Potential
#print axioms ChipFiring.Potential.checked_down
#print axioms ChipFiring.Potential.bump_total
#print axioms ChipFiring.Potential.last_certificate

-- ChipFiring.Dynamics
#print axioms ChipFiring.Pile.symmetric_balanced
#print axioms ChipFiring.Pile.account_iff
#print axioms ChipFiring.Pile.more
#print axioms ChipFiring.Pile.account_step
#print axioms ChipFiring.Pile.below
#print axioms ChipFiring.Pile.least_action
#print axioms ChipFiring.Pile.stops_bounded
#print axioms ChipFiring.Pile.halts_stops
#print axioms ChipFiring.Pile.endless_of_not
#print axioms ChipFiring.Pile.bounded_not_infinite
#print axioms ChipFiring.Pile.halts_iff_stops
#print axioms ChipFiring.Pile.halts_iff_bounded
#print axioms ChipFiring.Pile.halts_iff_no_infinite
#print axioms ChipFiring.Pile.unique

-- ChipFiring.Height
#print axioms ChipFiring.Row.down
#print axioms ChipFiring.Potential.Controlled.down
#print axioms ChipFiring.Row.slack
#print axioms ChipFiring.Potential.range_bound
#print axioms ChipFiring.Potential.bounded_iff

-- ChipFiring.Machine.Programs
#print axioms ChipFiring.Machine.Poly.self
#print axioms ChipFiring.Machine.Poly.const
#print axioms ChipFiring.Machine.Poly.congr
#print axioms ChipFiring.Machine.Poly.thenDo
#print axioms ChipFiring.Machine.Poly.comp
#print axioms ChipFiring.Machine.Poly.pair
#print axioms ChipFiring.Machine.Poly.fstP
#print axioms ChipFiring.Machine.Poly.sndP
#print axioms ChipFiring.Machine.Poly.reindex
#print axioms ChipFiring.Machine.Poly.encoded
#print axioms ChipFiring.Machine.Poly.of_encoded
#print axioms ChipFiring.Machine.Poly.pick
#print axioms ChipFiring.Machine.Poly.test
#print axioms ChipFiring.Machine.Poly.neg
#print axioms ChipFiring.Machine.Poly.and
#print axioms ChipFiring.Machine.Poly.or
#print axioms ChipFiring.Machine.Poly.prepend
#print axioms ChipFiring.Machine.Poly.cat
#print axioms ChipFiring.Machine.Poly.rev
#print axioms ChipFiring.Machine.Poly.len
#print axioms ChipFiring.Machine.Poly.bits
#print axioms ChipFiring.Machine.Poly.uadd
#print axioms ChipFiring.Machine.Poly.umul
#print axioms ChipFiring.Machine.Poly.usub
#print axioms ChipFiring.Machine.Poly.add
#print axioms ChipFiring.Machine.Poly.mul
#print axioms ChipFiring.Machine.Poly.sub
#print axioms ChipFiring.Machine.Poly.div
#print axioms ChipFiring.Machine.Poly.mod
#print axioms ChipFiring.Machine.Poly.le
#print axioms ChipFiring.Machine.Poly.lt
#print axioms ChipFiring.Machine.Poly.eq
#print axioms ChipFiring.Machine.num
#print axioms ChipFiring.Machine.tally
#print axioms ChipFiring.Machine.bit
#print axioms ChipFiring.Machine.literal

-- ChipFiring.Machine.Tables
#print axioms ChipFiring.Machine.Poly.table
#print axioms ChipFiring.Machine.Poly.finTable
#print axioms ChipFiring.Machine.Poly.flattenCode
#print axioms ChipFiring.Machine.Poly.flat
#print axioms ChipFiring.Machine.Poly.blocks
#print axioms ChipFiring.Machine.Poly.unlist

-- ChipFiring.Machine.Words
#print axioms ChipFiring.Machine.Poly.index
#print axioms ChipFiring.Machine.Poly.ones
#print axioms ChipFiring.Machine.Poly.asList
#print axioms ChipFiring.Machine.Poly.atBit
#print axioms ChipFiring.Machine.Poly.tabBits
#print axioms ChipFiring.Machine.Poly.sameWord

-- ChipFiring.Machine.Decisions
#print axioms ChipFiring.Machine.Decides.machine
#print axioms ChipFiring.Machine.Decides.reduce
#print axioms ChipFiring.Machine.Decides.ext
#print axioms ChipFiring.Machine.Decides.raw

-- ChipFiring.Machine.LongBits
#print axioms ChipFiring.Machine.digits_length
#print axioms ChipFiring.Machine.digits_succ
#print axioms ChipFiring.Machine.digits_value
#print axioms ChipFiring.Machine.value_bit
#print axioms ChipFiring.Machine.bits_access
#print axioms ChipFiring.Machine.double_iter
#print axioms ChipFiring.Machine.Poly.value
#print axioms ChipFiring.Machine.Poly.twoPow
#print axioms ChipFiring.Machine.Poly.digit
#print axioms ChipFiring.Machine.Poly.digitEq
#print axioms ChipFiring.Machine.Poly.writeDigits
#print axioms ChipFiring.Machine.Poly.drop

-- ChipFiring.Machine.Wire
#print axioms ChipFiring.Machine.Wire.read_tag
#print axioms ChipFiring.Machine.Wire.body_tag
#print axioms ChipFiring.Machine.Wire.fst_pack
#print axioms ChipFiring.Machine.Wire.snd_pack
#print axioms ChipFiring.Machine.Wire.snd_short
#print axioms ChipFiring.Machine.Wire.fields_cons
#print axioms ChipFiring.Machine.Wire.item_fields
#print axioms ChipFiring.Machine.Wire.item_table
#print axioms ChipFiring.Machine.count_initial
#print axioms ChipFiring.Machine.Poly.bounded
#print axioms ChipFiring.Machine.Poly.take
#print axioms ChipFiring.Machine.Poly.tag
#print axioms ChipFiring.Machine.Poly.pack
#print axioms ChipFiring.Machine.Poly.dump
#print axioms ChipFiring.Machine.Poly.readTag
#print axioms ChipFiring.Machine.Poly.tailTag
#print axioms ChipFiring.Machine.Poly.leftWord
#print axioms ChipFiring.Machine.Poly.rightWord
#print axioms ChipFiring.Machine.Poly.item

-- ChipFiring.Machine.Arithmetic
#print axioms ChipFiring.Machine.Decides.flag
#print axioms ChipFiring.Machine.Decides.of_flag
#print axioms ChipFiring.Machine.Decides.conj
#print axioms ChipFiring.Machine.Decides.disj
#print axioms ChipFiring.Machine.Decides.neg
#print axioms ChipFiring.Machine.Decides.comp
#print axioms ChipFiring.Machine.Poly.int
#print axioms ChipFiring.Machine.Poly.opp
#print axioms ChipFiring.Machine.Poly.plus
#print axioms ChipFiring.Machine.Poly.minus
#print axioms ChipFiring.Machine.Poly.times
#print axioms ChipFiring.Machine.Poly.abs
#print axioms ChipFiring.Machine.Poly.sign
#print axioms ChipFiring.Machine.Poly.nonnegPart
#print axioms ChipFiring.Machine.Poly.zlt
#print axioms ChipFiring.Machine.Poly.zle
#print axioms ChipFiring.Machine.Poly.zeq
#print axioms ChipFiring.Machine.Poly.fixed
#print axioms ChipFiring.Machine.Poly.someFin
#print axioms ChipFiring.Machine.Poly.allFin
#print axioms ChipFiring.Machine.Poly.sumFin
#print axioms ChipFiring.Machine.Poly.sumZ

-- ChipFiring.Machine.Recovery
#print axioms ChipFiring.Machine.Search.request_good
#print axioms ChipFiring.Machine.Search.finish
#print axioms ChipFiring.Machine.Service.comp
#print axioms ChipFiring.Machine.Service.driver
#print axioms ChipFiring.Machine.Service.reply
#print axioms ChipFiring.Machine.Service.clock
#print axioms ChipFiring.Machine.Service.solve

-- ChipFiring.Prices
#print axioms ChipFiring.Potential.scale_pos
#print axioms ChipFiring.Potential.radius_pos
#print axioms ChipFiring.Potential.positive
#print axioms ChipFiring.Potential.reverse_bound
#print axioms ChipFiring.Potential.at_negative
#print axioms ChipFiring.Potential.negative
#print axioms ChipFiring.Potential.explains

-- ChipFiring.Machine.Potentials
#print axioms ChipFiring.Machine.Problem.correct
#print axioms ChipFiring.Machine.VectorP.comp
#print axioms ChipFiring.Machine.Access.comp
#print axioms ChipFiring.Machine.Access.factor
#print axioms ChipFiring.Machine.Access.eval
#print axioms ChipFiring.Machine.Access.service
#print axioms ChipFiring.Machine.bounded_feasibility

-- ChipFiring.System
#print axioms ChipFiring.System.controls
#print axioms ChipFiring.System.feasible_nat
#print axioms ChipFiring.System.feasible_iff
#print axioms ChipFiring.System.plain_iff
#print axioms ChipFiring.Machine.RowP.comp
#print axioms ChipFiring.Machine.RowP.height
#print axioms ChipFiring.Machine.RowP.check
#print axioms ChipFiring.Machine.plainP
#print axioms ChipFiring.Machine.SystemP.comp
#print axioms ChipFiring.Machine.SystemP.height
#print axioms ChipFiring.Machine.SystemP.access

-- ChipFiring.Balance
#print axioms ChipFiring.Pile.laplacian
#print axioms ChipFiring.Pile.row_spec
#print axioms ChipFiring.Pile.reduction
#print axioms ChipFiring.Pile.run_bound

-- ChipFiring.Encoding
#print axioms ChipFiring.Pile.parse_encode
#print axioms ChipFiring.Pile.injective
#print axioms ChipFiring.Pile.directed_encode
#print axioms ChipFiring.Pile.undirected_encode
#print axioms ChipFiring.Machine.PileP.parsing
#print axioms ChipFiring.Machine.PileP.comp
#print axioms ChipFiring.Machine.PileP.writing
#print axioms ChipFiring.Machine.PileP.output
#print axioms ChipFiring.Machine.PileP.degree
#print axioms ChipFiring.Machine.PileP.incoming
#print axioms ChipFiring.Machine.PileP.balanced
#print axioms ChipFiring.Machine.PileP.symmetric
#print axioms ChipFiring.Machine.PileP.system
#print axioms ChipFiring.Machine.canonical
#print axioms ChipFiring.Machine.rawPile
#print axioms ChipFiring.Machine.directedP
#print axioms ChipFiring.Machine.undirectedP
#print axioms ChipFiring.Machine.infiniteP

-- ChipFiring.Ledger
#print axioms ChipFiring.Ledger.balanced
#print axioms ChipFiring.Ledger.degree_lift
#print axioms ChipFiring.Ledger.balance_lift
#print axioms ChipFiring.Ledger.initial
#print axioms ChipFiring.Ledger.active
#print axioms ChipFiring.Ledger.next
#print axioms ChipFiring.Ledger.forward
#print axioms ChipFiring.Ledger.backward
#print axioms ChipFiring.Ledger.halts_lift
#print axioms ChipFiring.Ledger.negated
#print axioms ChipFiring.Ledger.divisor_iff

-- ChipFiring.SignedCode
#print axioms ChipFiring.Machine.read_signed
#print axioms ChipFiring.Machine.Poly.writeZ
#print axioms ChipFiring.Machine.Poly.readZ
#print axioms ChipFiring.Ledger.parse_encode
#print axioms ChipFiring.Machine.LedgerP.raw
#print axioms ChipFiring.Machine.LedgerP.writing
#print axioms ChipFiring.Machine.LedgerP.lifted
#print axioms ChipFiring.Machine.LedgerP.balanced
#print axioms ChipFiring.Machine.LedgerP.symmetric
#print axioms ChipFiring.Machine.LedgerP.divisor
#print axioms ChipFiring.Machine.signedP
#print axioms ChipFiring.Machine.dollarP

-- ChipFiring.SystemCode
#print axioms ChipFiring.Row.parse_encode
#print axioms ChipFiring.System.parse_encode
#print axioms ChipFiring.Machine.RowP.writing
#print axioms ChipFiring.Machine.RowP.reading
#print axioms ChipFiring.Machine.SystemP.writing
#print axioms ChipFiring.Machine.SystemP.raw
#print axioms ChipFiring.Machine.systemP
#print axioms ChipFiring.Machine.SystemP.decide

-- ChipFiring.Least
#print axioms ChipFiring.Potential.min_fits
#print axioms ChipFiring.Potential.least
#print axioms ChipFiring.Machine.Problem.least_exists
#print axioms ChipFiring.Machine.Problem.solution_ok
#print axioms ChipFiring.Machine.Problem.solution_le
#print axioms ChipFiring.Machine.Problem.solution_test

-- ChipFiring.Machine.BinarySearch
#print axioms ChipFiring.Machine.BinarySearch.step_length
#print axioms ChipFiring.Machine.BinarySearch.correct
#print axioms ChipFiring.Machine.BinarySearch.compute

-- ChipFiring.Machine.Coordinates
#print axioms ChipFiring.Machine.Access.probe
#print axioms ChipFiring.Machine.SystemP.probe_access
#print axioms ChipFiring.Machine.SystemP.compare
#print axioms ChipFiring.Machine.SystemP.solveAt
#print axioms ChipFiring.Machine.SystemP.vector

-- ChipFiring.Odometer
#print axioms ChipFiring.Pile.count_run
#print axioms ChipFiring.Pile.counted_spec
#print axioms ChipFiring.Pile.counted_eq
#print axioms ChipFiring.Pile.exact_stabilization
#print axioms ChipFiring.Pile.output_spec
#print axioms ChipFiring.Pile.rejects

-- ChipFiring.Output
#print axioms ChipFiring.Machine.PileP.count
#print axioms ChipFiring.Machine.PileP.duration
#print axioms ChipFiring.Machine.PileP.finalAt
#print axioms ChipFiring.Machine.PileP.summary
#print axioms ChipFiring.Machine.outputP
#print axioms ChipFiring.Machine.fp

-- ChipFiring.Sandpile.Ground
#print axioms ChipFiring.Ledger.delta_eq
#print axioms ChipFiring.Ledger.delta_add
#print axioms ChipFiring.Ledger.delta_sub
#print axioms ChipFiring.Ledger.delta_shift
#print axioms ChipFiring.Ledger.transfer_eq
#print axioms ChipFiring.Ledger.rooted_path
#print axioms ChipFiring.Ledger.grounded_iff
#print axioms ChipFiring.Ledger.solvable
#print axioms ChipFiring.Ledger.least_ok
#print axioms ChipFiring.Ledger.at_root

-- ChipFiring.Sandpile.Barrier
#print axioms ChipFiring.Ledger.mass_bound
#print axioms ChipFiring.Ledger.mass_pos
#print axioms ChipFiring.Ledger.barrier
#print axioms ChipFiring.Ledger.root_iff
#print axioms ChipFiring.Ledger.rooted_iff

-- ChipFiring.Machine.Power
#print axioms ChipFiring.Machine.Poly.product_bound
#print axioms ChipFiring.Machine.Poly.power
#print axioms ChipFiring.Machine.Decides.someBool
#print axioms ChipFiring.Machine.Decides.allBool
#print axioms ChipFiring.Machine.Decides.imp
#print axioms ChipFiring.Machine.Decides.isTrue
#print axioms ChipFiring.Machine.Decides.isFalse

-- ChipFiring.Sandpile.Offset
#print axioms ChipFiring.Ledger.change_root
#print axioms ChipFiring.Ledger.adjacent_bound
#print axioms ChipFiring.Ledger.strict_nonsink

-- ChipFiring.Sandpile.Parking
#print axioms ChipFiring.Ledger.delta_indicator
#print axioms ChipFiring.Ledger.delta_nonpos
#print axioms ChipFiring.Ledger.can_fire
#print axioms ChipFiring.Ledger.maximum_principle
#print axioms ChipFiring.Ledger.unique_reduced
#print axioms ChipFiring.Ledger.equivalent_reduce
#print axioms ChipFiring.Ledger.reduced
#print axioms ChipFiring.Ledger.reduced_iff

-- ChipFiring.Sandpile.Topple
#print axioms ChipFiring.Ledger.dual_dual
#print axioms ChipFiring.Ledger.Topple.root
#print axioms ChipFiring.Ledger.Topple.positive
#print axioms ChipFiring.Ledger.Topple.account
#print axioms ChipFiring.Ledger.Topple.limited
#print axioms ChipFiring.Ledger.Topple.stable_iff
#print axioms ChipFiring.Ledger.Topple.exact
#print axioms ChipFiring.Ledger.bounded
#print axioms ChipFiring.Ledger.stabilization

-- ChipFiring.Sandpile.Recurrence
#print axioms ChipFiring.Ledger.stable_dual
#print axioms ChipFiring.Ledger.nonnegative_of_reduced
#print axioms ChipFiring.Ledger.recurrent_of_reduced
#print axioms ChipFiring.Ledger.reduced_of_recurrent
#print axioms ChipFiring.Ledger.recurrent_iff

-- ChipFiring.Sandpile.Critical
#print axioms ChipFiring.Ledger.delta_neg
#print axioms ChipFiring.Ledger.root_maximum
#print axioms ChipFiring.Ledger.effective_at_root
#print axioms ChipFiring.Ledger.represent_eq
#print axioms ChipFiring.Ledger.recurrent_rep
#print axioms ChipFiring.Ledger.rep_iff
#print axioms ChipFiring.Ledger.settle_rep
#print axioms ChipFiring.Ledger.identity_spec

-- ChipFiring.Sandpile.Procedures
#print axioms ChipFiring.Machine.LedgerP.comp
#print axioms ChipFiring.Machine.SinkP.comp
#print axioms ChipFiring.Machine.SinkP.degree
#print axioms ChipFiring.Machine.SinkP.incoming
#print axioms ChipFiring.Machine.SinkP.field
#print axioms ChipFiring.Machine.SinkP.dual
#print axioms ChipFiring.Machine.SinkP.delta
#print axioms ChipFiring.Machine.SinkP.grounded
#print axioms ChipFiring.Machine.SinkP.rooted
#print axioms ChipFiring.Machine.SinkP.mass
#print axioms ChipFiring.Machine.SinkP.liftSize
#print axioms ChipFiring.Machine.SinkP.shifted
#print axioms ChipFiring.Machine.SinkP.script
#print axioms ChipFiring.Machine.SinkP.reduce
#print axioms ChipFiring.Machine.SinkP.represent
#print axioms ChipFiring.Machine.SinkP.identity
#print axioms ChipFiring.Machine.SinkP.settled

-- ChipFiring.Machine.Solution
#print axioms ChipFiring.Machine.Access.probeAny
#print axioms ChipFiring.Machine.Access.compare
#print axioms ChipFiring.Machine.Access.solveAt

-- ChipFiring.Certificates
#print axioms ChipFiring.Machine.Problem.at_cost
#print axioms ChipFiring.Machine.Problem.refutes
#print axioms ChipFiring.Machine.Problem.alternative
#print axioms ChipFiring.Machine.Problem.certificate_spec
#print axioms ChipFiring.Machine.Access.refutation
#print axioms ChipFiring.Machine.certificates

-- ChipFiring.Certifying
#print axioms ChipFiring.System.certificate_result
#print axioms ChipFiring.System.outputP
#print axioms ChipFiring.Pile.negative_verifier
#print axioms ChipFiring.Pile.positive_verifier
#print axioms ChipFiring.Pile.certificates_correct
#print axioms ChipFiring.Pile.certificateP

-- ChipFiring.Sandpile.Code
#print axioms ChipFiring.Sandpile.parse_encode
#print axioms ChipFiring.Sandpile.read_vector
#print axioms ChipFiring.Sandpile.rejects
#print axioms ChipFiring.Sandpile.specification
#print axioms ChipFiring.Ledger.self_equiv
#print axioms ChipFiring.Ledger.fixed_reduction
#print axioms ChipFiring.Ledger.fixed_recurrence

-- ChipFiring.Borrowing
#print axioms ChipFiring.Ledger.loan_equation
#print axioms ChipFiring.Ledger.clears_iff
#print axioms ChipFiring.Ledger.least_loans
#print axioms ChipFiring.Ledger.Borrow.account
#print axioms ChipFiring.Ledger.Borrow.limited
#print axioms ChipFiring.Ledger.Borrow.wins
#print axioms ChipFiring.Ledger.Borrow.exact
#print axioms ChipFiring.Ledger.legal_loans

-- ChipFiring.SignedPlay
#print axioms ChipFiring.Ledger.dual_fire
#print axioms ChipFiring.Ledger.dual_ready
#print axioms ChipFiring.Ledger.dual_quiet
#print axioms ChipFiring.Ledger.dual_loans
#print axioms ChipFiring.Ledger.dual_run
#print axioms ChipFiring.Ledger.fire_reach
#print axioms ChipFiring.Ledger.opposite_win
#print axioms ChipFiring.Ledger.fired_exact
#print axioms ChipFiring.Ledger.signed_stabilization
#print axioms ChipFiring.Ledger.forever
#print axioms ChipFiring.Ledger.halts_excludes_forever

-- ChipFiring.SignedReport
#print axioms ChipFiring.Ledger.dollar_result
#print axioms ChipFiring.Ledger.signed_result
#print axioms ChipFiring.Ledger.rejects
#print axioms ChipFiring.Machine.LedgerP.pointed
#print axioms ChipFiring.Machine.LedgerP.opposite
#print axioms ChipFiring.Machine.LedgerP.after
#print axioms ChipFiring.Machine.LedgerP.summary
#print axioms ChipFiring.Machine.LedgerP.fireReport
#print axioms ChipFiring.Machine.dollarFP
#print axioms ChipFiring.Machine.signedFP

-- ChipFiring.Peeling
#print axioms ChipFiring.Potential.mem_peel
#print axioms ChipFiring.Potential.peel_sub
#print axioms ChipFiring.Potential.peel_mono
#print axioms ChipFiring.Potential.peel_fixed
#print axioms ChipFiring.Potential.peel_below
#print axioms ChipFiring.Potential.core_empty
#print axioms ChipFiring.Potential.core_least
#print axioms ChipFiring.Pile.check_odometer

-- ChipFiring.Check
#print axioms ChipFiring.Pile.row_bool
#print axioms ChipFiring.Pile.trim_eq
#print axioms ChipFiring.Pile.verify_counts
#print axioms ChipFiring.Pile.verify_bad
#print axioms ChipFiring.Pile.verify_infinite

-- ChipFiring.VerifyWords
#print axioms ChipFiring.Pile.bal_iff
#print axioms ChipFiring.Pile.decode_table
#print axioms ChipFiring.Pile.check_print
#print axioms ChipFiring.Pile.check_valid
#print axioms ChipFiring.Pile.check_words_sound
#print axioms ChipFiring.Pile.check_encoded
#print axioms ChipFiring.Pile.generated_valid
#print axioms ChipFiring.Pile.check_generated

-- ChipFiring.Examples.Bottleneck
#print axioms ChipFiring.Examples.path_symmetric
#print axioms ChipFiring.Examples.path_stable
#print axioms ChipFiring.Examples.path_output
#print axioms ChipFiring.Examples.path_diverges
#print axioms ChipFiring.Examples.path_infinite_output

/- Look through the serialized local declarations as well, including
generated definitions and private helpers in the imported modules. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut mods : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`ChipFiring).isPrefixOf modName then
      mods := mods + 1
      for c in data.constants do
        total := total + 1
        if c.isTheorem then thms := thms + 1
        let axs ← collectAxioms c.name
        for a in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "unexpected assumption {a} in {c.name}"
  logInfo m!"Checked {total} local declarations including {thms} theorems in {mods} modules."

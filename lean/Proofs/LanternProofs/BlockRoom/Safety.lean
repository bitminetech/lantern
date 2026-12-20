import LanternProofs.BlockRoom.Run

namespace Lantern.Reference.BlockRoom
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

variable {isa : Isa}

def Bounded (a : Args) (xs : List Tick) (n : Nat) := Safe a xs ∧ xs.length ≤ n

theorem Bounded.join {xs ys : List Tick} (x : Bounded a xs i) (y : Bounded a ys j)
    (h : i+j ≤ n) : Bounded a (xs++ys) n :=
  ⟨safeAppend x.1 y.1, by rw [List.length_append];have := x.2;have := y.2;omega⟩

theorem scanOldSafe (he : Entry m a) (w : Walk m a p ns) :
    Bounded a (scanOld isa p ns) (2+7*ns.length) := by
  induction ns generalizing p with
  | nil => cases isa <;> simp [scanOld,Bounded,Safe,ticksOldTest]
  | cons n ns ih =>
    have pre : Bounded a (ticksOldTest isa) 2 := by
      cases isa <;> simp [Bounded,Safe,ticksOldTest]
    have curr : Bounded a (ticksOldItem p isa) 5 := by
      cases isa <;> simp [Bounded,Safe,ticksOldItem,w.word he]
    rw [scanOld,List.length_cons]
    exact pre.join (curr.join (ih w.next) (Nat.le_refl _)) (by omega)

theorem scanNewSafe (he : Entry m a) (w : Walk m a p ns) :
    Bounded a (scanNew isa p ns) (2+7*ns.length) := by
  induction ns generalizing p with
  | nil => cases isa <;> simp [scanNew,Bounded,Safe,ticksNewTest]
  | cons n ns ih =>
    have pre : Bounded a (ticksNewTest isa) 2 := by
      cases isa <;> simp [Bounded,Safe,ticksNewTest]
    have curr : Bounded a (ticksNewItem p isa) 5 := by
      cases isa <;> simp [Bounded,Safe,ticksNewItem,w.word he]
    rw [scanNew,List.length_cons]
    exact pre.join (curr.join (ih w.next) (Nat.le_refl _)) (by omega)

theorem safeSucceed (_he : Entry m a) :
    Bounded a (routeSucceed a isa) (1) := by
  have pre : Bounded a (ticksSucceed isa) 1 := by
    cases isa <;> simp [Bounded,Safe,ticksSucceed]
  exact pre

theorem safeFailed (_he : Entry m a) :
    Bounded a (routeFailed a isa) (1) := by
  have pre : Bounded a (ticksFailed isa) 1 := by
    cases isa <;> simp [Bounded,Safe,ticksFailed]
  exact pre

theorem safeFinish (he : Entry m a) :
    Bounded a (routeFinish a isa) (2) := by
  have pre : Bounded a (ticksFinish isa) 1 := by
    cases isa <;> simp [Bounded,Safe,ticksFinish]
  unfold routeFinish
  exact pre.join (safeSucceed he) (by omega)

theorem safePayload (he : Entry m a) (hb : a.fork = .gloas) :
    Bounded a (routePayload a isa) (10) := by
  have vb := he.parent hb
  have vq := he.execution (parentExecution a hb)
  have g0 : Grant a false (a.table+128) := he.tableWord 128 (by decide) (by decide)
  have g1 : Grant a false (a.table+112) := he.tableWord 112 (by decide) (by decide)
  have g2 : Grant a false (a.state) := he.sizeWord
  have g3 : Grant a false (a.slot 112) := vb.last.word he
  have pre : Bounded a (ticksPayload a isa) 8 := by
    cases isa <;> simp [Bounded,Safe,ticksPayload,g0,g1,g2,g3]
  unfold routePayload
  by_cases ok : a.withdrawBytes ≤ a.extent-a.first 112
  · rw [ite_eq_left ok]
    exact pre.join (safeFinish he) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safeBid (he : Entry m a) (hb : a.fork = .gloas) :
    Bounded a (routeBid a isa) (26) := by
  have vb := he.parent hb
  have vq := he.execution (parentExecution a hb)
  have g0 : Grant a false (a.table+120) := he.tableWord 120 (by decide) (by decide)
  have g1 : Grant a false (a.body+a.field 120) := by
    have := he.bodyAligned
    have := vb.field
    have := vb.aligned
    apply he.bodyWord <;> omega
  have g2 : Grant a false (a.signed+8) := by
    have := he.bodyAligned
    have := vb.signedFit
    have := vb.signedAligned
    apply he.bodyWord <;> unfold Args.signed <;> omega
  have g3 : Grant a false (a.message) := by
    have := he.bodyAligned
    have := vb.messageFit
    have := vb.signedAligned
    have := vb.messageAligned
    apply he.bodyWord <;> unfold Args.message Args.signed <;> omega
  have g4 : Grant a false (a.table+104) := he.tableWord 104 (by decide) (by decide)
  have g5 : Grant a false (a.table+112) := he.tableWord 112 (by decide) (by decide)
  have g6 : Grant a false (a.slot 112) := vb.last.word he
  have g7 : Grant a false (a.slot 104) := vb.payments.stop.word he
  have pre : Bounded a (ticksBid a isa) 16 := by
    cases isa <;> simp [Bounded,Safe,ticksBid,g0,g1,g2,g3,g4,g5,g6,g7]
  unfold routeBid
  by_cases ok : a.bidSize ≤ a.space 104
  · rw [ite_eq_left ok]
    exact pre.join (safePayload he hb) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safePayments (he : Entry m a) (hb : a.fork = .gloas) :
    Bounded a (routePayments a isa) (41) := by
  have vb := he.parent hb
  have vq := he.execution (parentExecution a hb)
  have vp := vb.payments
  have g0 : Grant a false (a.table+96) := he.tableWord 96 (by decide) (by decide)
  have g1 : Grant a false (a.table+104) := he.tableWord 104 (by decide) (by decide)
  have g2 : Grant a false (a.slot 104) := vp.stop.word he
  have g3 : Grant a false (a.slot 96) := vp.start.word he
  have g4 : Grant a false (a.slot 96+8) := vp.word he
  have pre : Bounded a (ticksPayments a isa) 15 := by
    cases isa <;> simp [Bounded,Safe,ticksPayments,g0,g1,g2,g3,g4]
  unfold routePayments
  by_cases ok : a.room 96 40 1
  · rw [ite_eq_left ok]
    exact pre.join (safeBid he hb) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safeBuilderRows (he : Entry m a) (hb : a.fork = .gloas) :
    Bounded a (routeBuilderRows a isa) (56) := by
  have vb := he.parent hb
  have vq := he.execution (parentExecution a hb)
  have vp := vb.builders
  have g0 : Grant a false (a.query+64) := by
    have := he.bodyAligned
    have := vb.fit
    have := vq.alignment
    apply he.bodyWord <;> unfold Args.query <;> omega
  have g1 : Grant a false (a.table+88) := he.tableWord 88 (by decide) (by decide)
  have g2 : Grant a false (a.table+96) := he.tableWord 96 (by decide) (by decide)
  have g3 : Grant a false (a.slot 96) := vp.stop.word he
  have g4 : Grant a false (a.slot 88) := vp.start.word he
  have g5 : Grant a false (a.slot 88+8) := vp.word he
  have pre : Bounded a (ticksBuilderRows a isa) 15 := by
    cases isa <;> simp [Bounded,Safe,ticksBuilderRows,g0,g1,g2,g3,g4,g5]
  unfold routeBuilderRows
  by_cases ok : a.room 88 96 a.growth.builders
  · rw [ite_eq_left ok]
    exact pre.join (safePayments he hb) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safeBuilders (he : Entry m a) :
    Bounded a (routeBuilders a isa) (59) := by
  have g0 : Grant a false (a.table+88) := he.tableWord 88 (by decide) (by decide)
  have pre : Bounded a (ticksBuilders a isa) 3 := by
    cases isa <;> simp [Bounded,Safe,ticksBuilders,g0]
  unfold routeBuilders
  by_cases ok : a.fork = .gloas
  · rw [ite_eq_left ok]
    exact pre.join (safeBuilderRows he ok) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeSucceed he) (by omega)

theorem safeConsolidations (he : Entry m a) (hq : a.execution) :
    Bounded a (routeConsolidations a isa) (74) := by
  have vq := he.execution hq
  have vp := vq.consolidations
  have g0 : Grant a false (a.query+48) := by
    have := he.bodyAligned
    have := vq.fit
    have := vq.alignment
    apply he.bodyWord <;> unfold Args.query <;> omega
  have g1 : Grant a false (a.table+80) := he.tableWord 80 (by decide) (by decide)
  have g2 : Grant a false (a.table+88) := he.tableWord 88 (by decide) (by decide)
  have g3 : Grant a false (a.slot 88) := vp.stop.word he
  have g4 : Grant a false (a.slot 80) := vp.start.word he
  have g5 : Grant a false (a.slot 80+8) := vp.word he
  have pre : Bounded a (ticksConsolidations a isa) 15 := by
    cases isa <;> simp [Bounded,Safe,ticksConsolidations,g0,g1,g2,g3,g4,g5]
  unfold routeConsolidations
  by_cases ok : a.room 80 16 a.growth.consolidations
  · rw [ite_eq_left ok]
    exact pre.join (safeBuilders he) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safeWithdrawals (he : Entry m a) (hq : a.execution) :
    Bounded a (routeWithdrawals a isa) (89) := by
  have vq := he.execution hq
  have vp := vq.withdrawals
  have g0 : Grant a false (a.query+32) := by
    have := he.bodyAligned
    have := vq.fit
    have := vq.alignment
    apply he.bodyWord <;> unfold Args.query <;> omega
  have g1 : Grant a false (a.table+72) := he.tableWord 72 (by decide) (by decide)
  have g2 : Grant a false (a.table+80) := he.tableWord 80 (by decide) (by decide)
  have g3 : Grant a false (a.slot 80) := vp.stop.word he
  have g4 : Grant a false (a.slot 72) := vp.start.word he
  have g5 : Grant a false (a.slot 72+8) := vp.word he
  have pre : Bounded a (ticksWithdrawals a isa) 15 := by
    cases isa <;> simp [Bounded,Safe,ticksWithdrawals,g0,g1,g2,g3,g4,g5]
  unfold routeWithdrawals
  by_cases ok : a.room 72 24 a.growth.withdrawals
  · rw [ite_eq_left ok]
    exact pre.join (safeConsolidations he hq) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safeDeposits (he : Entry m a) (hq : a.execution) :
    Bounded a (routeDeposits a isa) (110) := by
  have vq := he.execution hq
  have vp := vq.deposits
  have g0 : Grant a false (a.body+a.field 56) := by
    have := he.bodyAligned
    have := vq.field
    have := vq.aligned
    apply he.bodyWord <;> omega
  have g1 : Grant a false (a.query+16) := by
    have := he.bodyAligned
    have := vq.fit
    have := vq.alignment
    apply he.bodyWord <;> unfold Args.query <;> omega
  have g2 : Grant a false (a.query+48) := by
    have := he.bodyAligned
    have := vq.fit
    have := vq.alignment
    apply he.bodyWord <;> unfold Args.query <;> omega
  have g3 : Grant a false (a.table+64) := he.tableWord 64 (by decide) (by decide)
  have g4 : Grant a false (a.table+72) := he.tableWord 72 (by decide) (by decide)
  have g5 : Grant a false (a.slot 72) := vp.stop.word he
  have g6 : Grant a false (a.slot 64) := vp.start.word he
  have g7 : Grant a false (a.slot 64+8) := vp.word he
  have pre : Bounded a (ticksDeposits a isa) 21 := by
    cases isa <;> simp [Bounded,Safe,ticksDeposits,g0,g1,g2,g3,g4,g5,g6,g7]
  unfold routeDeposits
  by_cases ok : a.room 64 192 a.pending
  · rw [ite_eq_left ok]
    exact pre.join (safeWithdrawals he hq) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safeExecution (he : Entry m a) :
    Bounded a (routeExecution a isa) (113) := by
  have g0 : Grant a false (a.table+56) := he.tableWord 56 (by decide) (by decide)
  have pre : Bounded a (ticksExecution a isa) 3 := by
    cases isa <;> simp [Bounded,Safe,ticksExecution,g0]
  unfold routeExecution
  by_cases ok : a.execution
  · rw [ite_eq_left ok]
    exact pre.join (safeDeposits he ok) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeSucceed he) (by omega)

theorem safeInactivity (he : Entry m a) (hl : a.legacy) (hn : a.fork ≠ .phase0) :
    Bounded a (routeInactivity a isa) (126) := by
  have vr := he.registry hl
  have vp := (vr.inactivity hn)
  have g0 : Grant a false (a.table+40) := he.tableWord 40 (by decide) (by decide)
  have g1 : Grant a false (a.table+48) := he.tableWord 48 (by decide) (by decide)
  have g2 : Grant a false (a.slot 48) := vp.stop.word he
  have g3 : Grant a false (a.slot 40) := vp.start.word he
  have g4 : Grant a false (a.slot 40+8) := vp.word he
  have pre : Bounded a (ticksInactivity a isa) 13 := by
    cases isa <;> simp [Bounded,Safe,ticksInactivity,g0,g1,g2,g3,g4]
  unfold routeInactivity
  by_cases ok : a.room 40 8 a.extra
  · rw [ite_eq_left ok]
    exact pre.join (safeExecution he) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safeCurrentFlags (he : Entry m a) (hl : a.legacy) (hn : a.fork ≠ .phase0) :
    Bounded a (routeCurrentFlags a isa) (137) := by
  have vr := he.registry hl
  have vp := (vr.currentFlags hn)
  have g0 : Grant a false (a.table+32) := he.tableWord 32 (by decide) (by decide)
  have g1 : Grant a false (a.table+40) := he.tableWord 40 (by decide) (by decide)
  have g2 : Grant a false (a.slot 40) := vp.stop.word he
  have g3 : Grant a false (a.slot 32) := vp.start.word he
  have g4 : Grant a false (a.slot 32+8) := vp.word he
  have pre : Bounded a (ticksCurrentFlags a isa) 11 := by
    cases isa <;> simp [Bounded,Safe,ticksCurrentFlags,g0,g1,g2,g3,g4]
  unfold routeCurrentFlags
  by_cases ok : a.room 32 1 a.extra
  · rw [ite_eq_left ok]
    exact pre.join (safeInactivity he hl hn) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safePreviousFlags (he : Entry m a) (hl : a.legacy) (hn : a.fork ≠ .phase0) :
    Bounded a (routePreviousFlags a isa) (148) := by
  have vr := he.registry hl
  have vp := (vr.previousFlags hn)
  have g0 : Grant a false (a.table+24) := he.tableWord 24 (by decide) (by decide)
  have g1 : Grant a false (a.table+32) := he.tableWord 32 (by decide) (by decide)
  have g2 : Grant a false (a.slot 32) := vp.stop.word he
  have g3 : Grant a false (a.slot 24) := vp.start.word he
  have g4 : Grant a false (a.slot 24+8) := vp.word he
  have pre : Bounded a (ticksPreviousFlags a isa) 11 := by
    cases isa <;> simp [Bounded,Safe,ticksPreviousFlags,g0,g1,g2,g3,g4]
  unfold routePreviousFlags
  by_cases ok : a.room 24 1 a.extra
  · rw [ite_eq_left ok]
    exact pre.join (safeCurrentFlags he hl hn) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safeCurStart (he : Entry m a) (hp : a.fork = .phase0) :
    Bounded a (routeCurStart a isa) (12+7*a.current.length) := by
  have vr := he.registry (phaseLegacy a hp)
  have vn := vr.current hp
  have g0 : Grant a false (a.table+32) := he.tableWord 32 (by decide) (by decide)
  have g1 : Grant a false (a.state) := he.sizeWord
  have g2 : Grant a false (a.slot 32) := vn.start.word he
  have g3 : Grant a false (a.slot 32+8) := vn.word he
  have pre : Bounded a (ticksCurStart a isa) 7 := by
    cases isa <;> simp [Bounded,Safe,ticksCurStart,g0,g1,g2,g3]
  unfold routeCurStart
  have tail : Bounded a (ticksNewEnough isa) 2 := by
    cases isa <;> simp [Bounded,Safe,ticksNewEnough]
  have w := scanNewSafe (isa:=isa) he (vn.walk he)
  split
  · exact pre.join (w.join (tail.join (safeSucceed he) (Nat.le_refl _)) (Nat.le_refl _)) (by omega)
  · exact pre.join (w.join (tail.join (safeFailed he) (Nat.le_refl _)) (Nat.le_refl _)) (by omega)

theorem safeAttStart (he : Entry m a) (hp : a.fork = .phase0) :
    Bounded a (routeAttStart a isa) (28+7*a.prior.length+7*a.current.length) := by
  have vr := he.registry (phaseLegacy a hp)
  have vn := vr.prior hp
  have g0 : Grant a false (a.body+248) := by
    have := he.bodyAligned
    have := he.bodyHeader
    apply he.bodyWord <;> omega
  have g1 : Grant a false (a.table+24) := he.tableWord 24 (by decide) (by decide)
  have g2 : Grant a false (a.table+32) := he.tableWord 32 (by decide) (by decide)
  have g3 : Grant a false (a.slot 32) := (vr.current hp).start.word he
  have g4 : Grant a false (a.slot 24) := vn.start.word he
  have g5 : Grant a false (a.slot 24+8) := vn.word he
  have pre : Bounded a (ticksAttStart a isa) 12 := by
    cases isa <;> simp [Bounded,Safe,ticksAttStart,g0,g1,g2,g3,g4,g5]
  unfold routeAttStart
  have tail : Bounded a (ticksOldEnough isa) 2 := by
    cases isa <;> simp [Bounded,Safe,ticksOldEnough]
  have w := scanOldSafe (isa:=isa) he (vn.walk he)
  split
  · exact pre.join (w.join (tail.join (safeCurStart he hp) (Nat.le_refl _)) (Nat.le_refl _)) (by omega)
  · exact pre.join (w.join (tail.join (safeFailed he) (Nat.le_refl _)) (Nat.le_refl _)) (by omega)

theorem safePhase (he : Entry m a) (hl : a.legacy) :
    Bounded a (routePhase a isa) (151+7*a.prior.length+7*a.current.length) := by
  have vr := he.registry hl
  have g0 : Grant a false (a.table+40) := he.tableWord 40 (by decide) (by decide)
  have pre : Bounded a (ticksPhase a isa) 3 := by
    cases isa <;> simp [Bounded,Safe,ticksPhase,g0]
  unfold routePhase
  by_cases ok : a.fork = .phase0
  · rw [ite_eq_left ok]
    exact pre.join (safeAttStart he ok) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safePreviousFlags he hl ok) (by omega)

theorem safeBalances (he : Entry m a) (hl : a.legacy) :
    Bounded a (routeBalances a isa) (164+7*a.prior.length+7*a.current.length) := by
  have vr := he.registry hl
  have vp := vr.balances
  have g0 : Grant a false (a.table+16) := he.tableWord 16 (by decide) (by decide)
  have g1 : Grant a false (a.table+24) := he.tableWord 24 (by decide) (by decide)
  have g2 : Grant a false (a.slot 24) := vp.stop.word he
  have g3 : Grant a false (a.slot 16) := vp.start.word he
  have g4 : Grant a false (a.slot 16+8) := vp.word he
  have pre : Bounded a (ticksBalances a isa) 13 := by
    cases isa <;> simp [Bounded,Safe,ticksBalances,g0,g1,g2,g3,g4]
  unfold routeBalances
  by_cases ok : a.room 16 8 a.extra
  · rw [ite_eq_left ok]
    exact pre.join (safePhase he hl) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safeRegistry (he : Entry m a) (hl : a.legacy) :
    Bounded a (routeRegistry a isa) (178+7*a.prior.length+7*a.current.length) := by
  have vr := he.registry hl
  have vp := vr.validators
  have g0 : Grant a false (a.body+264) := by
    have := he.bodyAligned
    have := he.bodyHeader
    apply he.bodyWord <;> omega
  have g1 : Grant a false (a.table+8) := he.tableWord 8 (by decide) (by decide)
  have g2 : Grant a false (a.table+16) := he.tableWord 16 (by decide) (by decide)
  have g3 : Grant a false (a.slot 16) := vp.stop.word he
  have g4 : Grant a false (a.slot 8) := vp.start.word he
  have g5 : Grant a false (a.slot 8+8) := vp.word he
  have pre : Bounded a (ticksRegistry a isa) 14 := by
    cases isa <;> simp [Bounded,Safe,ticksRegistry,g0,g1,g2,g3,g4,g5]
  unfold routeRegistry
  by_cases ok : a.room 8 128 a.extra
  · rw [ite_eq_left ok]
    exact pre.join (safeBalances he hl) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safeLegacy (he : Entry m a) :
    Bounded a (routeLegacy a isa) (182+7*a.prior.length+7*a.current.length) := by
  have g0 : Grant a false (a.table+16) := he.tableWord 16 (by decide) (by decide)
  have pre : Bounded a (ticksLegacy a isa) 4 := by
    cases isa <;> simp [Bounded,Safe,ticksLegacy,g0]
  unfold routeLegacy
  by_cases ok : a.legacy
  · rw [ite_eq_left ok]
    exact pre.join (safeRegistry he ok) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeExecution he) (by omega)

theorem safeVote (he : Entry m a) :
    Bounded a (routeVote a isa) (197+7*a.prior.length+7*a.current.length) := by
  have vp := he.vote
  have g0 : Grant a false (a.table) := he.tableWord 0 (by decide) (by decide)
  have g1 : Grant a false (a.table+8) := he.tableWord 8 (by decide) (by decide)
  have g2 : Grant a false (a.slot 8) := vp.stop.word he
  have g3 : Grant a false (a.slot 0) := vp.start.word he
  have g4 : Grant a false (a.slot 0+8) := vp.word he
  have pre : Bounded a (ticksVote a isa) 15 := by
    cases isa <;> simp [Bounded,Safe,ticksVote,g0,g1,g2,g3,g4]
  unfold routeVote
  by_cases ok : a.room 0 72 1
  · rw [ite_eq_left ok]
    exact pre.join (safeLegacy he) (by omega)
  · rw [ite_eq_right ok]
    exact pre.join (safeFailed he) (by omega)

theorem safeStart (he : Entry m a) :
    Bounded a (routeStart a isa) (199+7*a.prior.length+7*a.current.length) := by
  have pre : Bounded a (ticksStart isa) 2 := by
    cases isa <;> simp [Bounded,Safe,ticksStart]
  unfold routeStart
  exact pre.join (safeVote he) (by omega)

theorem pathSafe (isa : Isa) (he : Entry m a) :
    Safe a (path a isa) ∧ (path a isa).length + 1 ≤ budget a := by
  have b := safeStart (isa:=isa) he
  exact ⟨b.1,by have := b.2;unfold path budget;omega⟩

end Lantern.Reference.BlockRoom

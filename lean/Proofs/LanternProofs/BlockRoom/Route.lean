import LanternProofs.BlockRoom.Backend

namespace Lantern.Reference.BlockRoom
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

variable {S : Type} {isa : Isa}

def needSucceed (_a : Args) := True
def routeSucceed (_a : Args) (isa : Isa) :=
  ticksSucceed isa

def needFailed (_a : Args) := False
def routeFailed (_a : Args) (isa : Isa) :=
  ticksFailed isa

def needFinish (a : Args) := needSucceed a
def routeFinish (a : Args) (isa : Isa) :=
  ticksFinish isa ++
    (routeSucceed a isa)

def needPayload (a : Args) := a.withdrawBytes ≤ a.extent-a.first 112 ∧ needFinish a
def routePayload (a : Args) (isa : Isa) :=
  ticksPayload a isa ++
    (if a.withdrawBytes ≤ a.extent-a.first 112 then routeFinish a isa else routeFailed a isa)

def needBid (a : Args) := a.bidSize ≤ a.space 104 ∧ needPayload a
def routeBid (a : Args) (isa : Isa) :=
  ticksBid a isa ++
    (if a.bidSize ≤ a.space 104 then routePayload a isa else routeFailed a isa)

def needPayments (a : Args) := a.room 96 40 1 ∧ needBid a
def routePayments (a : Args) (isa : Isa) :=
  ticksPayments a isa ++
    (if a.room 96 40 1 then routeBid a isa else routeFailed a isa)

def needBuilderRows (a : Args) := a.room 88 96 a.growth.builders ∧ needPayments a
def routeBuilderRows (a : Args) (isa : Isa) :=
  ticksBuilderRows a isa ++
    (if a.room 88 96 a.growth.builders then routePayments a isa else routeFailed a isa)

def needBuilders (a : Args) := if a.fork = .gloas then needBuilderRows a else needSucceed a
def routeBuilders (a : Args) (isa : Isa) :=
  ticksBuilders a isa ++
    (if a.fork = .gloas then routeBuilderRows a isa else routeSucceed a isa)

def needConsolidations (a : Args) := a.room 80 16 a.growth.consolidations ∧ needBuilders a
def routeConsolidations (a : Args) (isa : Isa) :=
  ticksConsolidations a isa ++
    (if a.room 80 16 a.growth.consolidations then routeBuilders a isa else routeFailed a isa)

def needWithdrawals (a : Args) := a.room 72 24 a.growth.withdrawals ∧ needConsolidations a
def routeWithdrawals (a : Args) (isa : Isa) :=
  ticksWithdrawals a isa ++
    (if a.room 72 24 a.growth.withdrawals then routeConsolidations a isa else routeFailed a isa)

def needDeposits (a : Args) := a.room 64 192 a.pending ∧ needWithdrawals a
def routeDeposits (a : Args) (isa : Isa) :=
  ticksDeposits a isa ++
    (if a.room 64 192 a.pending then routeWithdrawals a isa else routeFailed a isa)

def needExecution (a : Args) := if a.execution then needDeposits a else needSucceed a
def routeExecution (a : Args) (isa : Isa) :=
  ticksExecution a isa ++
    (if a.execution then routeDeposits a isa else routeSucceed a isa)

def needInactivity (a : Args) := a.room 40 8 a.extra ∧ needExecution a
def routeInactivity (a : Args) (isa : Isa) :=
  ticksInactivity a isa ++
    (if a.room 40 8 a.extra then routeExecution a isa else routeFailed a isa)

def needCurrentFlags (a : Args) := a.room 32 1 a.extra ∧ needInactivity a
def routeCurrentFlags (a : Args) (isa : Isa) :=
  ticksCurrentFlags a isa ++
    (if a.room 32 1 a.extra then routeInactivity a isa else routeFailed a isa)

def needPreviousFlags (a : Args) := a.room 24 1 a.extra ∧ needCurrentFlags a
def routePreviousFlags (a : Args) (isa : Isa) :=
  ticksPreviousFlags a isa ++
    (if a.room 24 1 a.extra then routeCurrentFlags a isa else routeFailed a isa)

def scanNew (isa : Isa) (p : Nat) : List Nat → List Tick
  | [] => ticksNewTest isa
  | n::ns => ticksNewTest isa ++ (ticksNewItem p isa ++ scanNew isa (p+n) ns)

def needCurStart (a : Args) := a.current.sum + a.attBytes ≤ a.extent-a.first 32 ∧ needSucceed a
def routeCurStart (a : Args) (isa : Isa) :=
  ticksCurStart a isa ++
    (scanNew isa (a.state+a.first 32) a.current ++ (ticksNewEnough isa ++
      (if a.current.sum + a.attBytes ≤ a.extent-a.first 32 then routeSucceed a isa else routeFailed a isa)))

def scanOld (isa : Isa) (p : Nat) : List Nat → List Tick
  | [] => ticksOldTest isa
  | n::ns => ticksOldTest isa ++ (ticksOldItem p isa ++ scanOld isa (p+n) ns)

def needAttStart (a : Args) := a.prior.sum + a.attBytes ≤ a.space 24 ∧ needCurStart a
def routeAttStart (a : Args) (isa : Isa) :=
  ticksAttStart a isa ++
    (scanOld isa (a.state+a.first 24) a.prior ++ (ticksOldEnough isa ++
      (if a.prior.sum + a.attBytes ≤ a.space 24 then routeCurStart a isa else routeFailed a isa)))

def needPhase (a : Args) := if a.fork = .phase0 then needAttStart a else needPreviousFlags a
def routePhase (a : Args) (isa : Isa) :=
  ticksPhase a isa ++
    (if a.fork = .phase0 then routeAttStart a isa else routePreviousFlags a isa)

def needBalances (a : Args) := a.room 16 8 a.extra ∧ needPhase a
def routeBalances (a : Args) (isa : Isa) :=
  ticksBalances a isa ++
    (if a.room 16 8 a.extra then routePhase a isa else routeFailed a isa)

def needRegistry (a : Args) := a.room 8 128 a.extra ∧ needBalances a
def routeRegistry (a : Args) (isa : Isa) :=
  ticksRegistry a isa ++
    (if a.room 8 128 a.extra then routeBalances a isa else routeFailed a isa)

def needLegacy (a : Args) := if a.legacy then needRegistry a else needExecution a
def routeLegacy (a : Args) (isa : Isa) :=
  ticksLegacy a isa ++
    (if a.legacy then routeRegistry a isa else routeExecution a isa)

def needVote (a : Args) := a.room 0 72 1 ∧ needLegacy a
def routeVote (a : Args) (isa : Isa) :=
  ticksVote a isa ++
    (if a.room 0 72 1 then routeLegacy a isa else routeFailed a isa)

def needStart (a : Args) := needVote a
def routeStart (a : Args) (isa : Isa) :=
  ticksStart isa ++
    (routeVote a isa)

abbrev path := routeStart

theorem requirements (a : Args) : enough a ↔ needStart a := by
  by_cases hl : a.legacy <;> by_cases hq : a.execution <;> by_cases hp : a.fork = .phase0 <;>
    by_cases hb : a.fork = .gloas
  all_goals try exact False.elim (hl (phaseLegacy a hp))
  all_goals try exact False.elim (phaseNoRequests a hp hq)
  all_goals try exact False.elim (noParent a hq hb)
  all_goals simp only [enough,validators,requests,parent,needSucceed,
    needFailed,
    needFinish,
    needPayload,
    needBid,
    needPayments,
    needBuilderRows,
    needBuilders,
    needConsolidations,
    needWithdrawals,
    needDeposits,
    needExecution,
    needInactivity,
    needCurrentFlags,
    needPreviousFlags,
    needCurStart,
    needAttStart,
    needPhase,
    needBalances,
    needRegistry,
    needLegacy,
    needVote,
    needStart,hl,hq,hp,hb,ite_true,ite_false,not_false_eq_true,
    true_implies,false_implies,and_true,true_and,and_assoc]
  all_goals simp_all [Args.legacy,Args.execution,SlotsRoom.deposits,and_assoc]

end Lantern.Reference.BlockRoom

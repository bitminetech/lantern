import LanternProofs.BlockRoom.Route

namespace Lantern.Reference.BlockRoom
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

variable {S : Type} {s : S} {isa : Isa} {B : Backend S} {steps left : Nat}

def Completed (B : Backend S) (m : Memory) (a : Args) (s : S) (l : List Tick) :=
  ∃ t, B.done (status a) t ∧ result m a (status a) (B.mem t) ∧
    (∀ q, ¬Writable a q → B.mem t q = m q) ∧ B.segment s t l

theorem Completed.prepend {u : S} {xs ys : List Tick}
    (c : Completed B m a u ys) (seg : B.segment s u xs) : Completed B m a s (xs++ys) := by
  obtain ⟨t,ht,o,fr,w⟩ := c
  exact ⟨t,ht,o,fr,B.chain seg w⟩

theorem Steps.runSucceed (st : Steps m a isa B) (_he : Entry m a)
    (fit : enough a ↔ needSucceed a) (hs : B.succeed s) : Completed B m a s (routeSucceed a isa) := by
  obtain ⟨u,hu,x,mem⟩ := st.succeed hs
  have hs' : status a = 0 := by rw [status,ite_eq_left (fit.mpr True.intro)];rfl
  refine ⟨u,?_,⟨rfl,mem⟩,fun q _ => congrFun mem q,x⟩
  rw [hs'];exact hu

theorem Steps.runFailed (st : Steps m a isa B) (_he : Entry m a)
    (fit : enough a ↔ needFailed a) (hs : B.failed s) : Completed B m a s (routeFailed a isa) := by
  obtain ⟨u,hu,x,mem⟩ := st.failed hs
  have hs' : status a = 1 := by rw [status,ite_eq_right fit.mp];rfl
  refine ⟨u,?_,⟨rfl,mem⟩,fun q _ => congrFun mem q,x⟩
  rw [hs'];exact hu

theorem Steps.runFinish (st : Steps m a isa B) (he : Entry m a)
    (fit : enough a ↔ needFinish a) (hs : B.finish s) : Completed B m a s (routeFinish a isa) := by
  obtain ⟨u,hu,x⟩ := st.finish hs
  unfold routeFinish
  apply Completed.prepend _ x
  exact st.runSucceed he fit hu

theorem Steps.runPayload (st : Steps m a isa B) (he : Entry m a) (hb : a.fork = .gloas)
    (fit : enough a ↔ needPayload a) (hs : B.payload s) : Completed B m a s (routePayload a isa) := by
  obtain ⟨u,hu,x⟩ := st.payload hb hs
  unfold routePayload
  apply Completed.prepend _ x
  by_cases ok : a.withdrawBytes ≤ a.extent-a.first 112
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runFinish he (fit.trans (by simp [needPayload,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needPayload,ok,needFailed])) hu

theorem Steps.runBid (st : Steps m a isa B) (he : Entry m a) (hb : a.fork = .gloas)
    (fit : enough a ↔ needBid a) (hs : B.bid s) : Completed B m a s (routeBid a isa) := by
  obtain ⟨u,hu,x⟩ := st.bid hb hs
  unfold routeBid
  apply Completed.prepend _ x
  by_cases ok : a.bidSize ≤ a.space 104
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runPayload he hb (fit.trans (by simp [needBid,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needBid,ok,needFailed])) hu

theorem Steps.runPayments (st : Steps m a isa B) (he : Entry m a) (hb : a.fork = .gloas)
    (fit : enough a ↔ needPayments a) (hs : B.payments s) : Completed B m a s (routePayments a isa) := by
  obtain ⟨u,hu,x⟩ := st.payments hb hs
  unfold routePayments
  apply Completed.prepend _ x
  by_cases ok : a.room 96 40 1
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runBid he hb (fit.trans (by simp [needPayments,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needPayments,ok,needFailed])) hu

theorem Steps.runBuilderRows (st : Steps m a isa B) (he : Entry m a) (hb : a.fork = .gloas)
    (fit : enough a ↔ needBuilderRows a) (hs : B.builderRows s) : Completed B m a s (routeBuilderRows a isa) := by
  obtain ⟨u,hu,x⟩ := st.builderRows hb hs
  unfold routeBuilderRows
  apply Completed.prepend _ x
  by_cases ok : a.room 88 96 a.growth.builders
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runPayments he hb (fit.trans (by simp [needBuilderRows,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needBuilderRows,ok,needFailed])) hu

theorem Steps.runBuilders (st : Steps m a isa B) (he : Entry m a)
    (fit : enough a ↔ needBuilders a) (hs : B.builders s) : Completed B m a s (routeBuilders a isa) := by
  obtain ⟨u,hu,x⟩ := st.builders hs
  unfold routeBuilders
  apply Completed.prepend _ x
  by_cases ok : a.fork = .gloas
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runBuilderRows he ok (fit.trans (by simp [needBuilders,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runSucceed he (fit.trans (by simp [needBuilders,ok,needFailed])) hu

theorem Steps.runConsolidations (st : Steps m a isa B) (he : Entry m a) (hq : a.execution)
    (fit : enough a ↔ needConsolidations a) (hs : B.consolidations s) : Completed B m a s (routeConsolidations a isa) := by
  obtain ⟨u,hu,x⟩ := st.consolidations hq hs
  unfold routeConsolidations
  apply Completed.prepend _ x
  by_cases ok : a.room 80 16 a.growth.consolidations
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runBuilders he (fit.trans (by simp [needConsolidations,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needConsolidations,ok,needFailed])) hu

theorem Steps.runWithdrawals (st : Steps m a isa B) (he : Entry m a) (hq : a.execution)
    (fit : enough a ↔ needWithdrawals a) (hs : B.withdrawals s) : Completed B m a s (routeWithdrawals a isa) := by
  obtain ⟨u,hu,x⟩ := st.withdrawals hq hs
  unfold routeWithdrawals
  apply Completed.prepend _ x
  by_cases ok : a.room 72 24 a.growth.withdrawals
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runConsolidations he hq (fit.trans (by simp [needWithdrawals,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needWithdrawals,ok,needFailed])) hu

theorem Steps.runDeposits (st : Steps m a isa B) (he : Entry m a) (hq : a.execution)
    (fit : enough a ↔ needDeposits a) (hs : B.deposits s) : Completed B m a s (routeDeposits a isa) := by
  obtain ⟨u,hu,x⟩ := st.deposits hq hs
  unfold routeDeposits
  apply Completed.prepend _ x
  by_cases ok : a.room 64 192 a.pending
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runWithdrawals he hq (fit.trans (by simp [needDeposits,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needDeposits,ok,needFailed])) hu

theorem Steps.runExecution (st : Steps m a isa B) (he : Entry m a)
    (fit : enough a ↔ needExecution a) (hs : B.execution s) : Completed B m a s (routeExecution a isa) := by
  obtain ⟨u,hu,x⟩ := st.execution hs
  unfold routeExecution
  apply Completed.prepend _ x
  by_cases ok : a.execution
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runDeposits he ok (fit.trans (by simp [needExecution,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runSucceed he (fit.trans (by simp [needExecution,ok,needFailed])) hu

theorem Steps.runInactivity (st : Steps m a isa B) (he : Entry m a) (hl : a.legacy) (hn : a.fork ≠ .phase0)
    (fit : enough a ↔ needInactivity a) (hs : B.inactivity s) : Completed B m a s (routeInactivity a isa) := by
  obtain ⟨u,hu,x⟩ := st.inactivity hl hn hs
  unfold routeInactivity
  apply Completed.prepend _ x
  by_cases ok : a.room 40 8 a.extra
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runExecution he (fit.trans (by simp [needInactivity,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needInactivity,ok,needFailed])) hu

theorem Steps.runCurrentFlags (st : Steps m a isa B) (he : Entry m a) (hl : a.legacy) (hn : a.fork ≠ .phase0)
    (fit : enough a ↔ needCurrentFlags a) (hs : B.currentFlags s) : Completed B m a s (routeCurrentFlags a isa) := by
  obtain ⟨u,hu,x⟩ := st.currentFlags hl hn hs
  unfold routeCurrentFlags
  apply Completed.prepend _ x
  by_cases ok : a.room 32 1 a.extra
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runInactivity he hl hn (fit.trans (by simp [needCurrentFlags,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needCurrentFlags,ok,needFailed])) hu

theorem Steps.runPreviousFlags (st : Steps m a isa B) (he : Entry m a) (hl : a.legacy) (hn : a.fork ≠ .phase0)
    (fit : enough a ↔ needPreviousFlags a) (hs : B.previousFlags s) : Completed B m a s (routePreviousFlags a isa) := by
  obtain ⟨u,hu,x⟩ := st.previousFlags hl hn hs
  unfold routePreviousFlags
  apply Completed.prepend _ x
  by_cases ok : a.room 24 1 a.extra
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runCurrentFlags he hl hn (fit.trans (by simp [needPreviousFlags,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needPreviousFlags,ok,needFailed])) hu

theorem Steps.walkNew (st : Steps m a isa B) (w : Walk m a p ns) (fit : ns.sum ≤ left)
    (hl : left < cap) (hs : B.newTest p ns.length left s) :
    ∃ t, B.newEnough (left-ns.sum) t ∧ B.segment s t (scanNew isa p ns) := by
  induction ns generalizing s left p with
  | nil =>
    obtain ⟨t,ht,seg⟩ := st.newTest (by change 0 < cap;decide) hs
    simp only [List.length_nil,ite_true] at ht
    exact ⟨t,ht,seg⟩
  | cons n ns ih =>
    have lower : (n::ns).length ≤ (n::ns).sum := by
      clear hs
      have aux : ∀ (x : Nat) (ys : List Nat), SlotsRoom.Nested m x ys → ys.length ≤ ys.sum := by
        intro x ys
        induction ys generalizing x with
        | nil => simp
        | cons q qs hyp =>
          rintro ⟨_,size,_,tail⟩
          have := hyp _ tail
          simp only [List.length_cons,List.sum_cons];omega
      exact aux _ _ w.remain
    obtain ⟨u,hu,x⟩ := st.newTest (Nat.lt_of_le_of_lt (Nat.le_trans lower fit) hl) hs
    rw [List.length_cons,ite_eq_right (Nat.succ_ne_zero _)] at hu
    rw [List.sum_cons] at fit
    obtain ⟨v,hv,y⟩ := st.newItem w (by omega) hu
    obtain ⟨t,ht,z⟩ := ih w.next (by omega : ns.sum ≤ left-n) (by omega) hv
    rw [List.sum_cons,← Nat.sub_sub]
    exact ⟨t,ht,B.chain x (B.chain y z)⟩

theorem Steps.runCurStart (st : Steps m a isa B) (he : Entry m a) (hp : a.fork = .phase0)
    (fit : enough a ↔ needCurStart a) (hs : B.curStart s) : Completed B m a s (routeCurStart a isa) := by
  obtain ⟨u,hu,x⟩ := st.curStart hp hs
  unfold routeCurStart
  apply Completed.prepend _ x
  have v := (he.registry (phaseLegacy a hp)).current hp
  have size := v.live
  have hi := he.extentLt
  have bd := v.bound
  have fitList : a.current.sum ≤ a.extent-a.first 32 := by omega
  have upper : a.extent-a.first 32 < cap := by omega
  obtain ⟨v',hv,y⟩ := st.walkNew (v.walk he) fitList upper hu
  apply Completed.prepend _ y
  obtain ⟨w,hw,z⟩ := st.newEnough hp (Nat.lt_of_le_of_lt (Nat.sub_le _ _) upper) hv
  apply Completed.prepend _ z
  have iff : a.attBytes ≤ a.extent-a.first 32-a.current.sum ↔ a.current.sum+a.attBytes ≤ a.extent-a.first 32 := by omega
  simp only [iff] at hw
  by_cases ok : a.current.sum+a.attBytes ≤ a.extent-a.first 32
  · rw [ite_eq_left ok] at hw ⊢
    exact st.runSucceed he (fit.trans (by simp [needCurStart,ok])) hw
  · rw [ite_eq_right ok] at hw ⊢
    exact st.runFailed he (fit.trans (by simp [needCurStart,ok,needFailed])) hw

theorem Steps.walkOld (st : Steps m a isa B) (w : Walk m a p ns) (fit : ns.sum ≤ left)
    (hl : left < cap) (hs : B.oldTest p ns.length left s) :
    ∃ t, B.oldEnough (left-ns.sum) t ∧ B.segment s t (scanOld isa p ns) := by
  induction ns generalizing s left p with
  | nil =>
    obtain ⟨t,ht,seg⟩ := st.oldTest (by change 0 < cap;decide) hs
    simp only [List.length_nil,ite_true] at ht
    exact ⟨t,ht,seg⟩
  | cons n ns ih =>
    have lower : (n::ns).length ≤ (n::ns).sum := by
      clear hs
      have aux : ∀ (x : Nat) (ys : List Nat), SlotsRoom.Nested m x ys → ys.length ≤ ys.sum := by
        intro x ys
        induction ys generalizing x with
        | nil => simp
        | cons q qs hyp =>
          rintro ⟨_,size,_,tail⟩
          have := hyp _ tail
          simp only [List.length_cons,List.sum_cons];omega
      exact aux _ _ w.remain
    obtain ⟨u,hu,x⟩ := st.oldTest (Nat.lt_of_le_of_lt (Nat.le_trans lower fit) hl) hs
    rw [List.length_cons,ite_eq_right (Nat.succ_ne_zero _)] at hu
    rw [List.sum_cons] at fit
    obtain ⟨v,hv,y⟩ := st.oldItem w (by omega) hu
    obtain ⟨t,ht,z⟩ := ih w.next (by omega : ns.sum ≤ left-n) (by omega) hv
    rw [List.sum_cons,← Nat.sub_sub]
    exact ⟨t,ht,B.chain x (B.chain y z)⟩

theorem Steps.runAttStart (st : Steps m a isa B) (he : Entry m a) (hp : a.fork = .phase0)
    (fit : enough a ↔ needAttStart a) (hs : B.attStart s) : Completed B m a s (routeAttStart a isa) := by
  obtain ⟨u,hu,x⟩ := st.attStart hp hs
  unfold routeAttStart
  apply Completed.prepend _ x
  have v := (he.registry (phaseLegacy a hp)).prior hp
  have size := v.live
  have hi := he.extentLt
  have bd := v.bound
  have fitList : a.prior.sum ≤ a.space 24 := by unfold Args.space; rw [show 24+8 = (32 : Nat) by decide]; omega
  have upper : a.space 24 < cap := by unfold Args.space; rw [show 24+8 = (32 : Nat) by decide]; omega
  obtain ⟨v',hv,y⟩ := st.walkOld (v.walk he) fitList upper hu
  apply Completed.prepend _ y
  obtain ⟨w,hw,z⟩ := st.oldEnough hp (Nat.lt_of_le_of_lt (Nat.sub_le _ _) upper) hv
  apply Completed.prepend _ z
  have iff : a.attBytes ≤ a.space 24-a.prior.sum ↔ a.prior.sum+a.attBytes ≤ a.space 24 := by omega
  simp only [iff] at hw
  by_cases ok : a.prior.sum+a.attBytes ≤ a.space 24
  · rw [ite_eq_left ok] at hw ⊢
    exact st.runCurStart he hp (fit.trans (by simp [needAttStart,ok])) hw
  · rw [ite_eq_right ok] at hw ⊢
    exact st.runFailed he (fit.trans (by simp [needAttStart,ok,needFailed])) hw

theorem Steps.runPhase (st : Steps m a isa B) (he : Entry m a) (hl : a.legacy)
    (fit : enough a ↔ needPhase a) (hs : B.phase s) : Completed B m a s (routePhase a isa) := by
  obtain ⟨u,hu,x⟩ := st.phase hl hs
  unfold routePhase
  apply Completed.prepend _ x
  by_cases ok : a.fork = .phase0
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runAttStart he ok (fit.trans (by simp [needPhase,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runPreviousFlags he hl ok (fit.trans (by simp [needPhase,ok,needFailed])) hu

theorem Steps.runBalances (st : Steps m a isa B) (he : Entry m a) (hl : a.legacy)
    (fit : enough a ↔ needBalances a) (hs : B.balances s) : Completed B m a s (routeBalances a isa) := by
  obtain ⟨u,hu,x⟩ := st.balances hl hs
  unfold routeBalances
  apply Completed.prepend _ x
  by_cases ok : a.room 16 8 a.extra
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runPhase he hl (fit.trans (by simp [needBalances,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needBalances,ok,needFailed])) hu

theorem Steps.runRegistry (st : Steps m a isa B) (he : Entry m a) (hl : a.legacy)
    (fit : enough a ↔ needRegistry a) (hs : B.registry s) : Completed B m a s (routeRegistry a isa) := by
  obtain ⟨u,hu,x⟩ := st.registry hl hs
  unfold routeRegistry
  apply Completed.prepend _ x
  by_cases ok : a.room 8 128 a.extra
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runBalances he hl (fit.trans (by simp [needRegistry,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needRegistry,ok,needFailed])) hu

theorem Steps.runLegacy (st : Steps m a isa B) (he : Entry m a)
    (fit : enough a ↔ needLegacy a) (hs : B.legacy s) : Completed B m a s (routeLegacy a isa) := by
  obtain ⟨u,hu,x⟩ := st.legacy hs
  unfold routeLegacy
  apply Completed.prepend _ x
  by_cases ok : a.legacy
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runRegistry he ok (fit.trans (by simp [needLegacy,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runExecution he (fit.trans (by simp [needLegacy,ok,needFailed])) hu

theorem Steps.runVote (st : Steps m a isa B) (he : Entry m a)
    (fit : enough a ↔ needVote a) (hs : B.vote s) : Completed B m a s (routeVote a isa) := by
  obtain ⟨u,hu,x⟩ := st.vote hs
  unfold routeVote
  apply Completed.prepend _ x
  by_cases ok : a.room 0 72 1
  · rw [ite_eq_left ok] at hu ⊢
    exact st.runLegacy he (fit.trans (by simp [needVote,ok,needFailed])) hu
  · rw [ite_eq_right ok] at hu ⊢
    exact st.runFailed he (fit.trans (by simp [needVote,ok,needFailed])) hu

theorem Steps.runStart (st : Steps m a isa B) (he : Entry m a)
    (fit : enough a ↔ needStart a) (hs : B.start s) : Completed B m a s (routeStart a isa) := by
  obtain ⟨u,hu,x⟩ := st.start hs
  unfold routeStart
  apply Completed.prepend _ x
  exact st.runVote he fit hu

theorem Steps.run (st : Steps m a isa B) (he : Entry m a) (hs : B.start s) :
    Completed B m a s (path a isa) := st.runStart he (requirements a) hs

end Lantern.Reference.BlockRoom

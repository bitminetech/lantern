import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}
abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.cpu.reg 2-x.sp).toNat ≤ 0
  names : ∀ c ∈ calls e l, c ∈ spec.callees

variable {l r : List Event}

theorem callsApp (e : Env) (x y : List Event) : calls e (x++y) = calls e x ++ calls e y :=
  List.filterMap_append

theorem Safe.join (h : Safe e a l) (k : Safe e a r) : Safe e a (l++r) := by
  constructor
  · intro w q hq
    rw [Lantern.Proofs.RISCV64.ActivationChurn.dataAppend,List.mem_append] at hq
    exact hq.elim (h.access w q) (k.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (k.low x)
  · intro c hc
    rw [callsApp,List.mem_append] at hc
    exact hc.elim (h.names c) (k.names c)

def Permitted (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q

theorem localSafe (_ha : admitted e m a)
    (whereSP : ∀ x ∈ l, x.sp = e.cpu.reg 2)
    (rw : ∀ x ∈ l.flatMap Event.accesses, Permitted e a x)
    (names : ∀ c ∈ calls e l, c ∈ spec.callees) : Safe e a l := by
  refine ⟨?_,?_,names⟩
  · intro w q hq
    obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
    obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
    rw [← beq_iff_eq.mp hw]
    exact rw x hx q inside ns
  · intro x hx
    rw [whereSP x hx,BitVec.sub_self];decide

theorem readPerm (fit : Fits p n) (read : ∀ q, Within p n q → Readable a q) :
    Permitted e a ⟨false,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))



theorem writePerm (fit : Fits p n) (dest : ∀ q, Within p n q → Writable a q) :
    Permitted e a ⟨true,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj))



theorem outPerm (fit : Fits p n) (dest : ∀ q, Within p n q → Writable a q) :
    Permitted e a ⟨false,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inr (dest _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))

theorem safeScratch (ha : admitted e m a) (he : Entry m a) : Safe e a (scratchLog e a) := by
  apply localSafe ha
  · simp [scratchLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [scratchLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (scratchSpan he).fit (scratchSpan he).rd
  · simp [scratchLog,quiet,rwEvent,row,atSP,calls]

theorem safeLimit (ha : admitted e m a) (he : Entry m a) : Safe e a (limitLog e a) := by
  apply localSafe ha
  · simp [limitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [limitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (priorSpan he (off:=16) (by decide) (by omega)).fit (priorSpan he (off:=16) (by decide) (by omega)).rd
  · simp [limitLog,quiet,rwEvent,row,atSP,calls]

theorem safeInit (ha : admitted e m a) (he : Entry m a) : Safe e a (initLog e a) := by
  apply localSafe ha
  · simp [initLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [initLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · exact readPerm (indexSpan he).fit (indexSpan he).rd
    · exact writePerm (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr
    · exact writePerm (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr
    · exact writePerm (outSpan he (off:=16) (by decide) (by decide)).fit (outSpan he (off:=16) (by decide) (by decide)).wr
    · exact writePerm (outSpan he (off:=24) (by decide) (by decide)).fit (outSpan he (off:=24) (by decide) (by decide)).wr
    · exact writePerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr
  · simp [initLog,quiet,rwEvent,row,atSP,calls]

theorem safePrep (ha : admitted e m a) (he : Entry m a) : Safe e a (prepLog e a) := by
  apply localSafe ha
  · simp [prepLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [prepLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm (cursorSpan he).fit (cursorSpan he).rd
    · exact readPerm (fieldSpan he (off:=8) (by decide) (by decide)).fit (fieldSpan he (off:=8) (by decide) (by decide)).rd
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · simp [prepLog,quiet,rwEvent,row,atSP,calls]

theorem safeBound (ha : admitted e m a) (he : Entry m a) : Safe e a (boundLog e a) := by
  apply localSafe ha
  · simp [boundLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [boundLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact outPerm (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr
  · simp [boundLog,quiet,rwEvent,row,atSP,calls]

theorem safeCount (ha : admitted e m a) (_he : Entry m a) : Safe e a (countLog e a) := by
  apply localSafe ha
  · simp [countLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [countLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [countLog,quiet,rwEvent,row,atSP,calls]

theorem safeFull (ha : admitted e m a) (he : Entry m a) : Safe e a (fullLog e a) := by
  apply localSafe ha
  · simp [fullLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [fullLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact outPerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr
  · simp [fullLog,quiet,rwEvent,row,atSP,calls]

theorem safeValid (ha : admitted e m a) (_he : Entry m a) : Safe e a (validLog e a) := by
  apply localSafe ha
  · simp [validLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [validLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [validLog,quiet,rwEvent,row,atSP,calls]

theorem safeOpen (ha : admitted e m a) (_he : Entry m a) : Safe e a (openLog e a) := by
  apply localSafe ha
  · simp [openLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [openLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [openLog,quiet,rwEvent,row,atSP,calls]

theorem safePT (ha : admitted e m a) (_he : Entry m a) : Safe e a (ptLog e a) := by
  apply localSafe ha
  · simp [ptLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [ptLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [ptLog,quiet,rwEvent,row,atSP,calls]

theorem safePK (ha : admitted e m a) (he : Entry m a) (hj : j < a.used) : Safe e a (pkLog e a j) := by
  apply localSafe ha
  · simp [pkLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [pkLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (priorAligned he hj (off:=32) (by decide) (by decide)).fit (priorAligned he hj (off:=32) (by decide) (by decide)).rd
  · simp [pkLog,quiet,rwEvent,row,atSP,calls]

theorem safePA (ha : admitted e m a) (he : Entry m a) (hj : j < a.used) : Safe e a (paLog e a j) := by
  apply localSafe ha
  · simp [paLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [paLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (priorAligned he hj (off:=64) (by decide) (by decide)).fit (priorAligned he hj (off:=64) (by decide) (by decide)).rd
  · simp [paLog,quiet,rwEvent,row,atSP,calls]

theorem safePN (ha : admitted e m a) (_he : Entry m a) : Safe e a (pnLog e a) := by
  apply localSafe ha
  · simp [pnLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [pnLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [pnLog,quiet,rwEvent,row,atSP,calls]

theorem safeSwitch (ha : admitted e m a) (he : Entry m a) : Safe e a (switchLog e a) := by
  apply localSafe ha
  · simp [switchLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [switchLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact outPerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr
  · simp [switchLog,quiet,rwEvent,row,atSP,calls]

theorem safeWT (ha : admitted e m a) (_he : Entry m a) : Safe e a (wtLog e a) := by
  apply localSafe ha
  · simp [wtLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [wtLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [wtLog,quiet,rwEvent,row,atSP,calls]

theorem safeWK (ha : admitted e m a) (he : Entry m a) (hj : j < limit a) : Safe e a (wkLog e a j) := by
  apply localSafe ha
  · simp [wkLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [wkLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact outPerm (destSpan he (i:=j) hj (n:=8) (off:=48) (by decide) (by decide)).fit (destSpan he (i:=j) hj (n:=8) (off:=48) (by decide) (by decide)).wr
  · simp [wkLog,quiet,rwEvent,row,atSP,calls]

theorem safeWA (ha : admitted e m a) (he : Entry m a) (hj : j < limit a) : Safe e a (waLog e a j) := by
  apply localSafe ha
  · simp [waLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [waLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact outPerm (destSpan he (i:=j) hj (n:=8) (off:=80) (by decide) (by decide)).fit (destSpan he (i:=j) hj (n:=8) (off:=80) (by decide) (by decide)).wr
  · simp [waLog,quiet,rwEvent,row,atSP,calls]

theorem safeWN (ha : admitted e m a) (_he : Entry m a) : Safe e a (wnLog e a) := by
  apply localSafe ha
  · simp [wnLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [wnLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [wnLog,quiet,rwEvent,row,atSP,calls]

theorem safeBalance (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (balanceLog e a idx) := by
  apply localSafe ha
  · simp [balanceLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [balanceLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he (off:=16) (by decide) (by decide)).fit (fieldSpan he (off:=16) (by decide) (by decide)).rd
    · exact readPerm (accountSpan he hi).fit (accountSpan he hi).rd
  · simp [balanceLog,quiet,rwEvent,row,atSP,calls]

theorem safePrefixTest (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (prefixtestLog e a idx) := by
  apply localSafe ha
  · simp [prefixtestLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [prefixtestLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).rd
    · exact readPerm (itemSpan he hi (off:=48) (n:=1) (by decide)).fit (itemSpan he hi (off:=48) (n:=1) (by decide)).rd
  · simp [prefixtestLog,quiet,rwEvent,row,atSP,calls]

theorem safeOther (ha : admitted e m a) (_he : Entry m a) : Safe e a (otherLog e a) := by
  apply localSafe ha
  · simp [otherLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [otherLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [otherLog,quiet,rwEvent,row,atSP,calls]

theorem safeDue (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (dueLog e a idx) := by
  apply localSafe ha
  · simp [dueLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [dueLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).rd
  · simp [dueLog,quiet,rwEvent,row,atSP,calls]

theorem safePositive (ha : admitted e m a) (_he : Entry m a) : Safe e a (positiveLog e a) := by
  apply localSafe ha
  · simp [positiveLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [positiveLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [positiveLog,quiet,rwEvent,row,atSP,calls]

theorem safeDirect (ha : admitted e m a) (_he : Entry m a) : Safe e a (directLog e a) := by
  apply localSafe ha
  · simp [directLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [directLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [directLog,quiet,rwEvent,row,atSP,calls]

theorem safeCap (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (capLog e a idx) := by
  apply localSafe ha
  · simp [capLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [capLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=48) (n:=1) (by decide)).fit (itemSpan he hi (off:=48) (n:=1) (by decide)).rd
  · simp [capLog,quiet,rwEvent,row,atSP,calls]

theorem safeGrow (ha : admitted e m a) (_he : Entry m a) : Safe e a (growLog e a) := by
  apply localSafe ha
  · simp [growLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [growLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [growLog,quiet,rwEvent,row,atSP,calls]

theorem safeEffectiveTest (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (effectivetestLog e a idx) := by
  apply localSafe ha
  · simp [effectivetestLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [effectivetestLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemAligned he hi (off:=80) (by decide) (by decide)).fit (itemAligned he hi (off:=80) (by decide) (by decide)).rd
  · simp [effectivetestLog,quiet,rwEvent,row,atSP,calls]

theorem safeExcess (ha : admitted e m a) (_he : Entry m a) : Safe e a (excessLog e a) := by
  apply localSafe ha
  · simp [excessLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [excessLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [excessLog,quiet,rwEvent,row,atSP,calls]

theorem safeReduce (ha : admitted e m a) (_he : Entry m a) : Safe e a (reduceLog e a) := by
  apply localSafe ha
  · simp [reduceLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [reduceLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [reduceLog,quiet,rwEvent,row,atSP,calls]

theorem safeCheck (ha : admitted e m a) (he : Entry m a) : Safe e a (checkLog e a) := by
  apply localSafe ha
  · simp [checkLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [checkLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact outPerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr
    · exact outPerm (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr
  · simp [checkLog,quiet,rwEvent,row,atSP,calls]

theorem safePay (ha : admitted e m a) (he : Entry m a) (space : pos < limit a) : Safe e a (payLog e a pos) := by
  apply localSafe ha
  · simp [payLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [payLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl
    · exact writePerm (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).wr
    · exact writePerm (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr
    · exact writePerm (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).wr
    · exact writePerm (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).wr
    · exact writePerm (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).wr
  · simp [payLog,quiet,rwEvent,row,atSP,calls]

theorem safeAddress0 (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) (space : pos < limit a) : Safe e a (address0Log e a idx pos) := by
  apply localSafe ha
  · simp [address0Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [address0Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact readPerm (itemSpan he hi (off:=60) (n:=1) (by decide)).fit (itemSpan he hi (off:=60) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=56) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=56) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=61) (n:=1) (by decide)).fit (itemSpan he hi (off:=61) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=57) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=57) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=62) (n:=1) (by decide)).fit (itemSpan he hi (off:=62) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=58) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=58) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=63) (n:=1) (by decide)).fit (itemSpan he hi (off:=63) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=59) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=59) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=64) (n:=1) (by decide)).fit (itemSpan he hi (off:=64) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=60) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=60) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=65) (n:=1) (by decide)).fit (itemSpan he hi (off:=65) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=61) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=61) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=66) (n:=1) (by decide)).fit (itemSpan he hi (off:=66) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=62) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=62) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=67) (n:=1) (by decide)).fit (itemSpan he hi (off:=67) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=63) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=63) (n:=1) (by decide) (by decide)).wr
  · simp [address0Log,quiet,rwEvent,row,atSP,calls]

theorem safeAddress1 (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) (space : pos < limit a) : Safe e a (address1Log e a idx pos) := by
  apply localSafe ha
  · simp [address1Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [address1Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact readPerm (itemSpan he hi (off:=68) (n:=1) (by decide)).fit (itemSpan he hi (off:=68) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=64) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=64) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=69) (n:=1) (by decide)).fit (itemSpan he hi (off:=69) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=65) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=65) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=70) (n:=1) (by decide)).fit (itemSpan he hi (off:=70) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=66) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=66) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=71) (n:=1) (by decide)).fit (itemSpan he hi (off:=71) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=67) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=67) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=72) (n:=1) (by decide)).fit (itemSpan he hi (off:=72) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=68) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=68) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=73) (n:=1) (by decide)).fit (itemSpan he hi (off:=73) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=69) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=69) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=74) (n:=1) (by decide)).fit (itemSpan he hi (off:=74) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=70) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=70) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=75) (n:=1) (by decide)).fit (itemSpan he hi (off:=75) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=71) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=71) (n:=1) (by decide) (by decide)).wr
  · simp [address1Log,quiet,rwEvent,row,atSP,calls]

theorem safeAddress2 (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) (space : pos < limit a) : Safe e a (address2Log e a idx pos) := by
  apply localSafe ha
  · simp [address2Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [address2Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact readPerm (itemSpan he hi (off:=76) (n:=1) (by decide)).fit (itemSpan he hi (off:=76) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=77) (n:=1) (by decide)).fit (itemSpan he hi (off:=77) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=78) (n:=1) (by decide)).fit (itemSpan he hi (off:=78) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (off:=79) (n:=1) (by decide)).fit (itemSpan he hi (off:=79) (n:=1) (by decide)).rd
    · exact writePerm (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).wr
  · simp [address2Log,quiet,rwEvent,row,atSP,calls]

theorem safeBump (ha : admitted e m a) (he : Entry m a) : Safe e a (bumpLog e a) := by
  apply localSafe ha
  · simp [bumpLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [bumpLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact outPerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr
    · exact writePerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr
  · simp [bumpLog,quiet,rwEvent,row,atSP,calls]

theorem safeCycle (ha : admitted e m a) (_he : Entry m a) : Safe e a (cycleLog e a) := by
  apply localSafe ha
  · simp [cycleLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [cycleLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [cycleLog,quiet,rwEvent,row,atSP,calls]

theorem safeWrap (ha : admitted e m a) (_he : Entry m a) : Safe e a (wrapLog e a) := by
  apply localSafe ha
  · simp [wrapLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [wrapLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [wrapLog,quiet,rwEvent,row,atSP,calls]

theorem safeIncrement (ha : admitted e m a) (he : Entry m a) : Safe e a (incrementLog e a) := by
  apply localSafe ha
  · simp [incrementLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [incrementLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact outPerm (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr
    · exact writePerm (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr
  · simp [incrementLog,quiet,rwEvent,row,atSP,calls]

theorem safeDone (ha : admitted e m a) (_he : Entry m a) : Safe e a (doneLog e a) := by
  apply localSafe ha
  · simp [doneLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [doneLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [doneLog,quiet,rwEvent,row,atSP,calls]

theorem safeShort (ha : admitted e m a) (_he : Entry m a) : Safe e a (shortLog e a) := by
  apply localSafe ha
  · simp [shortLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [shortLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [shortLog,quiet,rwEvent,row,atSP,calls]

theorem safeInvalid (ha : admitted e m a) (_he : Entry m a) : Safe e a (invalidLog e a) := by
  apply localSafe ha
  · simp [invalidLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [invalidLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [invalidLog,quiet,rwEvent,row,atSP,calls]

theorem safeBad (ha : admitted e m a) (_he : Entry m a) : Safe e a (badLog e a) := by
  apply localSafe ha
  · simp [badLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [badLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [badLog,quiet,rwEvent,row,atSP,calls]

theorem safeOverflow (ha : admitted e m a) (_he : Entry m a) : Safe e a (overflowLog e a) := by
  apply localSafe ha
  · simp [overflowLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [overflowLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [overflowLog,quiet,rwEvent,row,atSP,calls]


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    Safe e a (blockLog e a x) := by
  cases x with
  | scratch => exact safeScratch ha he
  | limitCheck => exact safeLimit ha he
  | init => exact safeInit ha he
  | prep => exact safePrep ha he
  | bound => exact safeBound ha he
  | count => exact safeCount ha he
  | full => exact safeFull ha he
  | valid => exact safeValid ha he
  | start => exact safeOpen ha he
  | test p =>
    cases p
    · exact safeWT ha he
    · exact safePT ha he
  | key p j =>
    cases p
    · exact safeWK ha he ok
    · exact safePK ha he ok
  | amount p j =>
    cases p
    · exact safeWA ha he ok
    · exact safePA ha he ok
  | step p =>
    cases p
    · exact safeWN ha he
    · exact safePN ha he
  | switch => exact safeSwitch ha he
  | balance idx => exact safeBalance ha he ok
  | prefixTest idx => exact safePrefixTest ha he ok
  | other => exact safeOther ha he
  | due idx => exact safeDue ha he ok
  | positive => exact safePositive ha he
  | direct => exact safeDirect ha he
  | cap idx => exact safeCap ha he ok
  | grow => exact safeGrow ha he
  | effectiveTest idx => exact safeEffectiveTest ha he ok
  | excess => exact safeExcess ha he
  | reduce => exact safeReduce ha he
  | check => exact safeCheck ha he
  | pay pos => exact safePay ha he ok
  | address0 idx pos => exact safeAddress0 ha he ok.1 ok.2
  | address1 idx pos => exact safeAddress1 ha he ok.1 ok.2
  | address2 idx pos => exact safeAddress2 ha he ok.1 ok.2
  | bump => exact safeBump ha he
  | cycle => exact safeCycle ha he
  | wrap => exact safeWrap ha he
  | increment => exact safeIncrement ha he
  | done => exact safeDone ha he
  | short => exact safeShort ha he
  | invalid => exact safeInvalid ha he
  | bad => exact safeBad ha he
  | overflow => exact safeOverflow ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    Safe e a (eventsLog e a path) := by
  induction path with
  | nil => apply localSafe ha <;> simp [eventsLog,calls]
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).join (ih rest)

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

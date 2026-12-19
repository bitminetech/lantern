import LanternProofs.SlashingPenaltySchedule
import LanternProofs.RISCV64.ProcessSlashings.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}

variable {path : Tape}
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



theorem safeScratch (ha : admitted e m a) (he : Entry m a) : Safe e a (scratchLog e a) := by
  apply localSafe ha
  · simp [scratchLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [scratchLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd
    · exact readPerm (scratchSpan he).fit (scratchSpan he).rd
  · simp [scratchLog,quiet,rwEvent,row,atSP,calls]

theorem safeInit (ha : admitted e m a) (he : Entry m a) : Safe e a (initLog e a) := by
  apply localSafe ha
  · simp [initLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [initLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · simp [initLog,quiet,rwEvent,row,atSP,calls]

theorem safeTest (ha : admitted e m a) (_he : Entry m a) : Safe e a (testLog e a) := by
  apply localSafe ha
  · simp [testLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [testLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [testLog,quiet,rwEvent,row,atSP,calls]

theorem safeActivation (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (activationLog e a idx) := by
  apply localSafe ha
  · simp [activationLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [activationLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=104) (by decide) (by decide)).fit (itemSpan he hi (off:=104) (by decide) (by decide)).rd
  · simp [activationLog,quiet,rwEvent,row,atSP,calls]

theorem safeExit (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (exitLog e a idx) := by
  apply localSafe ha
  · simp [exitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [exitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=112) (by decide) (by decide)).fit (itemSpan he hi (off:=112) (by decide) (by decide)).rd
  · simp [exitLog,quiet,rwEvent,row,atSP,calls]

theorem safeSum (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (sumLog e a idx) := by
  apply localSafe ha
  · simp [sumLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [sumLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).rd
  · simp [sumLog,quiet,rwEvent,row,atSP,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a) := by
  apply localSafe ha
  · simp [nextLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [nextLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,quiet,rwEvent,row,atSP,calls]

theorem safeFloor (ha : admitted e m a) (_he : Entry m a) : Safe e a (floorLog e a) := by
  apply localSafe ha
  · simp [floorLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [floorLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [floorLog,quiet,rwEvent,row,atSP,calls]

theorem safeRaise (ha : admitted e m a) (_he : Entry m a) : Safe e a (raiseLog e a) := by
  apply localSafe ha
  · simp [raiseLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [raiseLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [raiseLog,quiet,rwEvent,row,atSP,calls]

theorem safeSetup (ha : admitted e m a) (_he : Entry m a) : Safe e a (setupLog e a) := by
  apply localSafe ha
  · simp [setupLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [setupLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [setupLog,quiet,rwEvent,row,atSP,calls]

theorem safeRecent (ha : admitted e m a) (he : Entry m a) (hi : idx+4 ≤ window a.preset) : Safe e a (recentLog e a idx) := by
  apply localSafe ha
  · simp [recentLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [recentLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (slashSpan he (i:=idx) (by omega)).fit (slashSpan he (i:=idx) (by omega)).rd
  · simp [recentLog,quiet,rwEvent,row,atSP,calls]

theorem safeBump (ha : admitted e m a) (_he : Entry m a) : Safe e a (bumpLog e a) := by
  apply localSafe ha
  · simp [bumpLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [bumpLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [bumpLog,quiet,rwEvent,row,atSP,calls]

theorem safeMultiply (ha : admitted e m a) (_he : Entry m a) : Safe e a (multiplyLog e a) := by
  apply localSafe ha
  · simp [multiplyLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [multiplyLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [multiplyLog,quiet,rwEvent,row,atSP,calls]

theorem safeCap (ha : admitted e m a) (_he : Entry m a) : Safe e a (capLog e a) := by
  apply localSafe ha
  · simp [capLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [capLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [capLog,quiet,rwEvent,row,atSP,calls]

theorem safeLimit (ha : admitted e m a) (_he : Entry m a) : Safe e a (limitLog e a) := by
  apply localSafe ha
  · simp [limitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [limitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [limitLog,quiet,rwEvent,row,atSP,calls]

theorem safeFork (ha : admitted e m a) (_he : Entry m a) : Safe e a (forkLog e a) := by
  apply localSafe ha
  · simp [forkLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [forkLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [forkLog,quiet,rwEvent,row,atSP,calls]

theorem safeRate (ha : admitted e m a) (_he : Entry m a) : Safe e a (rateLog e a) := by
  apply localSafe ha
  · simp [rateLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [rateLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [rateLog,quiet,rwEvent,row,atSP,calls]

theorem safeEnter (ha : admitted e m a) (he : Entry m a) : Safe e a (enterLog e a) := by
  apply localSafe ha
  · simp [enterLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [enterLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact readPerm (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd
    · exact readPerm (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd
    · exact readPerm (fieldSpan he (off:=16) (by decide)).fit (fieldSpan he (off:=16) (by decide)).rd
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · simp [enterLog,quiet,rwEvent,row,atSP,calls]

theorem safeScan (ha : admitted e m a) (_he : Entry m a) : Safe e a (scanLog e a) := by
  apply localSafe ha
  · simp [scanLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [scanLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [scanLog,quiet,rwEvent,row,atSP,calls]

theorem safeFlag (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (flagLog e a idx) := by
  apply localSafe ha
  · simp [flagLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [flagLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=88) (by decide) (by decide)).fit (itemSpan he hi (off:=88) (by decide) (by decide)).rd
  · simp [flagLog,quiet,rwEvent,row,atSP,calls]

theorem safeDue (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (dueLog e a idx) := by
  apply localSafe ha
  · simp [dueLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [dueLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=120) (by decide) (by decide)).fit (itemSpan he hi (off:=120) (by decide) (by decide)).rd
  · simp [dueLog,quiet,rwEvent,row,atSP,calls]

theorem safeProduct (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (productLog e a idx) := by
  apply localSafe ha
  · simp [productLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [productLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).rd
  · simp [productLog,quiet,rwEvent,row,atSP,calls]

theorem safeForked (ha : admitted e m a) (_he : Entry m a) : Safe e a (forkedLog e a) := by
  apply localSafe ha
  · simp [forkedLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [forkedLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [forkedLog,quiet,rwEvent,row,atSP,calls]

theorem safeOlder (ha : admitted e m a) (_he : Entry m a) : Safe e a (olderLog e a) := by
  apply localSafe ha
  · simp [olderLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [olderLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [olderLog,quiet,rwEvent,row,atSP,calls]

theorem safeExtra (ha : admitted e m a) (_he : Entry m a) : Safe e a (extraLog e a) := by
  apply localSafe ha
  · simp [extraLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [extraLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [extraLog,quiet,rwEvent,row,atSP,calls]

theorem safeBalance (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (balanceLog e a idx) := by
  apply localSafe ha
  · simp [balanceLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [balanceLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (cellSpan he hi).fit (cellSpan he hi).rd
  · simp [balanceLog,quiet,rwEvent,row,atSP,calls]

theorem safeClip (ha : admitted e m a) (_he : Entry m a) : Safe e a (clipLog e a) := by
  apply localSafe ha
  · simp [clipLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [clipLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [clipLog,quiet,rwEvent,row,atSP,calls]

theorem safeWrite (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (writeLog e a idx) := by
  apply localSafe ha
  · simp [writeLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [writeLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (cellSpan he hi).fit (cellSpan he hi).wr
  · simp [writeLog,quiet,rwEvent,row,atSP,calls]

theorem safeAdvance (ha : admitted e m a) (_he : Entry m a) : Safe e a (advanceLog e a) := by
  apply localSafe ha
  · simp [advanceLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [advanceLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [advanceLog,quiet,rwEvent,row,atSP,calls]

theorem safeDone (ha : admitted e m a) (he : Entry m a) : Safe e a (doneLog e a) := by
  apply localSafe ha
  · simp [doneLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [doneLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [doneLog,quiet,rwEvent,row,atSP,calls]

theorem safeInvalid (ha : admitted e m a) (he : Entry m a) : Safe e a (invalidLog e a) := by
  apply localSafe ha
  · simp [invalidLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [invalidLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [invalidLog,quiet,rwEvent,row,atSP,calls]

theorem safeShort (ha : admitted e m a) (_he : Entry m a) : Safe e a (shortLog e a) := by
  apply localSafe ha
  · simp [shortLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [shortLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [shortLog,quiet,rwEvent,row,atSP,calls]

theorem safeCommit (ha : admitted e m a) (_he : Entry m a) : Safe e a (commitLog e a) := by
  apply localSafe ha
  · simp [commitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [commitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [commitLog,quiet,rwEvent,row,atSP,calls]

theorem safeStoreSum (ha : admitted e m a) (_he : Entry m a) : Safe e a (storesumLog e a) := by
  apply localSafe ha
  · simp [storesumLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [storesumLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [storesumLog,quiet,rwEvent,row,atSP,calls]

theorem safeBump0 (ha : admitted e m a) (_he : Entry m a) : Safe e a (bump0Log e a) := by
  apply localSafe ha
  · simp [bump0Log,bumpLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [bump0Log,bumpLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [bump0Log,bumpLog,quiet,rwEvent,row,atSP,calls]

theorem safeRecent1 (ha : admitted e m a) (he : Entry m a) (hi : idx+4 ≤ window a.preset) : Safe e a (recent1Log e a idx) := by
  apply localSafe ha
  · simp [recent1Log,recentLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [recent1Log,recentLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (slashSpan he (i:=idx+1) (by omega)).fit (slashSpan he (i:=idx+1) (by omega)).rd
  · simp [recent1Log,recentLog,quiet,rwEvent,row,atSP,calls]

theorem safeRecent2 (ha : admitted e m a) (he : Entry m a) (hi : idx+4 ≤ window a.preset) : Safe e a (recent2Log e a idx) := by
  apply localSafe ha
  · simp [recent2Log,recentLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [recent2Log,recentLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (slashSpan he (i:=idx+2) (by omega)).fit (slashSpan he (i:=idx+2) (by omega)).rd
  · simp [recent2Log,recentLog,quiet,rwEvent,row,atSP,calls]

theorem safeRecent3 (ha : admitted e m a) (he : Entry m a) (hi : idx+4 ≤ window a.preset) : Safe e a (recent3Log e a idx) := by
  apply localSafe ha
  · simp [recent3Log,recentLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [recent3Log,recentLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (slashSpan he (i:=idx+3) (by omega)).fit (slashSpan he (i:=idx+3) (by omega)).rd
  · simp [recent3Log,recentLog,quiet,rwEvent,row,atSP,calls]


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    Safe e a (blockLog e a x) := by
  cases x with
  | scratch => exact safeScratch ha he
  | «init» => exact safeInit ha he
  | test => exact safeTest ha he
  | activation idx => exact safeActivation ha he ok
  | «exit» idx => exact safeExit ha he ok
  | «sum» idx => exact safeSum ha he ok
  | «next» => exact safeNext ha he
  | «floor» => exact safeFloor ha he
  | «raise» => exact safeRaise ha he
  | «setup» => exact safeSetup ha he
  | «recent» idx => exact safeRecent ha he ok
  | «bump» => exact safeBump ha he
  | «multiply» => exact safeMultiply ha he
  | «cap» => exact safeCap ha he
  | «limit» => exact safeLimit ha he
  | «fork» => exact safeFork ha he
  | «rate» => exact safeRate ha he
  | «enter» => exact safeEnter ha he
  | «scan» => exact safeScan ha he
  | «flag» idx => exact safeFlag ha he ok
  | «due» idx => exact safeDue ha he ok
  | «product» idx => exact safeProduct ha he ok
  | «forked» => exact safeForked ha he
  | «older» => exact safeOlder ha he
  | «extra» => exact safeExtra ha he
  | «balance» idx => exact safeBalance ha he ok
  | «clip» => exact safeClip ha he
  | «write» idx => exact safeWrite ha he ok
  | «advance» => exact safeAdvance ha he
  | done => exact safeDone ha he
  | invalid => exact safeInvalid ha he
  | short => exact safeShort ha he
  | «commit» => exact safeCommit ha he
  | «storeSum» => exact safeStoreSum ha he
  | «bump0» => exact safeBump0 ha he
  | «recent1» idx => exact safeRecent1 ha he ok
  | «recent2» idx => exact safeRecent2 ha he ok
  | «recent3» idx => exact safeRecent3 ha he ok

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    Safe e a (eventsLog e a path) := by
  induction path with
  | nil => apply localSafe ha <;> simp [eventsLog,calls]
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).join (ih rest)

end Lantern.Proofs.RISCV64.ProcessSlashings

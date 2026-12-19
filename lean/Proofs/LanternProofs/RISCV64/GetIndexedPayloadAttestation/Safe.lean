import LanternProofs.PayloadIndexSchedule
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}
abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.cpu.reg 2-x.sp).toNat ≤ 0
  names : ∀ c ∈ calls e l, c ∈ ([] : List String)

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
    (names : ∀ c ∈ calls e l, c ∈ ([] : List String)) : Safe e a l := by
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



theorem safeRoom (ha : admitted e m a) (he : Entry m a) : Safe e a (roomLog e a) := by
  apply localSafe ha
  · simp [roomLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [roomLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (headerSpan he).fit (headerSpan he).rd
  · simp [roomLog,quiet,rwEvent,row,atSP,calls]

theorem safeFork (ha : admitted e m a) (he : Entry m a) : Safe e a (forkLog e a) := by
  apply localSafe ha
  · simp [forkLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [forkLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm (payloadSpan he (i:=4) (by decide)).fit (payloadSpan he (i:=4) (by decide)).rd
    · exact readPerm (currentSpan he).fit (currentSpan he).rd
    · exact readPerm (forkSpan he).fit (forkSpan he).rd
  · simp [forkLog,quiet,rwEvent,row,atSP,calls]

theorem safeWindow (ha : admitted e m a) (_he : Entry m a) : Safe e a (windowLog e a) := by
  apply localSafe ha
  · simp [windowLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [windowLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [windowLog,quiet,rwEvent,row,atSP,calls]

theorem safeSetup (ha : admitted e m a) (_he : Entry m a) : Safe e a (setupLog e a) := by
  apply localSafe ha
  · simp [setupLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [setupLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [setupLog,quiet,rwEvent,row,atSP,calls]

theorem safeLoad (ha : admitted e m a) (he : Entry m a) (hj : j < groups a.preset) : Safe e a (loadLog e a j) := by
  apply localSafe ha
  · simp [loadLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [loadLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (maskSpan he hj).fit (maskSpan he hj).rd
  · simp [loadLog,quiet,rwEvent,row,atSP,calls]

theorem safeTest (ha : admitted e m a) (_he : Entry m a) : Safe e a (testLog e a j k) := by
  apply localSafe ha
  · simp [testLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [testLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [testLog,quiet,rwEvent,row,atSP,calls]

theorem safeAppend (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hj : j < groups a.preset) (hk : k < bits a.preset) (yes : chosen a (pos a j k) = true) : Safe e a (appendLog e a j k) := by
  apply localSafe ha
  · simp [appendLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [appendLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (seatSpan he hit (posLt hj hk)).fit (seatSpan he hit (posLt hj hk)).rd
    · exact writePerm (cellSpan he en hit (posLt hj hk) yes).fit (cellSpan he en hit (posLt hj hk) yes).wr
  · simp [appendLog,quiet,rwEvent,row,atSP,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a j k) := by
  apply localSafe ha
  · simp [nextLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [nextLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,quiet,rwEvent,row,atSP,calls]

theorem safeBump (ha : admitted e m a) (_he : Entry m a) : Safe e a (bumpLog e a j) := by
  apply localSafe ha
  · simp [bumpLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [bumpLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [bumpLog,quiet,rwEvent,row,atSP,calls]

theorem safeHeader (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) : Safe e a (headerLog e a) := by
  apply localSafe ha
  · simp [headerLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [headerLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (fixedSpan he en hit (off:=8) (by decide)).fit (fixedSpan he en hit (off:=8) (by decide)).wr
  · simp [headerLog,quiet,rwEvent,row,atSP,calls]

theorem safeLength (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) : Safe e a (lengthLog e a) := by
  apply localSafe ha
  · simp [lengthLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [lengthLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (fixedSpan he en hit (off:=16) (by decide)).fit (fixedSpan he en hit (off:=16) (by decide)).wr
  · simp [lengthLog,quiet,rwEvent,row,atSP,calls]

theorem safeFirst (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hi : idx < 6) : Safe e a (firstLog e a idx) := by
  apply localSafe ha
  · simp [firstLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [firstLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact readPerm (payloadSpan he (i:=(3 * idx)) (by omega)).fit (payloadSpan he (i:=(3 * idx)) (by omega)).rd
    · exact readPerm (payloadSpan he (i:=(3 * idx+1)) (by omega)).fit (payloadSpan he (i:=(3 * idx+1)) (by omega)).rd
    · exact readPerm (payloadSpan he (i:=(3 * idx+2)) (by omega)).fit (payloadSpan he (i:=(3 * idx+2)) (by omega)).rd
    · exact writePerm (destSpan he en hit (i:=(3 * idx)) (by omega)).fit (destSpan he en hit (i:=(3 * idx)) (by omega)).wr
  · simp [firstLog,quiet,rwEvent,row,atSP,calls]

theorem safeSecond (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hi : idx < 6) : Safe e a (secondLog e a idx) := by
  apply localSafe ha
  · simp [secondLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [secondLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (destSpan he en hit (i:=(3 * idx+1)) (by omega)).fit (destSpan he en hit (i:=(3 * idx+1)) (by omega)).wr
  · simp [secondLog,quiet,rwEvent,row,atSP,calls]

theorem safeThird (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hi : idx < 6) : Safe e a (thirdLog e a idx) := by
  apply localSafe ha
  · simp [thirdLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [thirdLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (destSpan he en hit (i:=(3 * idx+2)) (by omega)).fit (destSpan he en hit (i:=(3 * idx+2)) (by omega)).wr
  · simp [thirdLog,quiet,rwEvent,row,atSP,calls]

theorem safeRotate (ha : admitted e m a) (_he : Entry m a) : Safe e a (rotateLog e a idx) := by
  apply localSafe ha
  · simp [rotateLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [rotateLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [rotateLog,quiet,rwEvent,row,atSP,calls]

theorem safeTail (ha : admitted e m a) (_he : Entry m a) : Safe e a (tailLog e a) := by
  apply localSafe ha
  · simp [tailLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [tailLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [tailLog,quiet,rwEvent,row,atSP,calls]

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


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    Safe e a (blockLog e a x) := by
  cases x with
  | «room» => exact safeRoom ha he
  | «fork» => exact safeFork ha he
  | «window» => exact safeWindow ha he
  | «setup» => exact safeSetup ha he
  | «load» j => exact safeLoad (j:=j) ha he ok
  | «test» j k => exact safeTest (j:=j) (k:=k) ha he
  | «append» j k => exact safeAppend (j:=j) (k:=k) ha he ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2
  | «next» j k => exact safeNext (j:=j) (k:=k) ha he
  | «bump» j => exact safeBump (j:=j) ha he
  | «header» => exact safeHeader ha he ok.1 ok.2
  | «length» => exact safeLength ha he ok.1 ok.2
  | «first» idx => exact safeFirst (idx:=idx) ha he ok.1 ok.2.1 ok.2.2
  | «second» idx => exact safeSecond (idx:=idx) ha he ok.1 ok.2.1 ok.2.2
  | «third» idx => exact safeThird (idx:=idx) ha he ok.1 ok.2.1 ok.2.2
  | «rotate» idx => exact safeRotate (idx:=idx) ha he
  | «tail» => exact safeTail ha he
  | «short» => exact safeShort ha he
  | «invalid» => exact safeInvalid ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    Safe e a (eventsLog e a path) := by
  induction path with
  | nil => apply localSafe ha <;> simp [eventsLog,calls]
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).join (ih rest)

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

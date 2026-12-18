import LanternProofs.OnTickCalc
import LanternProofs.RISCV64.OnTick.Route
noncomputable section
namespace Lantern.Proofs.RISCV64.OnTick

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.OnTick
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.OnTick

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then writable a q else readable a q ∨ writable a q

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

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → readable a q) :
    Permitted e a ⟨false,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))



theorem writePerm (fit : Fits p 8) (dest : ∀ q, Within p 8 q → writable a q) :
    Permitted e a ⟨true,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj))



theorem safeStart (ha : admitted e m a) (he : Entry m a) : Safe e a (startLog e a) := by
  apply localSafe ha
  · simp [startLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [startLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact readPerm (fit he (i:=53) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact readPerm (fit he (i:=2) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact readPerm (fit he (i:=1) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact readPerm (fit he (i:=52) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · simp [startLog,quiet,rwEvent,row,atSP,calls]

theorem safeBefore (ha : admitted e m a) (_he : Entry m a) : Safe e a (beforeLog e a) := by
  apply localSafe ha
  · simp [beforeLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [beforeLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [beforeLog,quiet,rwEvent,row,atSP,calls]

theorem safeDivide (ha : admitted e m a) (he : Entry m a) : Safe e a (divideLog e a) := by
  apply localSafe ha
  · simp [divideLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [divideLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact writePerm (fit he (i:=0) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact writePerm (fit he (i:=1) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · simp [divideLog,quiet,rwEvent,row,atSP,calls]

theorem safeClear (ha : admitted e m a) (he : Entry m a) : Safe e a (clearLog e a) := by
  apply localSafe ha
  · simp [clearLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [clearLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact writePerm (fit he (i:=23) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact writePerm (fit he (i:=24) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact writePerm (fit he (i:=25) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact writePerm (fit he (i:=26) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · simp [clearLog,quiet,rwEvent,row,atSP,calls]

theorem safeJust (ha : admitted e m a) (he : Entry m a) : Safe e a (justLog e a) := by
  apply localSafe ha
  · simp [justLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [justLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fit he (i:=3) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact readPerm (fit he (i:=13) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · simp [justLog,quiet,rwEvent,row,atSP,calls]

theorem safeJustCopy (ha : admitted e m a) (he : Entry m a) : Safe e a (justcopyLog e a) := by
  apply localSafe ha
  · simp [justcopyLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [justcopyLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact writePerm (fit he (i:=3) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=14) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=4) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=15) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=5) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=16) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=6) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=17) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=7) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · simp [justcopyLog,quiet,rwEvent,row,atSP,calls]

theorem safeFinal (ha : admitted e m a) (he : Entry m a) : Safe e a (finalLog e a) := by
  apply localSafe ha
  · simp [finalLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [finalLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fit he (i:=8) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact readPerm (fit he (i:=18) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · simp [finalLog,quiet,rwEvent,row,atSP,calls]

theorem safeFinalCopy (ha : admitted e m a) (he : Entry m a) : Safe e a (finalcopyLog e a) := by
  apply localSafe ha
  · simp [finalcopyLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [finalcopyLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact writePerm (fit he (i:=8) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=19) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=9) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=20) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=10) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=21) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=11) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=22) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=12) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · simp [finalcopyLog,quiet,rwEvent,row,atSP,calls]

theorem safeGood (ha : admitted e m a) (_he : Entry m a) : Safe e a (goodLog e a) := by
  apply localSafe ha
  · simp [goodLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [goodLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [goodLog,quiet,rwEvent,row,atSP,calls]

theorem safeBad (ha : admitted e m a) (he : Entry m a) : Safe e a (badLog e a) := by
  apply localSafe ha
  · simp [badLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [badLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (fit he (i:=0) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · simp [badLog,quiet,rwEvent,row,atSP,calls]

theorem safeNil (e : Env) (a : Args) : Safe e a [] := by
  constructor <;> simp [dataBytes,calls]

theorem safePullJ (ha : admitted e m a) (he : Entry m a) (w : Words) :
    Safe e a (pullJLog e a w) := by
  apply Safe.join (safeJust ha he)
  split
  · exact safeNil e a
  · exact safeJustCopy ha he

theorem safePullF (ha : admitted e m a) (he : Entry m a) (w : Words) :
    Safe e a (pullFLog e a w) := by
  apply Safe.join (safeFinal ha he)
  split
  · exact safeNil e a
  · exact safeFinalCopy ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (w : Words) :
    Safe e a (routeLog e a w) := by
  unfold routeLog
  apply Safe.join (safeStart ha he)
  split
  · exact safeBad ha he
  apply Safe.join (safeBefore ha he)
  split
  · exact safeBad ha he
  apply Safe.join _ (safeGood ha he)
  apply Safe.join (safeDivide ha he)
  split
  · exact safeNil e a
  apply Safe.join (safeClear ha he)
  split
  · exact Safe.join (safePullJ ha he _) (safePullF ha he _)
  · exact safeNil e a

theorem routeBound (e : Env) (a : Args) (w : Words) : (routeLog e a w).length < 64 := by
  have cj : ∀ x, (pullJLog e a x).length ≤ 13 := by
    intro x; unfold pullJLog; split <;> simp [justLog,justcopyLog]
  have cf : ∀ x, (pullFLog e a x).length ≤ 13 := by
    intro x; unfold pullFLog; split <;> simp [finalLog,finalcopyLog]
  have := cj (reset (timed w))
  have boundF := cf (raised (reset (timed w)) 3)
  unfold routeLog
  (repeat' split) <;>
    simp only [List.length_append,startLog,beforeLog,divideLog,clearLog,justLog,justcopyLog,finalLog,finalcopyLog,goodLog,badLog,List.length_cons,List.length_nil] <;> omega

end Lantern.Proofs.RISCV64.OnTick

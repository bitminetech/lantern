import LanternProofs.ARM64.SeenSuperset.Bounds

namespace Lantern.ARM64.SeenSuperset

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenSuperset
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}


def rb (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.state.sp,[⟨false,addr p,1⟩],none⟩

theorem loadOctet (p : Program) (s : State) (dst base : Nat)
    (hc : s.mem.canRead (get s base + get s 10) 1 = true) :
    p.evalInst (.ldr .W32 .B8 false (r dst) (.RegOffset (r base) (r 10) .UXTX 0)) s =
      (put s dst ((s.mem.read8 (get s base + get s 10)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + s.readReg64 (.gpr 10#5)) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg,extendVal]
  <;> rfl

theorem clearStep (p : Program) (s : State) :
    p.evalInst (.logicalShift .W32 .BIC (r 13) (r 13) (r 12) .LSL 0) s =
      (put s 13 (((get s 13).setWidth 32 &&& ~~~((get s 12).setWidth 32)).zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift32,evalLogical,State.readReg,State.writeReg]
  <;> rfl

theorem clearByte (x y : BitVec 8) :
    (((x.setWidth 64).setWidth 32 &&& ~~~((y.setWidth 64).setWidth 32)).zeroExtend 64) =
    (x &&& ~~~y).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases h : k < 8
  · simp [h,show k < 32 by omega,hk]
  · simp [h,BitVec.getLsbD_of_ge x k (by omega : 8 ≤ k)]

def checkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i j : Nat) :=
  [quiet e 42,rb e 43 (row m a i+64+j),rb e 44 (a.bits+j),quiet e 45,quiet e 46]

theorem checkByte (he : Entry m a) (ha : admitted e m a) (hi : i < count m a)
    (hm : Matches m a i) (hj : j < span a) {s42 : State} (b : ByteRow e m a i j s42 42) :
    ∃ u, Row e m a i u (if missing m a i j = 0 then 47 else 49) ∧
      get u 9 = addr (span a) ∧ get u 10 = addr j ∧ Path e s42 u (checkLog e m a i j) := by
  have H42 := b.atPC
  let s43 := (put s42 11 (addr (row m a i+64))).advancePC
  have f42 : Fragment e s42 s43 (quiet e 42) := by
    apply one (op := immOp .ADD 11 7 64) ha.1 (op _ ⟨42,by decide⟩) H42.code H42.run H42.pc rfl rfl
    · rw [stepPtr,b.ptr];unfold s43 addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩
  have H43 : At e a s43 43 := H42.putNext _ _ (by decide)
  have loc43 : get s43 11 + get s43 10 = addr (row m a i+64+j) := by
    simp (config := {decide := true}) only [s43,getNext,getPutSame,getPutOther,b.bits,b.num]
    exact (BitVec.ofNat_add ..).symm
  let s44 := (put s43 12 ((prior m a i j).zeroExtend 64)).advancePC
  have f43 : Fragment e s43 s44 (rb e 43 (row m a i+64+j)) := by
    apply one (op := .ldr .W32 .B8 false (r 12) (.RegOffset (r 11) (r 10) .UXTX 0)) ha.1 (op _ ⟨43,by decide⟩) H43.code H43.run H43.pc rfl rfl
    · rw [loadOctet _ _ _ _ (by rw [loc43];exact H43.read _ (he.priorByte hi hm hj)),loc43]
      change (put s43 12 ((s42.mem.read8 _).zeroExtend 64)).advancePC = _
      rw [b.mem];rfl
    · refine Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,?_,rfl⟩
      apply congrArg (fun p => [DataAccess.mk false p 1])
      simp [evalAddrMode,extendVal,State.readReg]
      exact loc43
  have H44 : At e a s44 44 := H43.putNext _ _ (by decide)
  have loc44 : get s44 3 + get s44 10 = addr (a.bits+j) := by
    simp (config := {decide := true}) only [s43,s44,getNext,getPutSame,getPutOther,b.bits,b.num]
    exact (BitVec.ofNat_add ..).symm
  let s45 := (put s44 13 ((query m a j).zeroExtend 64)).advancePC
  have f44 : Fragment e s44 s45 (rb e 44 (a.bits+j)) := by
    apply one (op := .ldr .W32 .B8 false (r 13) (.RegOffset (r 3) (r 10) .UXTX 0)) ha.1 (op _ ⟨44,by decide⟩) H44.code H44.run H44.pc rfl rfl
    · rw [loadOctet _ _ _ _ (by rw [loc44];exact H44.read _ (he.bitsByte hj)),loc44]
      change (put s44 13 ((s42.mem.read8 _).zeroExtend 64)).advancePC = _
      rw [b.mem];rfl
    · refine Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,?_,rfl⟩
      apply congrArg (fun p => [DataAccess.mk false p 1])
      simp [evalAddrMode,extendVal,State.readReg]
      exact loc44
  have H45 : At e a s45 45 := H44.putNext _ _ (by decide)
  let s46 := (put s45 13 ((missing m a i j).zeroExtend 64)).advancePC
  have f45 : Fragment e s45 s46 (quiet e 45) := by
    apply one (op := .logicalShift .W32 .BIC (r 13) (r 13) (r 12) .LSL 0) ha.1 (op _ ⟨45,by decide⟩) H45.code H45.run H45.pc rfl rfl
    · rw [clearStep]
      simp (config := {decide := true}) only [s46,s45,s44,getNext,getPutSame,getPutOther,clearByte,missing]
    · exact Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩
  have H46 : At e a s46 46 := H45.putNext _ _ (by decide)

  let idx := if missing m a i j = 0 then 47 else 49
  let u := s46.setPC (pcAt e idx)
  have f46 : Fragment e s46 u (quiet e 46) := by
    apply one (op := .cbz .W32 true (r 13) 12) ha.1 (op _ ⟨46,by decide⟩) H46.code H46.run H46.pc rfl rfl
    · have eq : (get s46 13).setWidth 32 = (missing m a i j).setWidth 32 := by
        simp (config := {decide := true}) [s46,getNext,getPutSame]
      change (if !((get s46 13).setWidth 32 == 0) then s46.setPC (s46.pc+12) else s46.advancePC) = _
      rw [eq]
      have hz : ∀ x : BitVec 8, (x.setWidth 32 == 0) = decide (x = 0) := by decide
      rw [hz];unfold u idx
      by_cases h : missing m a i j = 0 <;> simp only [h,decide_true,decide_false,Bool.not_true,Bool.not_false,↓reduceIte]
      · exact congrArg s46.setPC (advancePcAt H46.pc)
      · exact congrArg s46.setPC (pcForward H46.pc 12 (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩
  refine ⟨u,⟨H46.jump idx,b.mem,?_,?_,?_,?_,?_,?_⟩,?_,?_,fun _ _ walk => f42 _ _ (f43 _ _ (f44 _ _ (f45 _ _ (f46 _ _ walk))))⟩
  all_goals simp (config := {decide := true}) only [u,s46,s45,s44,s43,regPC,getNext,getPutOther,
    b.ptr,b.rem,b.sel,b.root,b.bits,b.out,b.lim,b.num]

end Lantern.ARM64.SeenSuperset

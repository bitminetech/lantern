import LanternProofs.ARM64.BeaconStateCopy.Protected

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}


theorem singleWord (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+8 ≤ len) (h : Ready e m a 56 s)
    (rs : get s 10 = addr (src+idx)) (rd : get s 11 = addr (dst+idx)) :
    ∃ t, Ready e m a 58 t ∧ Prefix e s t [(224,.read (src+idx)),(228,.write (dst+idx))] ∧
      Moved s.mem.read8 t.mem.read8 (src+idx) (dst+idx) 8 ∧
      ∀ j, j < 31 → j ≠ 13 → get t j = get s j := by
  have g := source (p:=src+idx) (n:=8) v he (by omega) (by omega)
  have d := dest (p:=dst+idx) (n:=8) v he (by omega) (by omega)
  have st : Stable m a s.mem.read8 := h.outside
  obtain ⟨u,hu,p1,v1,k1,m1⟩ := readAtSpan ha he h (by decide) 13 10 0 (by decide) rfl g
    (by rw [rs];exact BitVec.add_zero _) _ (st.read he g.fits g.inside).symm
  obtain ⟨t,ht,p2,k2,w⟩ := writeAt ha hu (by decide) 13 11 0 rfl d
    (by rw [k1 _ (by decide) (by decide),rd];exact BitVec.add_zero _) _ (SaturatingSub.u64At_lt ..) v1
  rw [m1] at w
  exact ⟨t,ht,p1.join p2,⟨Lantern.Proofs.StoreCopy.readLE_inj _ _ _ _ 8 w.value,w.frame⟩,
    fun j hj hn => (k2 j).trans (k1 j hj hn)⟩

abbrev getOne : Instr := .ldr .W32 .B8 false (r 13) (.Offset (r 10) 0)
abbrev putOne : Instr := .str .B8 (r 13) (.Offset (r 11) 0)
private theorem ldrb (prog : Program) (s : State)
    (hc : s.mem.canRead (get s 10) 1 = true) :
    prog.evalInst getOne s = (put s 13 ((s.mem.read8 (get s 10)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 10#5)) 1 = true at hc
  have eq (v : BitVec 8) : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    change (((v.setWidth 64).setWidth 32).setWidth 64).toNat = (v.setWidth 64).toNat
    simp only [BitVec.toNat_setWidth]
    omega
  simp only [Program.evalInst,getOne,execInstWithSvc,execLdr,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,Arm64.Memory.readSized,
    r,argReg,show ∀ x : BitVec 64, x + 0 = x from BitVec.add_zero,hc,Bool.not_true,Bool.false_eq_true,ite_false]
  change (put s 13 (((s.mem.read8 (get s 10)).zeroExtend 64).truncate 32 |>.zeroExtend 64)).advancePC = _
  rw [eq]

private theorem strb (p : Program) (s : State) (hc : s.mem.canWrite (get s 11) 1 = true) :
    p.evalInst putOne s =
      (s.setMem (s.mem.write8 (get s 11) ((get s 13).setWidth 8))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 11#5)) 1 = true at hc
  simp [Program.evalInst,putOne,r,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc] <;> rfl

theorem tinyMove (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+1 ≤ len) (h : Ready e m a 64 s)
    (rs : get s 10 = addr (src+idx)) (rd : get s 11 = addr (dst+idx)) :
    ∃ t, Ready e m a 66 t ∧ Prefix e s t [(256,.byte false (src+idx)),(260,.byte true (dst+idx))] ∧
      Moved s.mem.read8 t.mem.read8 (src+idx) (dst+idx) 1 ∧
      ∀ j, j < 31 → j ≠ 13 → get t j = get s j := by
  have g := source (p:=src+idx) (n:=1) v he (by omega) (by omega)
  have d := dest (p:=dst+idx) (n:=1) v he (by omega) (by omega)
  have can : s.mem.canRead (get s 10) 1 = true := by
    rw [rs];exact h.read _ (g.inside _ (byteIn g.fits (i:=0) (by decide)))
  obtain ⟨u,hu,p1,v1,k1,m1⟩ := register ha h (by decide)
    (show (ops e a)[64]! = getOne from rfl) rfl rfl 13 (by decide)
    ((s.mem.read8 (addr (src+idx))).zeroExtend 64) (by rw [ldrb _ _ can,rs])
    (.byte false (src+idx)) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,by
      change [DataAccess.mk false (get s 10 + 0#64) 1] = [DataAccess.mk false _ 1]
      rw [BitVec.add_zero,rs],rfl⟩)
  have ptr := (k1 11 (by decide) (by decide)).trans rd
  have wr : u.mem.canWrite (get u 11) 1 = true := by
    rw [ptr];exact hu.write _ (d.inside _ (byteIn d.fits (i:=0) (by decide)))
  let b := s.mem.read8 (addr (src+idx))
  let t := (u.setMem (u.mem.write8 (addr (dst+idx)) b)).advancePC
  have trunc : (get u 13).setWidth 8 = b := by rw [v1];simp [BitVec.zeroExtend,b]
  have p2 := one ha hu (by decide) (show (ops e a)[65]! = putOne from rfl) rfl rfl
    (t:=t) (by rw [strb _ _ wr,ptr,trunc]) (.byte true (dst+idx)) (Event.mk.injEq .. |>.mpr
      ⟨hu.pc,hu.sp,by
        change [DataAccess.mk true (get u 11 + 0#64) 1] = [DataAccess.mk true _ 1]
        rw [BitVec.add_zero,ptr],rfl⟩)
  refine ⟨t,hu.changeMem (hu.protectedMem.store8 ha d b),p1.join p2,⟨?_,?_⟩,k1⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    exact read8_write8_eq _ _ _
  · intro q nq
    have ne : q ≠ addr (dst+idx) := by rintro rfl;exact nq (byteIn d.fits (i:=0) (by decide))
    exact (read8_write8_ne u.mem b ne).trans (by rw [m1])

end Lantern.ARM64.BeaconStateCopy

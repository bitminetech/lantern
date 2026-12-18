import LanternProofs.ARM64.ShuffledIndex.Pack

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


variable {x j : Nat} {v : Seed}

abbrev fetchByte : Instr := .ldr .W32 .B8 false (r 9) (.RegOffset (r 10) (r 9) .UXTX 0)

private theorem offset (s : State) :
    evalAddrMode s (.RegOffset (r 10) (r 9) .UXTX 0) = (get s 10 + get s 9, none) := by
  simp [evalAddrMode,extendVal]

theorem loadByte (prog : Program) (s : State)
    (hc : s.mem.canRead (get s 10 + get s 9) 1 = true) :
    prog.evalInst fetchByte s = (put s 9 ((s.mem.read8 (get s 10 + get s 9)).zeroExtend 64)).advancePC := by
  simp only [Program.evalInst,fetchByte,execInstWithSvc,execLdr,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,offset,MemWidth.bytes,Arm64.Memory.readSized,
    hc,Bool.not_true,Bool.false_eq_true,ite_false]
  have eq (v : BitVec 8) : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    change (((v.setWidth 64).setWidth 32).setWidth 64).toNat = (v.setWidth 64).toNat
    simp only [BitVec.toNat_setWidth]
    omega
  change (put s 9 (((s.mem.read8 (get s 10 + get s 9)).zeroExtend 64).truncate 32 |>.zeroExtend 64)).advancePC = _
  rw [eq]

def jbyte (p : Nat) := p%256/8
theorem byteBound (p : Nat) : jbyte p < 32 := by unfold jbyte;omega
def byteLog (e : Env) (p : Nat) :=
  [ev e 49,ev e 50,ev e 51 (rd (low e+136+jbyte p) 1),ev e 52]

theorem bucketByteStep (ha : admitted e m a) (h : Round e m a s 49 x j)
    (hp : p < 2^64) (pos : get s 24 = addr p) (digest : seedAt s.mem.read8 (low e+136) = v) :
    ∃ t, Round e m a t 53 x j ∧ Segment e s t (byteLog e p) ∧
      get t 9 = (v[jbyte p]'(byteBound p)).toBitVec.zeroExtend 64 ∧ get t 10 = addr (p%8) ∧
      get t 21 = get s 21 := by
  obtain ⟨u,hu,p49,x49,r49,m49⟩ := h.write ha (by decide)
    (op := .bitfield .W64 .UBFM (r 9) (r 24) 3 7) rfl rfl rfl 9 (by decide) (addr (jbyte p)) (by
      change (put s 9 ((get s 24 >>> 3) &&& 31#64)).advancePC = _
      rw [pos,byteLocation hp];rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  obtain ⟨w,hw,p50,x50,r50,m50⟩ := hu.write ha (by decide)
    (op := spReg 10 136) rfl rfl rfl 10 (by decide) (addr (low e+136)) (by
      rw [spReg,addSP,hu.sp]
      exact congrArg (fun x => (put u 10 x).advancePC) (BitVec.ofNat_add (low e) 136).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  let q := low e+136+jbyte p
  have loc : get w 10+get w 9 = addr q := by
    rw [x50,r50 9 (by decide) (by decide),x49,← BitVec.ofNat_add]
  have perms : w.mem.canRead (addr q) 1 = true := by
    apply hw.stable.read
    apply And.left (b := e.state.mem.canWrite (addr q) 1 = true)
    apply ha.2.stackPerm
    exact localStack ha (by
      have := byteBound p
      unfold q;rw [Nat.add_assoc]
      exact inside (lowFit ha) (i := 136+jbyte p) (by omega))
  have val : w.mem.read8 (addr q) = (v[jbyte p]'(byteBound p)).toBitVec := by
    rw [m50,m49]
    exact congrArg UInt8.toBitVec (readByte digest (byteBound p))
  obtain ⟨z,hz,p51,x51,r51,_⟩ := hw.write ha (by decide) (op := fetchByte) rfl rfl rfl 9 (by decide)
    ((v[jbyte p]'(byteBound p)).toBitVec.zeroExtend 64) (by rw [loadByte _ _ (loc.symm ▸ perms),loc,val])
    (rd q 1) (by
      change Event.mk w.pc w.sp [⟨false,(evalAddrMode w (.RegOffset (r 10) (r 9) .UXTX 0)).1,1⟩] none = _
      rw [offset];simp only [loc,hw.pc,hw.sp];rfl)
  obtain ⟨t,ht,p52,x52,r52,_⟩ := hz.write ha (by decide)
    (op := .logicalImm .W64 .AND (r 10) (r 24) 7) rfl rfl rfl 10 (by decide) (addr (p%8)) (by
      change (put z 10 (get z 24 &&& 7#64)).advancePC = _
      rw [r51 24 (by decide) (by decide),r50 24 (by decide) (by decide),r49 24 (by decide) (by decide),
        pos,bitLocation hp])
    [] (Event.mk.injEq .. |>.mpr ⟨hz.pc,hz.sp,rfl,rfl⟩)
  refine ⟨_,ht,((p49.join p50).join p51).join p52,(r52 9 (by decide) (by decide)).trans x51,x52,?_⟩
  rw [r52 _ (by decide) (by decide),r51 _ (by decide) (by decide),r50 _ (by decide) (by decide),
    r49 _ (by decide) (by decide)]

end Lantern.ARM64.ShuffledIndex

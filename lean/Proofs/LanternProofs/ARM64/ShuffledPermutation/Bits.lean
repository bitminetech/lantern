import LanternProofs.ARM64.ShuffledPermutation.Bucket

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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



open EthLib.Consensus.Shuffle
variable {x y j : Nat} {v : Seed}
def jbyte (p : Nat) := p%256/8
theorem byteBound (p : Nat) : jbyte p < 32 := by unfold jbyte;omega
abbrev lsr : Instr := .dataProc2 .W32 .LSRV (r 13) (r 13) (r 12)
abbrev tst : Instr := .logicalImm .W32 .ANDS .xzr (r 13) 0x100000001
abbrev select : Instr := .condSelect .W64 .CSEL (r 10) (r 11) (r 10) .NE
def flags (q : BitVec 64) : PState :=
  let val := (((q.truncate 32).zeroExtend 64) &&& 0x100000001#64).truncate 32
  {n := val.msb,z := val == 0#32,c := false,v := false}

theorem shiftByte (prog : Program) (s : State) (p : Nat) (b : UInt8)
    (vb : get s 13 = b.toBitVec.zeroExtend 64) (vp : get s 12 = addr (p%8)) :
    prog.evalInst lsr s =
      (put s 13 ((b.toBitVec.zeroExtend 32 >>> (p%8)).zeroExtend 64)).advancePC := by
  have shift : prog.evalInst lsr s = (put s 13 ((shift32 ((get s 13).truncate 32)
      .LSR ((get s 12).truncate 32).toNat).zeroExtend 64)).advancePC := by
    simp [Program.evalInst,lsr,execInstWithSvc,State.readReg,State.writeReg,State.readReg32,State.writeReg32,
      BitVec.truncate,BitVec.zeroExtend,shift32]
    apply congrArg (fun v => (put s 13 v).advancePC)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight]
    have small : ((get s 13).toNat % 2^32) >>> ((get s 12).toNat % 32) < 2^32 :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.mod_lt _ (by decide))
    change (((((get s 13).toNat % 2^32) % 2^64) >>> ((get s 12).toNat % 32)) % 2^32) % 2^64 =
      (((get s 13).toNat % 2^32) % 2^64) >>> ((get s 12).toNat % 32)
    rw [Nat.mod_eq_of_lt (by omega : (get s 13).toNat % 2^32 < 2^64),Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2^32 < 2^64))]
  rw [shift,vb,vp,shift32]
  have count : ((addr (p%8)).truncate 32).toNat % 32 = p%8 := by
    simp only [BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  rw [count]
  have val : (b.toBitVec.zeroExtend 64).truncate 32 = b.toBitVec.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate,BitVec.zeroExtend,BitVec.toNat_setWidth];omega
  rw [val]

theorem flagByte (prog : Program) (s : State) :
    prog.evalInst tst s = (s.setPState (flags (get s 13))).advancePC := by
  rfl

theorem matchBit (b : UInt8) (p : Nat) :
    ConditionHolds .NE (flags ((b.toBitVec.zeroExtend 32 >>> (p%8)).zeroExtend 64)) =
      ((b >>> (p%8).toUInt8 &&& 1) == 1) := by
  have z (b : UInt8) (k : Fin 8) :
      ConditionHolds .NE (flags ((b.toBitVec.zeroExtend 32 >>> k.val).zeroExtend 64)) =
        ((b >>> k.val.toUInt8 &&& 1) == 1) := by
    decide +revert
  exact z b ⟨p%8,by omega⟩

theorem update (ha : admitted e m a) (h : Round e m a s 81 n j) (vx : get s 10 = addr x)
    (val : get s 13 = (v[jbyte p]'(byteBound p)).toBitVec.zeroExtend 64)
    (bit : get s 12 = addr (p%8)) (other : get s 11 = addr y) :
    ∃ t, Round e m a t 84 n j ∧
      Segment e s t [ev e 81,ev e 82,ev e 83] ∧ get t 10 = addr (if bitAt v p then y else x) ∧
      get t 9 = get s 9 ∧ get t 25 = get s 25 ∧ t.mem = s.mem := by
  let byte := v[jbyte p]'(byteBound p)
  let a9 : BitVec 64 := (byte.toBitVec.zeroExtend 32 >>> (p%8)).zeroExtend 64
  obtain ⟨u,hu,p53,x53,r53,m53⟩ := h.write ha (by decide) (op := lsr) rfl rfl rfl 13 (by decide)
    a9 (shiftByte _ _ p byte val bit) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let w := (u.setPState (flags a9)).advancePC
  have ready : Ready e 83 w := ⟨forward (s := u.setPState (flags a9)) hu.pc,
    hu.running,hu.sp,hu.fp,hu.saved,hu.stable⟩
  have cpu : e.prog.evalInst tst u = w := by rw [flagByte,x53]
  have p54 := one ha hu.toReady (by decide) (op := tst) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  have flag : ConditionHolds .NE w.pstate = bitAt v p := matchBit byte p
  have alt : get w 11 = addr y := (r53 _ (by decide) (by decide)).trans other
  obtain ⟨t,ht,p55,x55,r55,m55⟩ := register ha ready (by decide) (op := select) rfl rfl rfl 10 (by decide)
    (addr (if bitAt v p then y else x)) (by
      change (put w 10 (if ConditionHolds .NE w.pstate then get w 11 else get w 10)).advancePC = _
      rw [flag,alt,show get w 10 = addr x from (r53 _ (by decide) (by decide)).trans vx]
      split <;> rfl) [] (Event.mk.injEq .. |>.mpr ⟨ready.pc,ready.sp,rfl,rfl⟩)
  have mem : t.mem = u.mem := m55

  have keep (k : Nat) (hk : k = 9 ∨ 19 ≤ k ∧ k ≤ 27) : get t k = get s k :=
    (r55 _ (by omega) (by omega)).trans (r53 _ (by omega) (by omega))
  exact ⟨_,h.carry ht (mem.trans m53) (fun k lo hi _ => keep k (.inr ⟨lo,hi⟩)),
    (p53.join p54).join p55,x55,keep _ (by decide),keep _ (by decide),mem.trans m53⟩

end Lantern.ARM64.ShuffledPermutation

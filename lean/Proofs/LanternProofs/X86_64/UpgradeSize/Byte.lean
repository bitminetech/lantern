import Std.Tactic.BVDecide
import LanternProofs.X86_64.UpgradeSize.Select
namespace Lantern.X86_64.UpgradeSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeSize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem eqQ (x y : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q x y f) = decide (x = y) := by
  simp [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp <;> bv_omega
theorem neB (x y : BitVec 8) (f : Flags) :
    Cc.eval .ne (Flags.sub .b (x.zeroExtend 64) (y.zeroExtend 64) f) = decide (x ≠ y) := by
  simp [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc,Size.mask,BitVec.zeroExtend]
  apply Bool.eq_iff_iff.mpr
  simp
  constructor
  · intro h
    have he := congrArg (BitVec.setWidth 8) h
    have all (v : BitVec 8) : v &&& 255#8 = v := BitVec.and_allOnes
    simp [BitVec.setWidth_and,all] at he
    bv_omega
  · rintro rfl
    simp

theorem readOne (m : Mem) (p : Val) :
    m.readSize .b p = (m.read p).zeroExtend 64 := by simp [Mem.readSize,Mem.readN,BitVec.zeroExtend]

end Lantern.X86_64.UpgradeSize

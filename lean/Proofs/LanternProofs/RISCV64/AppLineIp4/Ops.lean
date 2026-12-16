import LanternProofs.RISCV64.AppLineIp4.Steps

noncomputable section

namespace Lantern.Proofs.RISCV64.AppLineIp4

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 110000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

theorem loadByte {e : Env} {m : Lantern.Reference.Memory} {a : Args} {j : Nat}
    {u : SailMachine} {s : CPU} (h : Ready e j u s) (ha : admitted e m a)
    (rd base : Reg) (p : Nat) (ptr : s.reg base = addr p) (read : Readable a (addr p)) :
    let t := cpuPut (cpuAdvance s 4) rd ((s.mem (addr p)).zeroExtend 64)
    ∃ v, (retireScalar 4 (octet rd base)).run u = .ok true v ∧ ScalarBoard v ∧
      StateAgrees e.canRead v t ∧ SystemRegistersAgree u v ∧ cpuStep s (octet rd base) = t ∧
      accesses s (octet rd base) = [⟨false,addr p,1⟩] := by
  intro t
  have loc : s.reg base + (0#12).signExtend 64 = addr p := (BitVec.add_zero _).trans ptr
  have perm := ha.2.1.readPerm _ read
  have win : RAMWindow (s.reg base + (0#12).signExtend 64) 1 := loc.symm ▸ ha.1.readableRAM _ perm
  have allowed : canReadSpan e.canRead (s.reg base + (0#12).signExtend 64) 1 = true := by
    rw [loc];simp [canReadSpan,perm]
  have run := execute_LOAD1_RAM (setNextPC u (cpuAdvance s 4).pc) s base rd 0 true
    (h.board.of_system (SystemRegistersAgree.setNextPC u _)) (h.agree.regs.next _)
    (h.agree.ram.of_mem_eq rfl) win allowed
  obtain ⟨v,rt,bd,ag,sys⟩ := retireGpr h.agree h.board 4 (octet rd base) rd _ run
  have val : s.mem (s.reg base + (0#12).signExtend 64) = s.mem (addr p) := by
    rw [loc]
  refine ⟨v,rt,bd,?_,sys,?_,congrArg (fun q => [DataAccess.mk false q 1]) loc⟩
  · unfold t;rw [← val];exact ag
  · unfold t;rw [← val];rfl
theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

theorem remainder (v : Nat) : addr v - addr (v/10) * addr 10 = addr (v%10) := by
  rw [← BitVec.ofNat_mul]
  have hv : v = v%10 + v/10*10 := by omega
  exact (congrArg (fun w => addr w - addr (v/10*10)) hv).trans (by unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel])


end Lantern.Proofs.RISCV64.AppLineIp4

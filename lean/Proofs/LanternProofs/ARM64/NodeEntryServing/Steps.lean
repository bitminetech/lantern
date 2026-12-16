import LanternProofs.ARM64.NodeEntryServing.Invoke

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

abbrev cell (e : Env) (a : Args) (k : Nat) := addr (frameBase e a + k)

theorem reachTarget {e a l} (h : Layout e a l) :
    e.base + 28#64 + ((callImm (e.base+28#64) l.target).signExtend 64 <<< 2) = l.target := by
  rw [h.reach];bv_omega

theorem FrameMemory.push {e m a m₀} {mem : Arm64.Memory} (ha : Admit e m a) (hm : FrameMemory e m₀ mem)
    {k : Nat} (hk : k + 8 ≤ 48) (value : Lantern.Reference.Address) :
    FrameMemory e m₀ (mem.write64 (cell e a k) value) :=
  FrameMemory.store (s:={e.state with mem:=mem}) ha hm hk value

theorem savedOther {e m a} (v : Admit e m a) (mem : Arm64.Memory)
    (p q : Nat) (hp : p+8 ≤ 48) (hq : q+8 ≤ 48)
    (sep : p+8 ≤ q ∨ q+8 ≤ p) (x : BitVec 64) :
    (mem.write64 (cell e a p) x).read64 (cell e a q) = mem.read64 (cell e a q) :=
  readBeforeWrite _ _ (slotFits v hp) (slotFits v hq) (by unfold Apart;omega)

theorem savedSelf {e m a} (v : Admit e m a) (mem : Arm64.Memory)
    (p : Nat) (hp : p+8 ≤ 48) (x : BitVec 64) :
    (mem.write64 (cell e a p) x).read64 (cell e a p) = x :=
  readStored _ _ _ (slotFits v hp)


theorem reachTarget2 {e a l} (h : Layout e a l) :
    e.base + 60#64 + ((callImm (e.base+60#64) l.target).signExtend 64 <<< 2) = l.target := by
  rw [h.reach2];bv_omega


theorem loadWord (prog : Program) (s : State) (dst : BitVec 5) (base : Reg) (off : BitVec 64)
    (al : s.spAligned = true) (hc : s.mem.canRead (s.readReg64 base + off) 8 = true) :
    prog.evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset base off)) s =
      (s.writeReg64 (.gpr dst) (s.mem.read64 (s.readReg64 base + off))).advancePC := by
  cases base <;> simp_all [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,State.readReg64]

theorem storeWord (prog : Program) (s : State) (src : BitVec 5) (off : BitVec 64)
    (al : s.spAligned = true) (hc : s.mem.canWrite (s.sp + off) 8 = true) :
    prog.evalInst (.str .X64 (.gpr src) (.Offset .sp off)) s =
      (s.setMem (s.mem.write64 (s.sp+off) (s.readReg64 (.gpr src)))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,State.readReg64,hc,al]

end Lantern.Proofs.ARM64.NodeEntryServing

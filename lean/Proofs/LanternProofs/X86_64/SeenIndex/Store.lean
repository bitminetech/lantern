import LanternProofs.SeenRebuild
import LanternProofs.X86_64.SeenIndex.Math

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

open Lantern.Reference.SeenProbe (WriteIndex holdsIndex)
private theorem trunc_d_of_lt (v : Val) (hlt : v.toNat < 2 ^ 32) : Value.trunc .d v = v := by
  apply BitVec.eq_of_toNat_eq
  unfold Value.trunc Size.mask
  rw [BitVec.toNat_and]
  change v.toNat &&& (2 ^ 32 - 1) = v.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private theorem writeSize_d_unchanged (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 4) (p : Val) (hnw : ¬Within a 4 p) :
    (mem.writeSize .d (addr a) v).read p = mem.read p := by
  change (mem.writeN (addr a) v 4).read p = mem.read p
  exact writeN_read_outside_within mem v 4 a hfit p hnw


theorem indexWrite (m : Mem) (p n : Nat) (hf : Fits p 4) (hn : n < 2^32) :
    WriteIndex m.read p n (m.writeSize .d (addr p) (addr n)).read := by
  refine ⟨(holdsIndex ((addr n).setWidth 32) ?_).trans ?_,writeSize_d_unchanged m p _ hf⟩
  · intro j hj
    have byte : (m.writeSize .d (addr p) (addr n)).read (addr (p+j)) =
        ((addr n >>> (8*j)).setWidth 8) := writeN_read_inside m (addr n) 4 p hf j hj
    rw [byte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.extractLsb',BitVec.toNat_ofNat,
      BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),Nat.mod_eq_of_lt hn]
  · rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),Nat.mod_eq_of_lt hn]

theorem writeCell {s : Cpu} (h : s.ms = none) (n : Nat)
    (value : s.regs.get .r8 = addr n) (bound : n < 2^32) :
    step op118 s =
      (s.writeMem .d (s.regs.get .r11 + s.regs.get .r9 * 4) (addr n)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  have get : s.getReg .d .r8 = addr n := by
    change Value.trunc .d (s.regs.get .r8) = _
    rw [value,trunc_d_of_lt _ (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)];exact bound)]
  simp [X86.step,op118,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,show Scale.s4.toVal = 4 from rfl,
    get] <;> rfl

theorem zeroCell {s : Cpu} (h : s.ms = none) :
    step op22 s =
      (s.writeMem .d (s.regs.get .r11 + s.regs.get .rcx * 4) 0).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op22,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,show Scale.s4.toVal = 4 from rfl] <;> rfl

end Lantern.X86_64.SeenIndex

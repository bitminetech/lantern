import LanternProofs.SeenInsert
import LanternProofs.X86_64.SeenAddKey.Probe

namespace Lantern.X86_64.SeenAddKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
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
theorem storeStep_r10 {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (storeAt .r10 i (.reg .rcx) n) s =
      (s.writeMem .q (s.regs.get .r10 + addr i) (s.regs.get .rcx)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl


theorem storeStep_rdi {s : Cpu} (i n : Nat) (h : s.ms = none) :
    step (storeAt .rdi i (.reg .rax) n) s =
      (s.writeMem .q (s.regs.get .rdi + addr i) (s.regs.get .rax)).setRip (s.rip + addr n) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl



theorem writeCell {s : Cpu} (h : s.ms = none) (n : Nat)
    (value : s.regs.get .rax = addr n) (bound : n < 2^32) :
    step op131 s =
      (s.writeMem .d (s.regs.get .r11 + s.regs.get .r9 * 4) (addr n)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  have get : s.getReg .d .rax = addr n := by
    change Value.trunc .d (s.regs.get .rax) = _
    rw [value,trunc_d_of_lt _ (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)];exact bound)]
  simp [X86.step,op131,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,show Scale.s4.toVal = 4 from rfl,
    get] <;> rfl

end Lantern.X86_64.SeenAddKey

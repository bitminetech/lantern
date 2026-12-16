import LanternProofs.X86_64.SeenFindKey.Prepare

namespace Lantern.X86_64.SeenFindKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
private theorem shortRead {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cpu} {i : Nat} (h : At e s i e.cpu.mem) (v : Val) (p : Nat) (fit : Fits p 4) :
    Value.writeView .d v (s.mem.readSize .d (addr p)) = addr (u32At m p) := by
  have ptr := readN_toNat_eq_readLE e.cpu.mem m p 4 ha.2.2.memory fit (by decide)
  have lt := Lantern.Proofs.X86_64.Helpers.Mem.readLE_lt m p 4
  rw [h.memory]
  apply BitVec.eq_of_toNat_eq
  simp only [Value.writeView,Value.trunc,BitVec.toNat_and]
  change (e.cpu.mem.readN (addr p) 4).toNat &&& (2^32-1) = (addr (readLE m p 4)).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod,ptr,BitVec.toNat_ofNat]
  omega



theorem loadCell (ha : admitted e m a) {s b : Cpu}
    (h : At e s 63 e.cpu.mem) (hb : b = step op63 s) (p : Nat)
    (loc : s.regs.get .r11 + s.regs.get .r9 * 4 = addr p) (fit : Fits p 4) :
    At e b 67 e.cpu.mem ∧ b.regs.get .rax = addr (u32At m p) ∧
      (∀ g, g ≠ .rax → b.regs.get g = s.regs.get g) ∧
      accessOf op63 s = [⟨false,addr p,4⟩] := by
  have eq : step op63 s = (s.setReg .d .rax
      (s.mem.readSize .d (s.regs.get .r11 + s.regs.get .r9 * 4))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,show Scale.s4.toVal = 4 from rfl] <;> rfl
  rw [hb,eq,loc]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,shortRead ha h (s.regs.get .rax) p fit,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
  · rw [← loc];simp [accessOf,dataAccesses,operandAccess,op63,Ea.addr,Ea.offset,show Scale.s4.toVal = 4 from rfl] <;> rfl

theorem testCell (h : At e s 67 e.cpu.mem) (eq : t = step op67 s)
    (hn : n < 2^32) (v : s.regs.get .rax = addr n) :
    At e t 69 e.cpu.mem ∧ t.regs = s.regs ∧ Cc.eval .e t.flags = decide (n = 0) := by
  rw [eq,op67,step_test_reg_reg .d .rax .rax h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  have lt : n < 2^64 := by omega
  have tr : Value.trunc .d (addr n) = addr n := by
    apply BitVec.eq_of_toNat_eq
    change ((addr n) &&& (BitVec.ofNat 64 (2^32-1))).toNat = _
    rw [BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt (by decide : 2^32-1 < 2^64),Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hn]
  apply Bool.eq_iff_iff.mpr
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,tr,v]
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt];rfl

end Lantern.X86_64.SeenFindKey

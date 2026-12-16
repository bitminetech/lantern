import LanternProofs.X86_64.SeenIndex.Tests

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

variable {l : Layout} {T : Index}

open Lantern.Reference.SeenProbe (WriteIndex)

theorem flags14 (h : At e s 14 s.mem) (eq : t = step op14 s)
    (hn : n < 2^64) (v : s.regs.get .rcx = addr n) :
    At e t 17 s.mem ∧ t.regs = s.regs ∧ Cc.eval .e t.flags = decide (n = 0) := by
  rw [eq,op14,step_test_reg_reg .q .rcx .rcx h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  apply Bool.eq_iff_iff.mpr
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,trunc_q,v]
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn];rfl

theorem flags49 (h : At e s 49 s.mem) (eq : t = step op49 s)
    (hn : n < 2^64) (v : s.regs.get .rdx = addr n) :
    At e t 52 s.mem ∧ t.regs = s.regs ∧ Cc.eval .e t.flags = decide (n = 0) := by
  rw [eq,op49,step_test_reg_reg .q .rdx .rdx h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  apply Bool.eq_iff_iff.mpr
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,trunc_q,v]
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn];rfl
theorem store22 (hv : Valid l a) (hi : i < l.slots) (ha : admitted e m a)
    (b : At e s 22 s.mem) (code : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (ptr : s.regs.get .r11 + s.regs.get .rcx * 4 = addr (l.cell i))
    (eq : t = step op22 s) :
    At e t 30 t.mem ∧ bytesLoaded (imageBytes a.preset) e.base t.mem ∧ t.regs = s.regs ∧
    WriteIndex s.mem.read (l.cell i) 0 t.mem.read ∧
    accessOf op22 s = [⟨true,addr (l.cell i),4⟩] := by
  have x := indexWrite s.mem _ 0 (hv.cellFit hi) (by decide)
  rw [eq,zeroCell b.live,ptr]
  refine ⟨⟨b.live,?_,rfl,b.regs,b.direction,b.fp⟩,⟨code.1,fun j => ⟨(code.2 j).1,?_⟩⟩,rfl,x,?_⟩
  · rw [Cpu.setRip_rip,b.pc,BitVec.add_assoc];rfl
  · have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
      unfold Lantern.Proofs.X86_64.Contract.code
      rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset;have := small a.preset;omega)]
      exact j.isLt
    exact (x.frame _ (fun w => ha.2.2.dataApart _ (hv.cellByte hi w) inCode)).trans (code.2 j).2
  · rw [← ptr]
    simp [accessOf,dataAccesses,operandAccess,op22,Ea.addr,Ea.offset,show Scale.s4.toVal = 4 from rfl] <;> rfl

theorem store118 (hv : Valid l a) (hi : i < l.slots) (ha : admitted e m a)
    (b : At e s 118 s.mem) (code : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (ptr : s.regs.get .r11 + s.regs.get .r9 * 4 = addr (l.cell i))
    {v : Nat} (bound : v < 2^32) (value : s.regs.get .r8 = addr (v))
    (eq : t = step op118 s) :
    At e t 122 t.mem ∧ bytesLoaded (imageBytes a.preset) e.base t.mem ∧ t.regs = s.regs ∧
    WriteIndex s.mem.read (l.cell i) (v) t.mem.read ∧
    accessOf op118 s = [⟨true,addr (l.cell i),4⟩] := by
  have x := indexWrite s.mem _ _ (hv.cellFit hi) bound
  rw [eq,writeCell b.live _ value bound,ptr]
  refine ⟨⟨b.live,?_,rfl,b.regs,b.direction,b.fp⟩,⟨code.1,fun j => ⟨(code.2 j).1,?_⟩⟩,rfl,x,?_⟩
  · rw [Cpu.setRip_rip,b.pc,BitVec.add_assoc];rfl
  · have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
      unfold Lantern.Proofs.X86_64.Contract.code
      rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset;have := small a.preset;omega)]
      exact j.isLt
    exact (x.frame _ (fun w => ha.2.2.dataApart _ (hv.cellByte hi w) inCode)).trans (code.2 j).2
  · rw [← ptr]
    simp [accessOf,dataAccesses,operandAccess,op118,Ea.addr,Ea.offset,show Scale.s4.toVal = 4 from rfl] <;> rfl

end Lantern.X86_64.SeenIndex

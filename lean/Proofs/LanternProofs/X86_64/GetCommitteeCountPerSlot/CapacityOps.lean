import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Calculate

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

abbrev shortPC (e : Setup) := if e.pr = .mainnet then 495 else 492

theorem needEq (m : Lantern.Reference.Memory) (a : Args) :
    required m a = 1048576+24+total m a*8 := by unfold required total;rfl

theorem needBound (he : Entry m a) : (addr (required m a)).toNat = required m a := by
  have := countLt he
  rw [needEq,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem roomBound (he : Entry m a) : (addr a.room).toNat = a.room :=
  Nat.mod_eq_of_lt (he.size ▸ GetRandaoMix.u64At_lt m a.scratch)

theorem needScale (m : Lantern.Reference.Memory) (a : Args) :
    addr (total m a) * 8 + 24 + 1048576 = addr (required m a) := by
  rw [needEq]
  rw [show 1048576+24+total m a*8 = total m a*8+24+1048576 by omega,
    addr,addr,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul];rfl

theorem needShift (m : Lantern.Reference.Memory) (a : Args) :
    (addr (total m a) <<< (3 : Nat)) + 24 + 1048576 = addr (required m a) := by
  rw [prod8,Nat.mul_comm 8,addr,BitVec.ofNat_mul]
  exact needScale m a


abbrev pc32 (_e : Setup) := 32
abbrev pc39 (_e : Setup) := 39
theorem exec32 (pr : Preset) (live : s.ms = none) (ht : t = step (i32 pr) s) :
    t.rip = s.rip + addr 7 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ (t.regs.get .r10 = s.mem.readSize .q (s.regs.get .rbx + (if pr = .mainnet then 524592 else 4400))) ∧
    ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  cases pr
  all_goals simp [X86.step,i32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem run32 (ha : Admitted e m a) (h : Ready e (pc32 e) s) (he : Entry m a) (before : Before (stack e.env) m s.mem.read)
    (ptr : s.regs.get .rbx = addr a.state) :
    ∃ t, Ready e (pc39 e) t ∧ Segment e s t [entry e (pc32 e) (i32 e.pr)] [rd (countAddr a) 8] ∧
      t.mem = s.mem ∧ (t.regs.get .r10 = addr (total m a)) ∧ ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  generalize ht : step (i32 e.pr) s = t
  obtain ⟨pc,ok,df,mem,x,r⟩ := exec32 e.pr h.live ht.symm
  have input := countInput he
  have loc : s.regs.get .rbx + (if e.pr = .mainnet then 524592 else 4400) = addr (countAddr a) := by
    rw [ptr]
    unfold countAddr countOffset
    rw [← ha.preset,addr,addr,BitVec.ofNat_add];cases e.pr <;> rfl
  rw [loc,readWord input.fit (input.agree (space ha) before)] at x
  refine ⟨t,?_,single ha h (i32 e.pr) (by unfold pc32;cases e.pr <;> rfl)
    (by unfold pc32;cases e.pr <;> decide) (by cases e.pr <;> decide) ht.symm ?_,mem,x,r⟩
  · rw [show pc39 e = pc32 e + 7 by unfold pc39 pc32;cases e.pr <;> rfl]
    exact h.change pc ok df mem (r .rsp (by decide))
  · cases hp : e.pr <;> rw [hp] at loc <;> simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i32,Ea.addr,Ea.offset,Scale.toVal,rd,Size.bytes] at loc ⊢ <;> exact loc


theorem exec61 (live : s.ms = none) (ht : t = step i61 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      (Cc.eval .b t.flags = true ↔
        (s.mem.readSize .q (s.regs.get .r12)).toNat < (s.regs.get .r10).toNat) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  subst t
  simp [X86.step,i61,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,Scale.toVal,Cpu.getReg,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  exact live


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

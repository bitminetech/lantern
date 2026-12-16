import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Steps


namespace Lantern.Proofs.X86_64.SidecarFulu

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}


open Lantern.X86_64.SidecarGloas (flagBelow flagNe)
theorem flagZero (x : Nat) (hx : x < 2^64) (f : Flags) :
    Cc.eval .e (Flags.sub .q (addr x) 0 f) = decide (x = 0) := by
  have ne := flagNe x 0 hx (by decide) f
  change (! (Flags.sub .q (addr x) 0 f).zf) = _ at ne
  simpa [Cc.eval] using congrArg Bool.not ne

theorem flagAbove (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .a (Flags.sub .q (addr x) (addr y) f) = decide (¬x ≤ y) := by
  have ne := flagNe x y hx hy f
  change (! (Flags.sub .q (addr x) (addr y) f).zf) = _ at ne
  have cf : (Flags.sub .q (addr x) (addr y) f).cf = decide (x < y) := by
    simp [Flags.sub,Flags.subCF,uval_q,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,cf,ne]
  omega

abbrev jump (cc : Cc) (delta : Val) : Instr := ⟨.jcc cc delta, 2⟩
theorem branch {i : Nat} (h : Layout g e a c) (v : Valid e m a)
    (u : Ready g e m a s i xs 0) (cc : Cc) (delta : Val)
    (ht : t = step (jump cc delta) s)
    (offset : addr (i+2) + delta = addr 103)
    (P : Prop) [Decidable P] (flag : cc.eval s.flags = decide P) :
    Ready g e m a t (if P then 103 else i+2) xs 0 ∧ t.regs = s.regs := by
  have fall := pcAdd u.pc 2
  have dest : s.rip + addr 2 + delta = e.base + addr 103 := by rw [fall,BitVec.add_assoc,offset]
  have canon : canonical (s.rip + addr 2 + delta) = true := by
    rw [dest]
    exact bytesLoaded_canonical_at (loadParent h v (Frame.clean v u.cells)) 103
      (by rw [linkedSize];change 103 < 110;decide)
  rw [ht,jump,step_jcc cc delta u.live (fun _ => canon)]
  simp only [flag,decide_eq_true_eq]
  rw [show BitVec.ofNat 64 2 = addr 2 from rfl,dest,fall]
  refine ⟨⟨u.live,?_,u.sp,u.df,u.keep,u.save,u.cells,u.held⟩,trivial⟩
  split <;> rfl

theorem cmp21 (s : Cpu) (live : s.ms = none) :
    step f21 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi+8)) 128 s.flags)).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  simp [step,f21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

theorem cmp31 (s : Cpu) (live : s.ms = none) :
    step f31 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi+40)) 0 s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  simp [step,f31,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

theorem cmp72 (s : Cpu) (live : s.ms = none) :
    step f72 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsp+16)) s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  simp [step,f72,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

theorem cmp79 (s : Cpu) (live : s.ms = none) :
    step f79 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi+24)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  simp [step,f79,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

theorem cmp85 (s : Cpu) (live : s.ms = none) :
    step f85 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi+56)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  simp [step,f85,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl]

end Lantern.Proofs.X86_64.SidecarFulu

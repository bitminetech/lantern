import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Invoke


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

theorem saveOther {r : GPR} (ex : r ∉ sysvCalleeSaved) (save : Saved e s)
    (same : ∀ j, j ≠ r → t.regs.get j = s.regs.get j) : Saved e t :=
  fun j hj => (same j (by rintro rfl; contradiction)).trans (save j hj)

theorem pcAdd {u b : Val} {i : Nat} (h : u = b + addr i) (n : Nat) :
    u + addr n = b + addr (i+n) := by rw [h,BitVec.add_assoc,← BitVec.ofNat_add]

theorem callNameOk (e : Contract.Env) (s : Cpu) (d c : Val)
    (eq : s.rip + 5#64 + d = c) (nm : e.calleeName c = "lantern_get_blob_parameters") :
    calls e [(s,f58 d)] = ["lantern_get_blob_parameters"] := by
  change [e.calleeName (s.rip + 5#64 + d)] = _
  rw [eq,nm]

theorem step_sub_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step f0 s
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 56#64 = 56#64 := by decide
  have heq : X86.step f0 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 56#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - 56#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_add_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step f105 s
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 56#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 56#64 = 56#64 := by decide
  have heq : X86.step f105 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 56#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 56#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_call_rel (s : Cpu) (disp : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step (f58 disp) s
    s'.ms = none ∧ floatingState s' = floatingState s ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (f58 disp) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp) := by
    simp [X86.step, hstop, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem loadBase (s : Cpu) (dst base : GPR) (disp : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst false) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get base + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some base, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get base + disp))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_ret_q (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step f109 s
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step f109 s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip
        (s.mem.readSize .q (s.regs.get .rsp))) := by
    simp [X86.step, hstop, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem saveReg (s : Cpu) (d : Val) (n : Nat) (src : GPR) (live : s.ms = none) :
    let t := X86.step ⟨.mov .q (.mem { base := some .rsp, disp := d }) (.reg src), n⟩ s
    t.ms = none ∧ floatingState t = floatingState s ∧
    t.mem = s.mem.writeN (s.regs.get .rsp + d) (s.regs.get src) 8 ∧
    t.rip = s.rip + addr n ∧ t.flags.df = s.flags.df ∧ t.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have eq : X86.step ⟨.mov .q (.mem { base := some .rsp, disp := d }) (.reg src), n⟩ s =
      (s.writeMem .q (s.regs.get .rsp + d) (s.regs.get src)).setRip (s.rip + addr n) := by
    simp [X86.step,hstop,Op.lockIllegal,wellFormed2,Operand.isMem,
      Ea.addr,Ea.offset,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,addr] <;> rfl
  rw [eq]; exact ⟨live,rfl,rfl,rfl,rfl,rfl⟩

theorem step_f50 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step f50 s
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rdi = s.regs.get .rsp ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step f50 s = (s.setReg .q .rdi (s.getReg .q .rsp)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, f50, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_lea_rdx_rsp8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step f53 s
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step f53 s =
      (s.setReg .q .rdx (s.regs.get .rsp + 8#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

open ComputeEpochAtSlot (log2SlotsPerEpoch)
def shrSlot (p : Preset) : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))),4⟩
theorem step_shrSlot (p : Preset) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (shrSlot p) s
    let n := log2SlotsPerEpoch p
    let res := s.regs.get .rax >>> n
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = (res == 0#64) ∧
    s'.regs.get .rax = res ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcnt : Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) = log2SlotsPerEpoch p := by
    cases p <;> decide
  have hne0 : log2SlotsPerEpoch p ≠ 0 := by cases p <;> decide
  have hnot_ge : ¬(Size.q.bits ≤ log2SlotsPerEpoch p) := by cases p <;> decide
  have hne1 : log2SlotsPerEpoch p ≠ 1 := by cases p <;> decide
  have heq : X86.step (shrSlot p) s =
      let s1 := s.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.shiftFlags .shr .q (s.getReg .q .rax)
        ((Value.trunc .q (s.getReg .q .rax)) >>> log2SlotsPerEpoch p) (log2SlotsPerEpoch p)
        s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags)).setReg
        .q .rax ((Value.trunc .q (s.getReg .q .rax)) >>> log2SlotsPerEpoch p)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, shrSlot, Op.lockIllegal, hcnt, hne0, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.shiftFlags, Flags.fromResult]
    simp only [Value.isZero, trunc_q]
    rfl
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step f103 s
    s'.ms = none ∧ floatingState s' = floatingState s ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstep := step_xor_reg_reg .d .rax .rax (s := s) (len := 2) (by simp [Live, hlive])
  rw [hstep]
  have hres : Value.writeView .d (s.regs.get .rax) (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)) = 0#64 := by
    rw [BitVec.xor_self]; simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change ((s.setFlags _).regs.set .rax (Value.writeView .d (s.regs.get .rax) _)).get .rax = 0#64
    rw [regs_set_same]; exact hres
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]


theorem lowAdd (g : Bool) (e : Contract.Env) (d : Nat) :
    bp g e + addr d = low g e + addr (8+d) := by
  rw [bp,BitVec.add_assoc,← BitVec.ofNat_add]

theorem Visible.bound {i : Nat} {k : Nat} (u : Ready g e m a s i xs k) :
    (rsp e + 8 - s.regs.get .rsp).toNat ≤ 72 := depth56 (u.sp.trans (bpSub _ _))

def row (e : Contract.Env) (i : Nat) (op : Instr) := (e.base + addr i,op)

end Lantern.Proofs.X86_64.SidecarFulu

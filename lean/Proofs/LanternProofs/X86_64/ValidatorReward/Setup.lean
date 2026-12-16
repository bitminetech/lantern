import LanternProofs.X86_64.ValidatorReward.Chunk

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def firstName (l : Site) := if l.k then "lantern_get_total_active_balance" else "lantern_get_base_reward_per_increment"

theorem called (h : Layout e a l) : e.calleeName (target l) = firstName l ∧ canonical (target l) = true := by
  unfold target firstName
  cases k : l.k with
  | true => exact ⟨h.name,h.canon⟩
  | false => exact ⟨h.incName k,h.incCanon k⟩

def firstTrace (e : Contract.Env) (l : Site) : Trace :=
  [(e.base + 0#64,i0 l.k),(e.base + 4#64,i4),(e.base + 8#64,i8),(e.base + 13#64,i13),
   (e.base + 18#64,i18),(e.base + 21#64,i21),(e.base + 26#64,i26 (disp e l))]

def localAddr (e : Contract.Env) (l : Site) (k : Nat) := rsp e - addr (own l - k)
def callAddr (e : Contract.Env) (l : Site) := rsp e - addr (own l + 8)

theorem fadd (e : Contract.Env) (l : Site) (k : Nat) (le : k ≤ own l) :
    frame e l + addr k = localAddr e l k := by
  unfold frame localAddr addr
  have eq : BitVec.ofNat 64 (own l) = BitVec.ofNat 64 (own l-k) + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel le]
  rw [eq];bv_omega

theorem fsub (e : Contract.Env) (l : Site) : frame e l - 8#64 = callAddr e l := by
  unfold frame callAddr addr;rw [BitVec.ofNat_add];bv_omega

structure Pre (e viewer : Contract.Env) (a : Args) (l : Site) (s : Cpu) : Prop where
  chunk : Chunk e viewer e.cpu s (firstTrace e l) [] [] [firstName l]
  live : s.ms = none
  pc : s.rip = target l
  df : s.flags.df = false
  sp : s.regs.get .rsp = callAddr e l
  saved : Saved e s
  state : s.regs.get .rdi = addr a.state
  scratch : s.regs.get .rsi = addr a.scratch
  dest : s.regs.get .rdx = addr (tmp e l)
  outside : Outside e s.mem
  out : s.mem.readSize .q (localAddr e l 16) = addr a.out
  arg0 : s.mem.readSize .q (localAddr e l 0) = addr a.state
  arg1 : s.mem.readSize .q (localAddr e l 8) = addr a.index
  ret : s.mem.readSize .q (callAddr e l) = e.base + 31#64
  caller : s.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)

theorem step_sub_rsp56 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i0 true) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 56#64 = 56#64 := by decide
  have heq : X86.step (i0 true) s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 56#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - 56#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_sub_rsp (l : Site) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i0 l.k) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - addr (own l) ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  unfold own;cases l.k
  · exact BaseReward.step_sub_rsp s hlive
  · exact step_sub_rsp56 s hlive

theorem step_add_rsp56 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (restore true) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 56#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 56#64 = 56#64 := by decide
  have heq : X86.step (restore true) s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 56#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 56#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

theorem step_add_rsp (l : Site) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (restore l.k) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + addr (own l) ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  unfold own;cases l.k
  · exact BaseReward.step_add_rsp s hlive
  · exact step_add_rsp56 s hlive

theorem step_lea_rdx_local (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i21 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = s.regs.get .rsp + 24#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i21 s =
      (s.setReg .q .rdx (s.regs.get .rsp + 24#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_lea_rdi_local (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i36 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdi = s.regs.get .rsp + 24#64 ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i36 s =
      (s.setReg .q .rdi (s.regs.get .rsp + 24#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_lea_rsi_local (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i41 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.regs.get .rsp + 32#64 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i41 s =
      (s.setReg .q .rsi (s.regs.get .rsp + 32#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

end Lantern.Proofs.X86_64.ValidatorReward

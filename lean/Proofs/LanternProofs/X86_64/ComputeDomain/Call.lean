import LanternProofs.X86_64.ComputeDomain.Pre

namespace Lantern.X86_64.ComputeDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

abbrev link (e : Env) := origin e + addr 32
def front (e : Env) := moves e ++ [entry e 27 i27]
def frontAcc (e : Env) := savedAcc e ++ [wr (low e) 8]

structure Call (e : Env) (a : Args) (t : Cpu) : Prop where
  pc : t.rip = ForkDataRoot.origin e
  live : t.ms = none
  sp : t.regs.get .rsp = addr (low e)
  fp : platform t = platform e.cpu
  df : t.flags.df = false
  regs : held e t
  frame : Frame e a t
  ret : t.mem.readSize .q (t.regs.get .rsp) = link e
  mem : ∀ q, ¬stack e q → t.mem.read q = e.cpu.mem.read q
  saved : Saved e a t.mem.read
  version : t.regs.get .rdi = addr a.version
  genesis : t.regs.get .rsi = addr a.genesis
  work : t.regs.get .rdx = addr a.work
  out : t.regs.get .rcx = addr (dst e)
  other : ∀ g, g = .r8 ∨ g = .r9 → t.regs.get g = e.cpu.regs.get g
  run : Run e.fetch e.cpu (front e) t
  access : accessList (obs e.cpu (front e)) = frontAcc e
  names : calls e (obs e.cpu (front e)) = ["lantern_compute_fork_data_root"]
  shallow : ∀ x ∈ obs e.cpu (front e), shallow e x.1

theorem invoke (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + (-128)) = true) :
    let s' := X86.step (i27) s
    s'.ms = none ∧ platform s' = platform s ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + (-128) ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i27) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + (-128)) := by
    change canonical (s.rip + 5#64 + 18446744073709551488#64) = true at hcanon
    simp [X86.step, i27, hstop, Op.lockIllegal, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl


theorem Before.call (ha : admitted e m a) (h : Before e a s) : ∃ t, Call e a t := by
  have pc : s.rip + 5#64 = link e := by rw [h.ready.pc,BitVec.add_assoc];rfl
  have target : s.rip + 5#64 + (-128) = ForkDataRoot.origin e := by
    rw [pc,link,origin,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + 5#64 + (-128)) = true := by
    rw [target]
    have loaded := (initial ha).2.1
    have hh := bytesLoaded_canonical_at loaded 0 (by rw [ForkDataRoot.bodySize];decide)
    change canonical (ForkDataRoot.origin e + 0#64) = true at hh
    rwa [BitVec.add_zero] at hh
  have z := invoke s h.ready.live can
  generalize st : step i27 s = t at z
  obtain ⟨live,fp,mem,rip,df,slot,regs⟩ := z
  have loc : s.regs.get .rsp - 8#64 = addr (low e) := by
    rw [show s.regs.get .rsp = addr (low e+8) from h.ready.slot,addr,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [loc,pc] at mem
  obtain ⟨fr,w⟩ := stored (t := t) (k := 0) ha h.ready.frame (link e) (by decide) mem
  have sp := slot.trans loc
  have kept (j : Nat) (hj : 8 ≤ j ∧ j+8 ≤ 64) :
      u64At t.mem.read (low e+j) = u64At s.mem.read (low e+j) :=
    wordEq (lowFit ha (by omega : j+8 ≤ 72)) (fun q z => w.frame q (by unfold Within at *;omega))
  have observed : obs e.cpu (front e) = obs e.cpu (moves e) ++ [(s,i27)] := by
    rw [front,h.path.observed];rfl
  refine ⟨t,rip.trans target,live,sp,fp.trans h.ready.fp,df.trans h.ready.df,?_,fr,?_,?_,
    ⟨(kept 8 (by decide)).trans h.saved.kind,(kept 16 (by decide)).trans h.saved.out⟩,
    (regs _ (by decide)).trans h.version,(regs _ (by decide)).trans h.genesis,
    (regs _ (by decide)).trans h.work,(regs _ (by decide)).trans h.out,?_,?_,?_,?_,?_⟩
  · intro g hg
    exact (regs _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)).trans (h.ready.regs g hg)
  · rw [sp]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At t.mem _ _ (fun _ => rfl) (lowFit ha (i := 0) (by decide))).trans w.value
  · exact fun q ns => (w.frame q (fun z => ns (inStack ha (localByte ha (i := 0) (n := 8) (by decide) z)))).trans (h.mem q ns)
  · intro g hg
    exact (regs _ (by rcases hg with rfl|rfl <;> decide)).trans (h.other g hg)
  · apply h.path.run.append
    unfold entry
    rw [← h.ready.pc,← st]
    exact .step h.ready.live (getOp ha.1 (h.ready.loaded ha).1 h.ready.pc rfl (by decide)) (.nil _)
  · rw [observed,accessList,List.flatMap_append]
    change accessList (obs e.cpu (moves e)) ++ [DataAccess.mk true (s.regs.get .rsp - 8#64) 8] = _
    rw [h.path.accesses,loc];rfl
  · rw [observed,calls,List.filterMap_append]
    have none : calls e (obs e.cpu (moves e)) = [] := rfl
    change calls e (obs e.cpu (moves e)) ++ [e.calleeName (s.rip + 5#64 + (-128))] = _
    rw [none,target,ha.1.call];rfl
  · rw [observed]
    intro x hx
    rcases List.mem_append.mp hx with pre|last
    · exact h.path.sp _ pre
    · obtain rfl := List.mem_singleton.mp last
      exact h.ready.shallow ha

end Lantern.X86_64.ComputeDomain

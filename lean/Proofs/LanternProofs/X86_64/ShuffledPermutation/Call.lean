import LanternProofs.X86_64.ShuffledPermutation.Stage

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {x j n v : Nat}
structure Call (e : Env) (a : Args) (s t : Cpu) (n p : Nat) : Prop where
  pc : t.rip = e.base
  live : t.ms = none
  sp : t.regs.get .rsp = addr (low e)
  fp : platform t = platform e.cpu
  df : t.flags.df = false
  regs : Keep s t
  frame : Frame e a t
  ret : t.mem.readSize .q (t.regs.get .rsp) = link e n
  mem : ∀ q, ¬Within (low e) 8 q → t.mem.read q = s.mem.read q
  first : t.regs.get .rdi = addr (buf e)
  count : t.regs.get .rsi = addr (buf e+72)
  out : t.regs.get .rdx = addr p
  run : Run e.fetch s (front e n) t
  access : accessList (obs s (front e n)) = frontAcc e
  names : calls e (obs s (front e n)) = ["lantern_sha256_short"]
  shallow : ∀ x ∈ obs s (front e n), shallow e x.1

theorem invoke33 (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + (-606)) = true) :
    let s' := X86.step (i217) s
    s'.ms = none ∧ platform s' = platform s ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + (-606) ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i217) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + (-606)) := by
    change canonical (s.rip + 5#64 + 18446744073709551010#64) = true at hcanon
    simp [X86.step, i217, hstop, Op.lockIllegal, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl


theorem call33 (ha : admitted e m a) (h : Staged e m a s x j 33 v p) :
    ∃ t, Call e a s t 33 p := by
  let s217 := s
  have h217 : Ready e a s217 217 := h.toReady
  have pc : s217.rip + 5#64 = link e 33 := by rw [h217.pc,BitVec.add_assoc];rfl
  have target : s217.rip + 5#64 + (-606) = e.base := by
    rw [pc,link,origin,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have can : canonical (s217.rip + 5#64 + (-606)) = true := by
    rw [target]
    have loaded := (initial ha).2.1
    have size : (linkedBytes (callDisp e)).size = 69 := Array.size_ofFn
    have hh := bytesLoaded_canonical_at loaded 0 (by rw [size];decide)
    change canonical (e.base + 0#64) = true at hh
    rwa [BitVec.add_zero] at hh
  have z := invoke33 s217 h217.live can
  generalize st : step i217 s217 = t at z
  obtain ⟨live,fp,mem,rip,df,slot,regs⟩ := z
  have loc : s217.regs.get .rsp - 8#64 = addr (low e) := by
    rw [show s217.regs.get .rsp = addr (low e+8) from h217.slot,addr,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [loc,pc] at mem
  obtain ⟨fr,w⟩ := stored (t := t) (k := 0) ha h217.frame (link e 33) (by decide) mem
  have sp := slot.trans loc
  refine ⟨t,rip.trans target,live,sp,fp.trans h.fp,df.trans h.df,?_,fr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun g hg => regs _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)
  · rw [sp]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At t.mem _ _ (fun _ => rfl) (lowFit ha (i := 0) (by decide))).trans w.value
  · exact w.frame
  · exact (regs _ (by decide)).trans h.first
  · exact (regs _ (by decide)).trans h.lengthArg
  · exact (regs _ (by decide)).trans h.outArg
  · change Run e.fetch s217 [entry e 217 i217] t
    unfold entry
    rw [← h217.pc,← st]
    exact .step h217.live (getOp ha.1 (h217.loaded ha).1 h217.pc rfl (by decide)) (.nil _)
  · change [DataAccess.mk true (s217.regs.get .rsp - 8#64) 8] = _
    rw [loc];rfl
  · change [e.calleeName (s217.rip + 5#64 + (-606))] = _
    rw [target,ha.1.name]
  · intro x hx
    change x ∈ [(s217,i217)] at hx
    obtain rfl := List.mem_singleton.mp hx
    exact h217.shallow ha

theorem invoke37 (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + (-686)) = true) :
    let s' := X86.step (i297) s
    s'.ms = none ∧ platform s' = platform s ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + (-686) ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i297) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + (-686)) := by
    change canonical (s.rip + 5#64 + 18446744073709550930#64) = true at hcanon
    simp [X86.step, i297, hstop, Op.lockIllegal, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl


theorem call37 (ha : admitted e m a) (h : Staged e m a s x j 37 v p) :
    ∃ t, Call e a s t 37 p := by
  let s297 := s
  have h297 : Ready e a s297 297 := h.toReady
  have pc : s297.rip + 5#64 = link e 37 := by rw [h297.pc,BitVec.add_assoc];rfl
  have target : s297.rip + 5#64 + (-686) = e.base := by
    rw [pc,link,origin,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have can : canonical (s297.rip + 5#64 + (-686)) = true := by
    rw [target]
    have loaded := (initial ha).2.1
    have size : (linkedBytes (callDisp e)).size = 69 := Array.size_ofFn
    have hh := bytesLoaded_canonical_at loaded 0 (by rw [size];decide)
    change canonical (e.base + 0#64) = true at hh
    rwa [BitVec.add_zero] at hh
  have z := invoke37 s297 h297.live can
  generalize st : step i297 s297 = t at z
  obtain ⟨live,fp,mem,rip,df,slot,regs⟩ := z
  have loc : s297.regs.get .rsp - 8#64 = addr (low e) := by
    rw [show s297.regs.get .rsp = addr (low e+8) from h297.slot,addr,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [loc,pc] at mem
  obtain ⟨fr,w⟩ := stored (t := t) (k := 0) ha h297.frame (link e 37) (by decide) mem
  have sp := slot.trans loc
  refine ⟨t,rip.trans target,live,sp,fp.trans h.fp,df.trans h.df,?_,fr,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun g hg => regs _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)
  · rw [sp]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At t.mem _ _ (fun _ => rfl) (lowFit ha (i := 0) (by decide))).trans w.value
  · exact w.frame
  · exact (regs _ (by decide)).trans h.first
  · exact (regs _ (by decide)).trans h.lengthArg
  · exact (regs _ (by decide)).trans h.outArg
  · change Run e.fetch s297 [entry e 297 i297] t
    unfold entry
    rw [← h297.pc,← st]
    exact .step h297.live (getOp ha.1 (h297.loaded ha).1 h297.pc rfl (by decide)) (.nil _)
  · change [DataAccess.mk true (s297.regs.get .rsp - 8#64) 8] = _
    rw [loc];rfl
  · change [e.calleeName (s297.rip + 5#64 + (-686))] = _
    rw [target,ha.1.name]
  · intro x hx
    change x ∈ [(s297,i297)] at hx
    obtain rfl := List.mem_singleton.mp hx
    exact h297.shallow ha


theorem callStep (ha : admitted e m a) (h : Staged e m a s x j n v p) : ∃ t, Call e a s t n p := by
  rcases h.valid with rfl|rfl
  · exact call33 ha h
  · exact call37 ha h

end Lantern.X86_64.ShuffledPermutation

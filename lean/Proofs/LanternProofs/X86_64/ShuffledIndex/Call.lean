import LanternProofs.X86_64.ShuffledIndex.Stage

namespace Lantern.X86_64.ShuffledIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {x j n v : Nat}
structure Call (e : Env) (a : Args) (s t : Cpu) (n : Nat) : Prop where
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
  out : t.regs.get .rdx = addr (buf e+40)
  run : Run e.fetch s (front e n) t
  access : accessList (obs s (front e n)) = frontAcc e
  names : calls e (obs s (front e n)) = ["lantern_sha256_short"]
  shallow : ∀ x ∈ obs s (front e n), shallow e x.1

theorem invoke33 (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + (-208)) = true) :
    let s' := X86.step (i123) s
    s'.ms = none ∧ platform s' = platform s ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + (-208) ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i123) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + (-208)) := by
    change canonical (s.rip + 5#64 + 18446744073709551408#64) = true at hcanon
    simp [X86.step, i123, hstop, Op.lockIllegal, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl


theorem call33 (ha : admitted e m a) (h : Prepared e m a s x j 33 v) :
    ∃ t, Call e a s t 33 := by
  let s123 := s
  have h123 : Ready e a s123 123 := h.toReady
  have pc : s123.rip + 5#64 = link e 33 := by rw [h123.pc,BitVec.add_assoc];rfl
  have target : s123.rip + 5#64 + (-208) = e.base := by
    rw [pc,link,origin,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have can : canonical (s123.rip + 5#64 + (-208)) = true := by
    rw [target]
    have loaded := (initial ha).2.1
    have size : (linkedBytes (callDisp e)).size = 69 := Array.size_ofFn
    have hh := bytesLoaded_canonical_at loaded 0 (by rw [size];decide)
    change canonical (e.base + 0#64) = true at hh
    rwa [BitVec.add_zero] at hh
  have z := invoke33 s123 h123.live can
  generalize st : step i123 s123 = t at z
  obtain ⟨live,fp,mem,rip,df,slot,regs⟩ := z
  have loc : s123.regs.get .rsp - 8#64 = addr (low e) := by
    rw [show s123.regs.get .rsp = addr (low e+8) from h123.slot,addr,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [loc,pc] at mem
  obtain ⟨fr,w⟩ := stored (t := t) (k := 0) ha h123.frame (link e 33) (by decide) mem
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
  · change Run e.fetch s123 [entry e 123 i123] t
    unfold entry
    rw [← h123.pc,← st]
    exact .step h123.live (getOp ha.1 (h123.loaded ha).1 h123.pc rfl (by decide)) (.nil _)
  · change [DataAccess.mk true (s123.regs.get .rsp - 8#64) 8] = _
    rw [loc];rfl
  · change [e.calleeName (s123.rip + 5#64 + (-208))] = _
    rw [target,ha.1.name]
  · intro x hx
    change x ∈ [(s123,i123)] at hx
    obtain rfl := List.mem_singleton.mp hx
    exact h123.shallow ha

theorem invoke37 (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + (-294)) = true) :
    let s' := X86.step (i209) s
    s'.ms = none ∧ platform s' = platform s ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + (-294) ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i209) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + (-294)) := by
    change canonical (s.rip + 5#64 + 18446744073709551322#64) = true at hcanon
    simp [X86.step, i209, hstop, Op.lockIllegal, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl


theorem call37 (ha : admitted e m a) (h : Prepared e m a s x j 37 v) :
    ∃ t, Call e a s t 37 := by
  let s209 := s
  have h209 : Ready e a s209 209 := h.toReady
  have pc : s209.rip + 5#64 = link e 37 := by rw [h209.pc,BitVec.add_assoc];rfl
  have target : s209.rip + 5#64 + (-294) = e.base := by
    rw [pc,link,origin,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have can : canonical (s209.rip + 5#64 + (-294)) = true := by
    rw [target]
    have loaded := (initial ha).2.1
    have size : (linkedBytes (callDisp e)).size = 69 := Array.size_ofFn
    have hh := bytesLoaded_canonical_at loaded 0 (by rw [size];decide)
    change canonical (e.base + 0#64) = true at hh
    rwa [BitVec.add_zero] at hh
  have z := invoke37 s209 h209.live can
  generalize st : step i209 s209 = t at z
  obtain ⟨live,fp,mem,rip,df,slot,regs⟩ := z
  have loc : s209.regs.get .rsp - 8#64 = addr (low e) := by
    rw [show s209.regs.get .rsp = addr (low e+8) from h209.slot,addr,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [loc,pc] at mem
  obtain ⟨fr,w⟩ := stored (t := t) (k := 0) ha h209.frame (link e 37) (by decide) mem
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
  · change Run e.fetch s209 [entry e 209 i209] t
    unfold entry
    rw [← h209.pc,← st]
    exact .step h209.live (getOp ha.1 (h209.loaded ha).1 h209.pc rfl (by decide)) (.nil _)
  · change [DataAccess.mk true (s209.regs.get .rsp - 8#64) 8] = _
    rw [loc];rfl
  · change [e.calleeName (s209.rip + 5#64 + (-294))] = _
    rw [target,ha.1.name]
  · intro x hx
    change x ∈ [(s209,i209)] at hx
    obtain rfl := List.mem_singleton.mp hx
    exact h209.shallow ha


theorem callStep (ha : admitted e m a) (h : Prepared e m a s x j n v) : ∃ t, Call e a s t n := by
  rcases h.valid with rfl|rfl
  · exact call33 ha h
  · exact call37 ha h

end Lantern.X86_64.ShuffledIndex

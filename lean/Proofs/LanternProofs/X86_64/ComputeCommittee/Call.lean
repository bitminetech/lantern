import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Output

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




def child (e : Env) (a : Args) := args a (buf e)
def link (e : Env) := origin e + addr 176
def front (e : Env) := [entry e 171 i171]
def frontAcc (e : Env) := [wr (low e) 8]
structure Prepared (e : Env) (a : Args) (s : Cpu) : Prop extends Ready e a s 171 where
  first : s.regs.get .rdi = addr (buf e+8)
  lengthArg : s.regs.get .rsi = addr (buf e)
  seedArg : s.regs.get .rdx = addr a.seed
  workArg : s.regs.get .rcx = addr a.work
  outArg : s.regs.get .r8 = addr (buf e+16)

structure Call (e : Env) (a : Args) (s t : Cpu) : Prop where
  pc : t.rip = ShuffledIndex.origin e
  live : t.ms = none
  sp : t.regs.get .rsp = addr (low e)
  fp : platform t = platform e.cpu
  df : t.flags.df = false
  regs : Keep s t
  frame : Frame e a t
  ret : t.mem.readSize .q (t.regs.get .rsp) = link e
  mem : ∀ q, ¬Within (low e) 8 q → t.mem.read q = s.mem.read q
  first : t.regs.get .rdi = addr (buf e+8)
  lengthArg : t.regs.get .rsi = addr (buf e)
  seedArg : t.regs.get .rdx = addr a.seed
  workArg : t.regs.get .rcx = addr a.work
  outArg : t.regs.get .r8 = addr (buf e+16)
  run : Run e.fetch s (front e) t
  access : accessList (obs s (front e)) = frontAcc e
  names : calls e (obs s (front e)) = ["lantern_compute_shuffled_index"]
  shallow : ∀ x ∈ obs s (front e), shallow e x.1

theorem invoke (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + (-928)) = true) :
    let s' := X86.step (i171) s
    s'.ms = none ∧ platform s' = platform s ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + (-928) ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i171) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + (-928)) := by
    change canonical (s.rip + 5#64 + 18446744073709550688#64) = true at hcanon
    simp [X86.step, i171, hstop, Op.lockIllegal, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl


theorem callStep (ha : admitted e m a) (h : Prepared e a s) :
    ∃ t, Call e a s t := by
  let s171 := s
  have h171 : Ready e a s171 171 := h.toReady
  have pc : s171.rip + 5#64 = link e := by rw [h171.pc,BitVec.add_assoc];rfl
  have target : s171.rip + 5#64 + (-928) = ShuffledIndex.origin e := by
    rw [pc,link,origin,ShuffledIndex.origin,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s171.rip + 5#64 + (-928)) = true := by
    rw [target]
    have loaded := (initial ha).2.1
    have hh := bytesLoaded_canonical_at loaded 0 (by rw [ShuffledIndex.bodySize];decide)
    change canonical (ShuffledIndex.origin e + 0#64) = true at hh
    rwa [BitVec.add_zero] at hh
  have z := invoke s171 h171.live can
  generalize st : step i171 s171 = t at z
  obtain ⟨live,fp,mem,rip,df,slot,regs⟩ := z
  have loc : s171.regs.get .rsp - 8#64 = addr (low e) := by
    rw [show s171.regs.get .rsp = addr (low e+8) from h171.slot,addr,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [loc,pc] at mem
  obtain ⟨fr,w⟩ := stored (t := t) (k := 0) ha h171.frame (link e) (by decide) mem
  have sp := slot.trans loc
  refine ⟨t,rip.trans target,live,sp,fp.trans h.fp,df.trans h.df,?_,fr,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun g hg => regs _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)
  · rw [sp]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At t.mem _ _ (fun _ => rfl) (lowFit ha (i := 0) (by decide))).trans w.value
  · exact w.frame
  · exact (regs _ (by decide)).trans h.first
  · exact (regs _ (by decide)).trans h.lengthArg
  · exact (regs _ (by decide)).trans h.seedArg
  · exact (regs _ (by decide)).trans h.workArg
  · exact (regs _ (by decide)).trans h.outArg
  · change Run e.fetch s171 [entry e 171 i171] t
    unfold entry
    rw [← h171.pc,← st]
    exact .step h171.live (getOp ha.1 (h171.loaded ha).1 h171.pc (by cases a.preset <;> rfl) (by decide)) (.nil _)
  · change [DataAccess.mk true (s171.regs.get .rsp - 8#64) 8] = _
    rw [loc];rfl
  · change [e.calleeName (s171.rip + 5#64 + (-928))] = _
    rw [target,ha.1.name]
  · intro x hx
    change x ∈ [(s171,i171)] at hx
    obtain rfl := List.mem_singleton.mp hx
    exact h171.shallow ha


theorem callRead {q : Val} (r : ShuffledIndex.Readable (child e a) q) :
    Within (buf e) 24 q ∨ Readable a q := by
  rcases childRead r with st | source
  · left;unfold Within at *;omega
  · exact .inr source.read
theorem inBuffer (ha : admitted e m a) {q : Val} (hq : Within (buf e) 24 q) :
    localArea e q := localByte ha (i := 40) (n := 24) (by decide) hq
theorem callWrite {q : Val} (w : ShuffledIndex.Writable (child e a) q) :
    Within (buf e) 24 q ∧ ¬Within (buf e) 16 q := by
  change Within (buf e+16) 8 q at w
  unfold Within at *
  omega

theorem Call.admissible (he : Entry m a) (ha : admitted e m a) (h : Call e a s t) :
    ShuffledIndex.admitted (tailEnv a.preset e t) t.mem.read (child e a) := by
  have space := room ha
  have incl (q : Val) (hq : stack (tailEnv a.preset e t) q) :=
    inStack ha (childStack ha h.sp hq).1
  refine ⟨⟨rfl,ha.1.tail.space,ha.1.tail.tail,ha.1.tail.name,rfl,rfl⟩,?_,rfl⟩
  refine ⟨ha.2.1.valid,(h.frame.loaded ha).2,h.live,
    h.pc,fun _ => rfl,show 5 ≤ 6 by decide,?_,?_,h.df,?_,?_,?_,?_,?_,ha.2.1.codePerm,?_,?_,?_⟩
  · intro v hv
    change v ∈ [buf e+8,buf e,a.seed,a.work,buf e+16] at hv
    have := he.seedFit
    have := he.workFit
    have := he.workHeader
    simp at hv
    unfold Fits at *
    unfold buf low at hv;omega
  · intro i hi
    have ih : i < 5 := hi
    match i with
    | 0 => exact h.first
    | 1 => exact h.lengthArg
    | 2 => exact h.seedArg
    | 3 => exact h.workArg
    | 4 => exact h.outArg
    | _+5 => omega
  · change (t.regs.get .rsp).toNat % 16 = 8
    have := ha.2.1.aligned
    rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold low;omega : low e < 2^64)]
    unfold low;omega
  · simp only [tailEnv,h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold low;omega : low e < 2^64)]
    unfold low;omega
  · change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
    rw [h.ret]

    exact bytesLoaded_canonical_at (initial ha).1 176 (by rw [bodySize];decide)
  · intro q hq
    have apart := (childStack ha h.sp hq).2
    have sep : ¬Within (buf e) 24 q := by unfold buf Within at *;omega
    exact ⟨(ha.2.1.stackApart q (incl q hq)).1,
      fun hr => (callRead hr).elim sep (ha.2.1.stackApart q (incl q hq)).2.1,
      fun hw => sep (callWrite hw).1⟩
  · exact fun q hw => (ha.2.1.stackApart q (inStack ha (inBuffer ha (callWrite hw).1))).1
  · exact fun q hq => ha.2.1.stackPerm q (incl q hq)
  · intro q hr
    rcases callRead hr with st | rd
    · exact (ha.2.1.stackPerm q (inStack ha (inBuffer ha st))).1
    · exact ha.2.1.readPerm q rd
  · exact fun q hw => ha.2.1.stackPerm q (inStack ha (inBuffer ha (callWrite hw).1))

end Lantern.X86_64.ComputeCommittee

import LanternProofs.X86_64.MerkleBranch.Pre

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

abbrev link (e : Env) := origin e + addr 172
def moves (e : Env) := [entry e 144 i144,entry e 149 i149,entry e 154 i154,entry e 159 i159]
def front (e : Env) := moves e ++ [entry e 167 i167]
def frontAcc (e : Env) := [wr (low e) 8]

structure Call (e : Env) (a : Args) (s t : Cpu) : Prop where
  pc : t.rip = e.base
  live : t.ms = none
  sp : t.regs.get .rsp = addr (low e)
  fp : platform t = platform e.cpu
  df : t.flags.df = false
  regs : Keep s t
  frame : Frame e a t
  ret : t.mem.readSize .q (t.regs.get .rsp) = link e
  mem : ∀ q, ¬Within (low e) 8 q → t.mem.read q = s.mem.read q
  first : t.regs.get .rdi = addr (buf e+24)
  count : t.regs.get .rsi = addr (buf e+88)
  header : t.regs.get .rdx = addr (buf e)
  out : t.regs.get .rcx = addr (buf e+96)
  run : Run e.fetch s (front e) t
  access : accessList (obs s (front e)) = frontAcc e
  names : calls e (obs s (front e)) = ["lantern_sr_hash"]
  shallow : ∀ x ∈ obs s (front e), shallow e x.1

theorem invoke (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + (-492)) = true) :
    let s' := X86.step (i167) s
    s'.ms = none ∧ platform s' = platform s ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + (-492) ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i167) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + (-492)) := by
    change canonical (s.rip + 5#64 + 18446744073709551124#64) = true at hcanon
    simp [X86.step, i167, hstop, Op.lockIllegal, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl


theorem callStep (ha : admitted e m a) (h144 : Ready e a s 144) : ∃ t, Call e a s t := by
  let s144 := s
  generalize st144 : step i144 s144 = s149
  obtain ⟨pc144,l144,fp144,df144,m144,x144,r144⟩ := exec144 h144.live st144.symm
  have p144 := single ha h144 i144 rfl (by decide) (by decide) st144.symm (xs := []) (rfl)
  have h149 : Ready e a s149 149 := h144.move pc144 l144 fp144 df144 m144 .rdi r144 ((r144 _ (by decide)).trans h144.slot)
  generalize st149 : step i149 s149 = s154
  obtain ⟨pc149,l149,fp149,df149,m149,x149,r149⟩ := exec149 h149.live st149.symm
  have p149 := single ha h149 i149 rfl (by decide) (by decide) st149.symm (xs := []) (rfl)
  have h154 : Ready e a s154 154 := h149.move pc149 l149 fp149 df149 m149 .rsi r149 ((r149 _ (by decide)).trans h149.slot)
  generalize st154 : step i154 s154 = s159
  obtain ⟨pc154,l154,fp154,df154,m154,x154,r154⟩ := exec154 h154.live st154.symm
  have p154 := single ha h154 i154 rfl (by decide) (by decide) st154.symm (xs := []) (rfl)
  have h159 : Ready e a s159 159 := h154.move pc154 l154 fp154 df154 m154 .rdx r154 ((r154 _ (by decide)).trans h154.slot)
  generalize st159 : step i159 s159 = s167
  obtain ⟨pc159,l159,fp159,df159,m159,x159,r159⟩ := exec159 h159.live st159.symm
  have p159 := single ha h159 i159 rfl (by decide) (by decide) st159.symm (xs := []) (rfl)
  have h167 : Ready e a s167 167 := h159.move pc159 l159 fp159 df159 m159 .rcx r159 ((r159 _ (by decide)).trans h159.slot)
  have path : Segment e s s167 (moves e) [] := (((p144.join p149).join p154).join p159)
  have keep : Keep s s167 := (show Keep s s from fun _ _ => rfl)
    |>.update .rdi (by simp [sysvCalleeSaved]) r144 |>.update .rsi (by simp [sysvCalleeSaved]) r149
    |>.update .rdx (by simp [sysvCalleeSaved]) r154 |>.update .rcx (by simp [sysvCalleeSaved]) r159
  have mm : s167.mem = s.mem := by rw [m159,m154,m149,m144]
  have pc : s167.rip + 5#64 = link e := by rw [h167.pc,BitVec.add_assoc];rfl
  have target : s167.rip + 5#64 + (-492) = e.base := by
    rw [pc,link,origin,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have can : canonical (s167.rip + 5#64 + (-492)) = true := by
    rw [target]
    have loaded := (initial ha).2.1
    have size : (linkedBytes (callDisp e)).size = 70 := Array.size_ofFn
    have hh := bytesLoaded_canonical_at loaded 0 (by rw [size];decide)
    change canonical (e.base + 0#64) = true at hh
    rwa [BitVec.add_zero] at hh
  have z := invoke s167 h167.live can
  generalize st : step i167 s167 = t at z
  obtain ⟨live,fp,mem,rip,df,slot,regs⟩ := z
  have loc : s167.regs.get .rsp - 8#64 = addr (low e) := by
    rw [show s167.regs.get .rsp = addr (low e+8) from h167.slot,addr,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [loc,pc] at mem
  obtain ⟨fr,w⟩ := stored (t := t) (k := 0) ha h167.frame (link e) (by decide) mem
  have sp := slot.trans loc
  have observed : obs s (front e) = obs s (moves e) ++ [(s167,i167)] := by
    rw [front,path.observed];rfl
  refine ⟨t,rip.trans target,live,sp,fp.trans h167.fp,df.trans h167.df,?_,fr,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun g hg => (regs _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)).trans (keep g hg)
  · rw [sp]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At t.mem _ _ (fun _ => rfl) (lowFit ha (i := 0) (by decide))).trans w.value
  · intro q hq;rw [w.frame q hq,mm]
  · rw [regs _ (by decide),r159 _ (by decide),r154 _ (by decide),r149 _ (by decide),x144,h144.slot]
    exact (BitVec.ofNat_add (low e+8) 56).symm
  · rw [regs _ (by decide),r159 _ (by decide),r154 _ (by decide),x149,h149.slot]
    exact (BitVec.ofNat_add (low e+8) 120).symm
  · rw [regs _ (by decide),r159 _ (by decide),x154,h154.slot]
    exact (BitVec.ofNat_add (low e+8) 32).symm
  · rw [regs _ (by decide),x159,h159.slot]
    exact (BitVec.ofNat_add (low e+8) 128).symm
  · apply path.run.append
    unfold entry
    rw [← h167.pc,← st]
    exact .step h167.live (getOp ha.1 (h167.loaded ha).1 h167.pc rfl (by decide)) (.nil _)
  · rw [observed,accessList,List.flatMap_append]
    change accessList (obs s (moves e)) ++ [DataAccess.mk true (s167.regs.get .rsp - 8#64) 8] = _
    rw [path.accesses,loc];rfl
  · rw [observed,calls,List.filterMap_append]
    have none : calls e (obs s (moves e)) = [] := path.silent
    change calls e (obs s (moves e)) ++ [e.calleeName (s167.rip + 5#64 + (-492))] = _
    rw [none,target,ha.1.name];rfl
  · rw [observed]
    intro x hx
    rcases List.mem_append.mp hx with pre|last
    · exact path.sp _ pre
    · obtain rfl := List.mem_singleton.mp last
      exact h167.shallow ha

end Lantern.X86_64.MerkleBranch

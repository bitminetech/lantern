import LanternProofs.X86_64.MerkleRoot.Pre

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

abbrev link (e : Env) := origin e + addr 221
def moves (e : Env) := [entry e 193 i193,entry e 198 i198,entry e 203 i203,entry e 208 i208]
def front (e : Env) := moves e ++ [entry e 216 i216]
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
    (hcanon : canonical (s.rip + 5#64 + (-845)) = true) :
    let s' := X86.step (i216) s
    s'.ms = none ∧ platform s' = platform s ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + (-845) ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i216) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + (-845)) := by
    change canonical (s.rip + 5#64 + 18446744073709550771#64) = true at hcanon
    simp [X86.step, i216, hstop, Op.lockIllegal, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl


theorem callStep (ha : admitted e m a) (h193 : Ready e a s 193) : ∃ t, Call e a s t := by
  let s193 := s
  generalize st193 : step i193 s193 = s198
  obtain ⟨pc193,l193,fp193,df193,m193,x193,r193⟩ := exec193 h193.live st193.symm
  have p193 := single ha h193 i193 rfl (by decide) (by decide) st193.symm (xs := []) (rfl)
  have h198 : Ready e a s198 198 := h193.move pc193 l193 fp193 df193 m193 .rdi r193 ((r193 _ (by decide)).trans h193.slot)
  generalize st198 : step i198 s198 = s203
  obtain ⟨pc198,l198,fp198,df198,m198,x198,r198⟩ := exec198 h198.live st198.symm
  have p198 := single ha h198 i198 rfl (by decide) (by decide) st198.symm (xs := []) (rfl)
  have h203 : Ready e a s203 203 := h198.move pc198 l198 fp198 df198 m198 .rsi r198 ((r198 _ (by decide)).trans h198.slot)
  generalize st203 : step i203 s203 = s208
  obtain ⟨pc203,l203,fp203,df203,m203,x203,r203⟩ := exec203 h203.live st203.symm
  have p203 := single ha h203 i203 rfl (by decide) (by decide) st203.symm (xs := []) (rfl)
  have h208 : Ready e a s208 208 := h203.move pc203 l203 fp203 df203 m203 .rdx r203 ((r203 _ (by decide)).trans h203.slot)
  generalize st208 : step i208 s208 = s216
  obtain ⟨pc208,l208,fp208,df208,m208,x208,r208⟩ := exec208 h208.live st208.symm
  have p208 := single ha h208 i208 rfl (by decide) (by decide) st208.symm (xs := []) (rfl)
  have h216 : Ready e a s216 216 := h208.move pc208 l208 fp208 df208 m208 .rcx r208 ((r208 _ (by decide)).trans h208.slot)
  have path : Segment e s s216 (moves e) [] := (((p193.join p198).join p203).join p208)
  have keep : Keep s s216 := (show Keep s s from fun _ _ => rfl)
    |>.update .rdi (by simp [sysvCalleeSaved]) r193 |>.update .rsi (by simp [sysvCalleeSaved]) r198
    |>.update .rdx (by simp [sysvCalleeSaved]) r203 |>.update .rcx (by simp [sysvCalleeSaved]) r208
  have mm : s216.mem = s.mem := by rw [m208,m203,m198,m193]
  have pc : s216.rip + 5#64 = link e := by rw [h216.pc,BitVec.add_assoc];rfl
  have target : s216.rip + 5#64 + (-845) = e.base := by
    rw [pc,link,origin,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have can : canonical (s216.rip + 5#64 + (-845)) = true := by
    rw [target]
    have loaded := (initial ha).2.1
    have size : (linkedBytes (callDisp e)).size = 70 := Array.size_ofFn
    have hh := bytesLoaded_canonical_at loaded 0 (by rw [size];decide)
    change canonical (e.base + 0#64) = true at hh
    rwa [BitVec.add_zero] at hh
  have z := invoke s216 h216.live can
  generalize st : step i216 s216 = t at z
  obtain ⟨live,fp,mem,rip,df,slot,regs⟩ := z
  have loc : s216.regs.get .rsp - 8#64 = addr (low e) := by
    rw [show s216.regs.get .rsp = addr (low e+8) from h216.slot,addr,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [loc,pc] at mem
  obtain ⟨fr,w⟩ := stored (t := t) (k := 0) ha h216.frame (link e) (by decide) mem
  have sp := slot.trans loc
  have observed : obs s (front e) = obs s (moves e) ++ [(s216,i216)] := by
    rw [front,path.observed];rfl
  refine ⟨t,rip.trans target,live,sp,fp.trans h216.fp,df.trans h216.df,?_,fr,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun g hg => (regs _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)).trans (keep g hg)
  · rw [sp]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At t.mem _ _ (fun _ => rfl) (lowFit ha (i := 0) (by decide))).trans w.value
  · intro q hq;rw [w.frame q hq,mm]
  · rw [regs _ (by decide),r208 _ (by decide),r203 _ (by decide),r198 _ (by decide),x193,h193.slot]
    exact (BitVec.ofNat_add (low e+8) 56).symm
  · rw [regs _ (by decide),r208 _ (by decide),r203 _ (by decide),x198,h198.slot]
    exact (BitVec.ofNat_add (low e+8) 120).symm
  · rw [regs _ (by decide),r208 _ (by decide),x203,h203.slot]
    exact (BitVec.ofNat_add (low e+8) 32).symm
  · rw [regs _ (by decide),x208,h208.slot]
    exact (BitVec.ofNat_add (low e+8) 128).symm
  · apply path.run.append
    unfold entry
    rw [← h216.pc,← st]
    exact .step h216.live (getOp ha.1 (h216.loaded ha).1 h216.pc rfl (by decide)) (.nil _)
  · rw [observed,accessList,List.flatMap_append]
    change accessList (obs s (moves e)) ++ [DataAccess.mk true (s216.regs.get .rsp - 8#64) 8] = _
    rw [path.accesses,loc];rfl
  · rw [observed,calls,List.filterMap_append]
    have none : calls e (obs s (moves e)) = [] := path.silent
    change calls e (obs s (moves e)) ++ [e.calleeName (s216.rip + 5#64 + (-845))] = _
    rw [none,target,ha.1.name];rfl
  · rw [observed]
    intro x hx
    rcases List.mem_append.mp hx with pre|last
    · exact path.sp _ pre
    · obtain rfl := List.mem_singleton.mp last
      exact h216.shallow ha

end Lantern.X86_64.MerkleRoot

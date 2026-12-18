import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Loop
import LanternProofs.X86_64.ComputeCommittee.Scalar8
import LanternProofs.X86_64.ComputeCommittee.Scalar9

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



def restoreLog (e : Env) := [entry e 205 i205,entry e 209 i209,entry e 211 i211,entry e 213 i213,entry e 215 i215,entry e 217 i217,entry e 218 i218]
def restoreAcc (e : Env) := [rd (low e+80) 8,rd (low e+88) 8,rd (low e+96) 8,rd (low e+104) 8,rd (low e+112) 8,rd (low e+120) 8]

theorem restore (ha : admitted e m a) (h205 : Ready e a s 205) (saved : Saved e s.mem.read) :
    ∃ t, Ready e a t 219 ∧ Segment e s t (restoreLog e) (restoreAcc e) ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ∧
      ∀ g ∈ sysvCalleeSaved, t.regs.get g = e.cpu.regs.get g := by
  let s205 := s
  generalize st205 : step i205 s205 = s209
  obtain ⟨pc205,l205,fp205,df205,m205,x205,r205⟩ := exec205 h205.live st205.symm
  have p205 := single ha h205 i205 rfl (by decide) (by decide) st205.symm (xs := []) (rfl)
  have slot : s209.regs.get .rsp = sp e 209 := by
    rw [x205,h205.slot];exact (BitVec.ofNat_add (low e+8) 72).symm
  have h209 : Ready e a s209 209 := h205.move pc205 l205 fp205 df205 m205 .rsp r205 slot
  generalize st209 : step i209 s209 = s211
  obtain ⟨pc209,l209,fp209,df209,m209,sp209,x209,r209⟩ := exec209 h209.live st209.symm
  have p209 := single ha h209 i209 rfl (by decide) (by decide) st209.symm (xs := [rd (low e+80) 8]) (by change [DataAccess.mk false (s209.regs.get .rsp) 8] = _;rw [h209.slot];rfl)
  have slot209 : s211.regs.get .rsp = sp e 211 := by
    rw [sp209,h209.slot]
    exact (BitVec.ofNat_add (low e+80) 8).symm
  have h211 : Ready e a s211 211 := h209.push pc209 l209 fp209 df209 slot209
    (by unfold Frame;rw [m209];exact h209.frame)
  have val209 : s211.regs.get .r15 = e.cpu.regs.get .r15 := by
    have loc : s209.regs.get .rsp = addr (low e+80) := h209.slot
    rw [x209,loc,m205]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 80) (by decide))).trans (saved 5 (by decide))
  generalize st211 : step i211 s211 = s213
  obtain ⟨pc211,l211,fp211,df211,m211,sp211,x211,r211⟩ := exec211 h211.live st211.symm
  have p211 := single ha h211 i211 rfl (by decide) (by decide) st211.symm (xs := [rd (low e+88) 8]) (by change [DataAccess.mk false (s211.regs.get .rsp) 8] = _;rw [h211.slot];rfl)
  have slot211 : s213.regs.get .rsp = sp e 213 := by
    rw [sp211,h211.slot]
    exact (BitVec.ofNat_add (low e+88) 8).symm
  have h213 : Ready e a s213 213 := h211.push pc211 l211 fp211 df211 slot211
    (by unfold Frame;rw [m211];exact h211.frame)
  have val211 : s213.regs.get .r14 = e.cpu.regs.get .r14 := by
    have loc : s211.regs.get .rsp = addr (low e+88) := h211.slot
    rw [x211,loc,m209,m205]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 88) (by decide))).trans (saved 4 (by decide))
  generalize st213 : step i213 s213 = s215
  obtain ⟨pc213,l213,fp213,df213,m213,sp213,x213,r213⟩ := exec213 h213.live st213.symm
  have p213 := single ha h213 i213 rfl (by decide) (by decide) st213.symm (xs := [rd (low e+96) 8]) (by change [DataAccess.mk false (s213.regs.get .rsp) 8] = _;rw [h213.slot];rfl)
  have slot213 : s215.regs.get .rsp = sp e 215 := by
    rw [sp213,h213.slot]
    exact (BitVec.ofNat_add (low e+96) 8).symm
  have h215 : Ready e a s215 215 := h213.push pc213 l213 fp213 df213 slot213
    (by unfold Frame;rw [m213];exact h213.frame)
  have val213 : s215.regs.get .r13 = e.cpu.regs.get .r13 := by
    have loc : s213.regs.get .rsp = addr (low e+96) := h213.slot
    rw [x213,loc,m211,m209,m205]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 96) (by decide))).trans (saved 3 (by decide))
  generalize st215 : step i215 s215 = s217
  obtain ⟨pc215,l215,fp215,df215,m215,sp215,x215,r215⟩ := exec215 h215.live st215.symm
  have p215 := single ha h215 i215 rfl (by decide) (by decide) st215.symm (xs := [rd (low e+104) 8]) (by change [DataAccess.mk false (s215.regs.get .rsp) 8] = _;rw [h215.slot];rfl)
  have slot215 : s217.regs.get .rsp = sp e 217 := by
    rw [sp215,h215.slot]
    exact (BitVec.ofNat_add (low e+104) 8).symm
  have h217 : Ready e a s217 217 := h215.push pc215 l215 fp215 df215 slot215
    (by unfold Frame;rw [m215];exact h215.frame)
  have val215 : s217.regs.get .r12 = e.cpu.regs.get .r12 := by
    have loc : s215.regs.get .rsp = addr (low e+104) := h215.slot
    rw [x215,loc,m213,m211,m209,m205]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 104) (by decide))).trans (saved 2 (by decide))
  generalize st217 : step i217 s217 = s218
  obtain ⟨pc217,l217,fp217,df217,m217,sp217,x217,r217⟩ := exec217 h217.live st217.symm
  have p217 := single ha h217 i217 rfl (by decide) (by decide) st217.symm (xs := [rd (low e+112) 8]) (by change [DataAccess.mk false (s217.regs.get .rsp) 8] = _;rw [h217.slot];rfl)
  have slot217 : s218.regs.get .rsp = sp e 218 := by
    rw [sp217,h217.slot]
    exact (BitVec.ofNat_add (low e+112) 8).symm
  have h218 : Ready e a s218 218 := h217.push pc217 l217 fp217 df217 slot217
    (by unfold Frame;rw [m217];exact h217.frame)
  have val217 : s218.regs.get .rbp = e.cpu.regs.get .rbp := by
    have loc : s217.regs.get .rsp = addr (low e+112) := h217.slot
    rw [x217,loc,m215,m213,m211,m209,m205]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 112) (by decide))).trans (saved 1 (by decide))
  generalize st218 : step i218 s218 = s219
  obtain ⟨pc218,l218,fp218,df218,m218,sp218,x218,r218⟩ := exec218 h218.live st218.symm
  have p218 := single ha h218 i218 rfl (by decide) (by decide) st218.symm (xs := [rd (low e+120) 8]) (by change [DataAccess.mk false (s218.regs.get .rsp) 8] = _;rw [h218.slot];rfl)
  have slot218 : s219.regs.get .rsp = sp e 219 := by
    rw [sp218,h218.slot]
    change addr (low e+120) + 8#64 = e.cpu.regs.get .rsp
    rw [lowAddr ha,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have h219 : Ready e a s219 219 := h218.push pc218 l218 fp218 df218 slot218
    (by unfold Frame;rw [m218];exact h218.frame)
  have val218 : s219.regs.get .rbx = e.cpu.regs.get .rbx := by
    have loc : s218.regs.get .rsp = addr (low e+120) := h218.slot
    rw [x218,loc,m217,m215,m213,m211,m209,m205]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 120) (by decide))).trans (saved 0 (by decide))
  refine ⟨_,h219,((((((p205.join p209).join p211).join p213).join p215).join p217).join p218),by rw [m218,m217,m215,m213,m211,m209,m205],?_,?_⟩
  · rw [r218 _ (by decide) (by decide),r217 _ (by decide) (by decide),r215 _ (by decide) (by decide),r213 _ (by decide) (by decide),r211 _ (by decide) (by decide),r209 _ (by decide) (by decide),r205 _ (by decide)]
  · intro g hg
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [val218]
    · rw [r218 _ (by decide) (by decide),val217]
    · rw [r218 _ (by decide) (by decide),r217 _ (by decide) (by decide),val215]
    · rw [r218 _ (by decide) (by decide),r217 _ (by decide) (by decide),r215 _ (by decide) (by decide),val213]
    · rw [r218 _ (by decide) (by decide),r217 _ (by decide) (by decide),r215 _ (by decide) (by decide),r213 _ (by decide) (by decide),val211]
    · rw [r218 _ (by decide) (by decide),r217 _ (by decide) (by decide),r215 _ (by decide) (by decide),r213 _ (by decide) (by decide),r211 _ (by decide) (by decide),val209]


def recover (e : Env) := restoreLog e ++ [entry e 219 i219]
def retAcc (e : Env) : List DataAccess := restoreAcc e ++ [⟨false,e.cpu.regs.get .rsp,8⟩]
theorem finish (ha : admitted e m a) (h : Ready e a s 205) (saved : Saved e s.mem.read) :
    ∃ f, Run e.fetch s (recover e) f ∧ closes 0 (recover e) = true ∧ machine.returned e f ∧ f.ms = none ∧
      Frame e a f ∧ f.mem = s.mem ∧ f.regs.get .rax = s.regs.get .rax ∧
      accessList (obs s (recover e)) = retAcc e ∧ calls e (obs s (recover e)) = [] ∧
      ∀ x ∈ obs s (recover e), shallow e x.1 := by
  obtain ⟨t,g,path,mem,rax,held⟩ := restore ha h saved
  have top : t.regs.get .rsp = e.cpu.regs.get .rsp := g.slot
  have same : t.mem.readSize .q (t.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [top]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    have small : j < 8 := hj
    have z := room ha
    have addrEq : (e.cpu.regs.get .rsp + addr j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega)]
    have within : stack e (e.cpu.regs.get .rsp + addr j) := by rw [stackWithin ha,Within,addrEq];omega
    exact g.frame _ (ha.2.1.stackApart _ within).2.2 (by rw [localArea,Within,addrEq];omega)
  have can : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true := by rw [same];exact ha.2.1.returnCanonical
  let f := step i219 t
  have last : Run e.fetch t [entry e 219 i219] f := by
    unfold entry
    rw [← g.pc]
    exact .step g.live (getOp ha.1 (g.loaded ha).1 g.pc rfl (by decide)) (.nil _)
  obtain ⟨live,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 t g.live can
  have plat : platform f = platform t := by
    have hlive : t.stopped = false := by simp [Cpu.stopped,g.live]
    simp [f,i219,X86.step,Op.lockIllegal,Cpu.readMem,hlive,can]
    rfl

  have ret : Returned e f := by
    refine ⟨pcf.trans same,spf.trans (congrArg (· + 8) top),?_,dff.trans g.df⟩
    intro r hr
    exact (gf r (by intro eq;subst r;simp [sysvCalleeSaved] at hr)).trans (held r hr)
  have observed : obs s (recover e) = obs s (restoreLog e) ++ [(t,i219)] := path.observed [entry e 219 i219]
  refine ⟨f,path.run.append last,rfl,⟨ret,plat.trans g.fp⟩,live,
    by unfold Frame;rw [show f.mem = t.mem from mf];exact g.frame,
    (show f.mem = t.mem from mf).trans mem,(gf .rax (by decide)).trans rax,?_,rfl,?_⟩
  · rw [observed]
    have eq := path.accesses
    unfold accessList at *
    rw [List.flatMap_append,eq,retAcc,← top]
    rfl
  · rw [observed]
    intro x hx
    rcases List.mem_append.mp hx with pre|last
    · exact path.sp x pre
    · obtain rfl := List.mem_singleton.mp last
      exact g.shallow ha




end Lantern.X86_64.ComputeCommittee

import LanternProofs.X86_64.AppMetObs.Invoke
namespace Lantern.X86_64.AppMetObs

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppMetObs Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

open Lantern.Proofs.X86_64.lantern_metrics_observe
  (linkedCode instructions Placement path footprint pathPublic footprintPublic pathNoCalls
   pathCloses pathLength chosenPublic replay footprintPermitted)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

def adjust (s : Cpu) (increase : Bool) (old : Val) : Cpu :=
  if increase then setSp (s.setFlags (Flags.add .q old 8 s.flags)) (old + 8) 4
  else setSp (s.setFlags (Flags.sub .q old 8 s.flags)) (old - 8) 4

theorem reserveStep (s : Cpu) (h : s.ms = none) :
    X86.step i0 s = adjust s false (s.regs.get .rsp) := by
  simp [X86.step, Cpu.stopped, h, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Flags.subResult, getReg_q, adjust, setSp, put]

theorem releaseStep (s : Cpu) (h : s.ms = none) :
    X86.step i5 s = adjust s true (s.regs.get .rsp) := by
  simp [X86.step, Cpu.stopped, h, i5, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Flags.addResult, getReg_q, adjust, setSp, put]

def leave (e : Env) : Log := [(e.base+addr 9,i5),(e.base+addr 13,i6)]

theorem exitPath (ha : admitted e m a) (h : At e s 9 s.mem) (fr : Frame e a s.mem)
    (keep : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (result : spec.result m a (s.regs.get .rax).toNat s.mem.read) :
    Runs e m a s (leave e) [⟨false,sp e,8⟩] [] := by
  let pre := adjust s true (slot e 8)
  have loaded : bytesLoaded (imageBytes (displacement e a)) e.base s.mem :=
    preserveLoaded ha (fun q hq => fr.outside q (fun hw => ha.2.dataApart q hw hq)
      (fun hs => (ha.2.stackApart q hs).1 hq)) (loadBytes ha)
  have next : step i5 s = pre := by rw [releaseStep _ h.live,h.sp]
  have pc : pre.rip = e.base + addr 13 := by
    change s.rip + addr 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have before : pre.regs.get .rsp = sp e := by
    change (put (s.setFlags _) .rsp (slot e 8 + 8) 4).regs.get .rsp = _
    rw [putRegSame];unfold slot;bv_omega
  have same (g : GPR) (hg : g ≠ .rsp) : pre.regs.get g = s.regs.get g :=
    putRegOther _ _ _ _ _ hg
  let final := returned pre (retAddr e)
  have last : step i6 pre = final :=
    retStep pre h.live _ (by rw [before];exact fr.word) ha.2.returnCanonical
  have preserved : machine.returned e final := by
    refine ⟨⟨rfl, ?_, ?_, h.df.trans ha.2.direction⟩, h.fp⟩
    · exact (setRegSame pre .rsp _).trans (congrArg (· + 8) before)
    · intro g member
      have rg : g ≠ .rsp := by intro eq;subst g;simp [sysvCalleeSaved] at member
      exact (setRegOther _ _ _ _ rg).trans ((same _ rg).trans (keep g member))
  have value : final.regs.get .rax = s.regs.get .rax :=
    (setRegOther pre .rsp .rax (pre.regs.get .rsp + 8) (by decide)).trans (same .rax (by decide))
  refine (prepend ha h.live h.pc loaded (op:=i5) rfl (by decide) next.symm rfl rfl rfl
    (items:=[]) rfl (heightAt h.sp (by decide))) (rest:=[(e.base+addr 13,i6)])
    (acc:=[⟨false,sp e,8⟩]) ?_
  refine ⟨final,?_,rfl,preserved,?_,?_,?_,rfl,?_⟩
  · rw [← pc, ← last]
    exact .step h.live (encodedFetch ha.1 (s:=pre) (i:=i6) loaded pc rfl
      (by rw [bodySize]; decide)) (.nil _)
  · rw [value];exact result
  · exact fun q hw hs => (fr.outside q hw hs).trans (ha.2.memory q)
  · change [DataAccess.mk false (pre.regs.get .rsp) 8] = _
    rw [before]
  · intro x hx
    change x ∈ [(pre,i6)] at hx
    rw [List.mem_singleton.mp hx]
    exact heightAt (n:=0) (by simpa [slot] using before) (by decide)

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0)::callPath e m a (leave e)

def accesses (e : Env) (m : Memory) (a : Args) := callData e m a [⟨false,sp e,8⟩]

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) ["lantern_metrics_observe"] := by
  let u := adjust e.cpu false (sp e)
  have eq : step i0 e.cpu = u := reserveStep _ ha.2.live
  have pc : e.cpu.rip = e.base + addr 0 := by simpa using pcStart ha
  have hu : At e u 4 e.cpu.mem :=
    ⟨by change e.cpu.rip + addr 4 = _;rw [pcStart ha],putRegSame _ _ _ _,ha.2.live,rfl,rfl,rfl⟩
  have k (g : GPR) (hg : g ≠ .rsp) : u.regs.get g = e.cpu.regs.get g := putRegOther _ _ _ _ _ hg
  obtain ⟨t,ht,fr,saved,res,call⟩ := invoke ha he hu
    ((k _ (by decide)).trans (ha.2.argValues 0 (by change 0 < 3;decide)))
    ((k _ (by decide)).trans (ha.2.argValues 1 (by change 1 < 3;decide)))
    ((k _ (by decide)).trans (ha.2.argValues 2 (by change 2 < 3;decide)))
  have endPath := exitPath ha ht fr (by
    intro g hg
    exact (saved g hg).trans (k g (by intro eq;subst g;simp [sysvCalleeSaved] at hg))) res
  have w0 := prepend ha ha.2.live pc (loadBytes ha) (op:=i0) rfl (by decide) eq.symm rfl rfl rfl
    (items:=[]) rfl (heightAt (n:=0) (by simp [slot,sp]) (by decide))
  exact w0 (call endPath)

end Lantern.X86_64.AppMetObs

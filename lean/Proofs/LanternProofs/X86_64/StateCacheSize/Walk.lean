import LanternProofs.X86_64.StateCacheSize.Invoke
namespace Lantern.X86_64.StateCacheSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCacheSize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

def adjust (s : Cpu) (increase : Bool) (old : Val) : Cpu :=
  if increase then setSp (s.setFlags (Flags.add .q old 24 s.flags)) (old + 24) 4
  else setSp (s.setFlags (Flags.sub .q old 24 s.flags)) (old - 24) 4

theorem reserveStep (s : Cpu) (h : s.ms = none) :
    X86.step i0 s = adjust s false (s.regs.get .rsp) := by
  simp [X86.step, Cpu.stopped, h, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Flags.subResult, getReg_q, adjust, setSp, put]

theorem releaseStep (s : Cpu) (h : s.ms = none) :
    X86.step i5 s = adjust s true (s.regs.get .rsp) := by
  simp [X86.step, Cpu.stopped, h, i5, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Flags.addResult, getReg_q, adjust, setSp, put]

theorem i1Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i1 s) :
    At e b (i+3) mem ∧
    b.regs.get .rdx = (s.regs.get .rsi) ∧
    ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 3 = e.base + addr (i+3) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i1,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_⟩
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i2Write {mem : Mem} (a : Args)
    (h : At e s 7 mem) (hb : b = step (i2 (displacement e a)) s) :
    At e b (7+7) mem ∧
    b.regs.get .rsi = addr a.table ∧
    ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 7 = e.base + addr (7+7) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i2,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · change s.rip + 7#64 + displacement e a = _
    rw [h.pc,displacement];bv_omega
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

theorem i3Write {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+2) mem ∧
    b.regs.get .rcx = 0 ∧
    ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have pc : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  rw [hb]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.addResult,Flags.subResult]
  refine ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,?_,?_⟩
  · simp [Cpu.setReg,Value.writeView,Cpu.getReg,Value.trunc,Regs.get_set_same,show Size.d.mask = 4294967295 from rfl] <;> simp [BitVec.and_assoc]
  intro g hg; cases g <;> first | rfl | exact (hg rfl).elim

def leave (e : Env) : Log := [(e.base+addr 21,i5),(e.base+addr 25,i6)]

theorem exitPath (ha : admitted e m a) (h : At e s 21 s.mem) (fr : Frame e a s.mem)
    (keep : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (result : spec.result m a (s.regs.get .rax).toNat s.mem.read) :
    Runs e m a s (leave e) [⟨false,sp e,8⟩] [] := by
  let pre := adjust s true (slot e 24)
  have loaded : bytesLoaded (imageBytes (displacement e a)) e.base s.mem :=
    preserveLoaded ha (fun q hq => fr.outside q (fun hw => ha.2.dataApart q hw hq)
      (fun hs => (ha.2.stackApart q hs).1 hq)) (loadBytes ha)
  have next : step i5 s = pre := by rw [releaseStep _ h.live,h.sp]
  have pc : pre.rip = e.base + addr 25 := by
    change s.rip + addr 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have before : pre.regs.get .rsp = sp e := by
    change (put (s.setFlags _) .rsp (slot e 24 + 24) 4).regs.get .rsp = _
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
    (items:=[]) rfl (heightAt h.sp (by decide))) (rest:=[(e.base+addr 25,i6)])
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

def trace (e : Env) (a : Args) : Log :=
  (e.base+addr 0,i0)::(e.base+addr 4,i1)::(e.base+addr 7,i2 (displacement e a))::
  (e.base+addr 14,i3)::callPath e a (leave e)

def accesses (e : Env) (a : Args) := callData e a [⟨false,sp e,8⟩]

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e a) (accesses e a) ["lantern_sr_layout"] := by
  let u := adjust e.cpu false (sp e)
  have eq : step i0 e.cpu = u := reserveStep _ ha.2.live
  have pc : e.cpu.rip = e.base + addr 0 := by simpa using pcStart ha
  have hu : At e u 4 e.cpu.mem :=
    ⟨by change e.cpu.rip + addr 4 = _;rw [pcStart ha],putRegSame _ _ _ _,ha.2.live,rfl,rfl,rfl⟩
  have k (g : GPR) (hg : g ≠ .rsp) : u.regs.get g = e.cpu.regs.get g := putRegOther _ _ _ _ _ hg
  obtain ⟨b,hb⟩ : ∃ b, b = step i1 u := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step (i2 (displacement e a)) b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step i3 c := ⟨_,rfl⟩
  obtain ⟨h1,out,k1⟩ := i1Write hu hb
  obtain ⟨h2,ptr,k2⟩ := i2Write a h1 hc
  obtain ⟨h3,zero,k3⟩ := i3Write h2 hd
  obtain ⟨t,ht,fr,saved,res,call⟩ := invoke ha he h3
    ((k3 _ (by decide)).trans ((k2 _ (by decide)).trans ((k1 _ (by decide)).trans
      ((k _ (by decide)).trans (ha.2.argValues 0 (by simp [argsList]))))))
    ((k3 _ (by decide)).trans ptr)
    ((k3 _ (by decide)).trans ((k2 _ (by decide)).trans (out.trans
      ((k _ (by decide)).trans (ha.2.argValues 1 (by simp [argsList])))))) zero
  have endPath := exitPath ha ht fr (by
    intro g hg
    rw [saved g hg]
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [k3 _ (by decide),k2 _ (by decide),
      k1 _ (by decide),k _ (by decide)]) res
  have w0 := prepend ha ha.2.live pc (loadBytes ha) (op:=i0) rfl (by decide) eq.symm rfl rfl rfl
    (items:=[]) rfl (heightAt (n:=0) (by simp [slot,sp]) (by decide))
  have w1 := prepend ha hu.live hu.pc (loadBytes ha) (op:=i1) rfl (by decide) hb rfl rfl rfl
    (items:=[]) rfl (heightAt hu.sp (by decide))
  have w2 := prepend ha h1.live h1.pc (by rw [h1.memory];exact loadBytes ha)
    (op:=i2 (displacement e a)) rfl (by change 7+7 ≤ 26;decide) hc rfl rfl rfl
    (items:=[]) rfl (heightAt h1.sp (by decide))
  have w3 := prepend ha h2.live h2.pc (by rw [h2.memory];exact loadBytes ha)
    (op:=i3) rfl (by decide) hd rfl rfl rfl (items:=[]) rfl (heightAt h2.sp (by decide))
  exact w0 (w1 (w2 (w3 (call endPath))))

end Lantern.X86_64.StateCacheSize

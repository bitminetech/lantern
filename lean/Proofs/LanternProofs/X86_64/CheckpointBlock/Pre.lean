import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.CheckpointBlock.Before


namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

theorem moveFrame {sp : Val} (g : Bool) (e : Contract.Env) (h : sp = bp g e) :
    sp - 8#64 = low g e + addr 0 := by rw [h,bp];simp [addr];bv_omega

theorem preStack (g : Bool) (e : Contract.Env) :
    e.cpu.regs.get .rsp - addr (depth g - 16) = bp g e := by
  unfold bp low addr
  cases g <;> simp [depth] <;> bv_omega

theorem pcAdd {u b : Val} {i : Nat} (h : u = b + addr i) (n : Nat) :
    u + addr n = b + addr (i+n) := by rw [h,BitVec.add_assoc,← BitVec.ofNat_add]

theorem callNameOk (e : Contract.Env) (s : Cpu) (d c : Val)
    (eq : s.rip + 5#64 + d = c) (nm : e.calleeName c = "lantern_ancestor") :
    calls e [(s,f27 d)] = ["lantern_ancestor"] := by
  change [e.calleeName (s.rip + 5#64 + d)] = _
  rw [eq,nm]

def early (g : Bool) (e : Contract.Env) : Log :=
  if g then [(e.base + addr 0,t0),
    (e.base + addr 4,t4),
    (e.base + addr 7,t7),
    (e.base + addr 10,t10),
    (e.base + addr 14,t14),
    (e.base + addr 37,t37)] else
    [(e.base + addr 0,f0),
    (e.base + addr 4,f4),
    (e.base + addr 7,f7),
    (e.base + addr 10,f10),
    (e.base + addr 14,f14),
    (e.base + addr 37,f37)]
structure Bad (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr 42
  sp : s.regs.get .rsp = bp g e
  df : s.flags.df = false
  fp : floatingState s = floatingState e.cpu
  save : Saved e s
  status : s.regs.get .rax = 4
  cells : Frame g e m s.mem []
  chunk : Chunk g e e.cpu s (early g e) [⟨false,addr a.slot,8⟩] []


theorem overtrue (h : Layout true e a c) (v : Valid e m a) (he : Entry m a)
    (test : high m a ≠ 0) :
    ∃ s, Bad true e m a s := by
  have ep : a.preset = .minimal := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
  let s0 := e.cpu
  have fr0 := Frame.start h v
  have live0 : s0.ms = none := v.live
  have keep0 : Saved e s0 := fun _ _ => rfl
  have pc0 : s0.rip = e.base + addr 0 := by simpa [s0,h.entry] using v.pc
  have in0 : s0.regs.get .rdi = addr a.store := v.argValues 0 (by simp [argsList])
  have in1 : s0.regs.get .rsi = addr a.node := v.argValues 1 (by simp [argsList])
  have in2 : s0.regs.get .rdx = addr a.slot := v.argValues 2 (by simp [argsList])
  have in3 : s0.regs.get .rcx = addr a.out := v.argValues 3 (by simp [argsList])
  obtain ⟨s4,eq0⟩ : ∃ t, t = X86.step (t0) s0 := ⟨_,rfl⟩
  have facts0 := step_sub_rsp s0 live0
  try dsimp only at facts0
  erw [← eq0] at facts0
  obtain ⟨live4,fp4,mem4,ip4,df4,val4,reg4⟩ := facts0
  have keep4 : Saved e s4 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep0 reg4
  have pc4 : s4.rip = e.base + addr 4 := ip4.trans (pcAdd pc0 4)
  have sp4 : s4.regs.get .rsp = bp true e := val4.trans (preStack true e)
  have fr4 := fr0
  erw [← mem4] at fr4
  have c0 := single (off := 0) (i := t0) (s := s0) h v (Frame.clean v fr0) pc0
    rfl (by change 4 ≤ len true;decide) live0 eq0 (atTop e true) [] [] rfl rfl
  have rdi4 := (reg4 .rdi (by decide)).trans in0
  have rsi4 := (reg4 .rsi (by decide)).trans in1
  have rdx4 := (reg4 .rdx (by decide)).trans in2
  have rcx4 := (reg4 .rcx (by decide)).trans in3
  obtain ⟨s7,eq4⟩ : ∃ t, t = X86.step (t4) s4 := ⟨_,rfl⟩
  have facts4 := loadBase s4 .rdx .rdx 0 3 live4
  try dsimp only at facts4
  erw [← eq4] at facts4
  obtain ⟨live7,fp7,mem7,ip7,df7,val7,reg7⟩ := facts4
  have keep7 : Saved e s7 := saveOther (r := .rdx) (by simp [sysvCalleeSaved]) keep4 reg7
  have pc7 : s7.rip = e.base + addr 7 := ip7.trans (pcAdd pc4 3)
  have sp7 : s7.regs.get .rsp = bp true e := (reg7 .rsp (by decide)).trans sp4
  have fr7 := fr4
  erw [← mem7] at fr7
  have c4 := single (off := 4) (i := t4) (s := s4) h v (Frame.clean v fr4) pc4
    rfl (by change 7 ≤ len true;decide) live4 eq4 (by rw [sp4];exact atFrame _ _) [⟨false,addr a.slot,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,t4,Ea.addr,Ea.offset,rdx4]) rfl
  have rdi7 := (reg7 .rdi (by decide)).trans rdi4
  have rsi7 := (reg7 .rsi (by decide)).trans rsi4
  have rdx7 : s7.regs.get .rdx = addr (u64At m a.slot) := by
    rw [val7,rdx4,show addr a.slot + 0 = addr a.slot by simp]
    exact inputLoad h v fr4 (he.slotFit) (fun _ w => .inr (.inr w))
  have rcx7 := (reg7 .rcx (by decide)).trans rcx4
  obtain ⟨s10,eq7⟩ : ∃ t, t = X86.step (t7) s7 := ⟨_,rfl⟩
  have facts7 := step_f7 s7 live7
  try dsimp only at facts7
  erw [← eq7] at facts7
  obtain ⟨live10,fp10,mem10,ip10,df10,val10,reg10⟩ := facts7
  have keep10 : Saved e s10 := saveOther (r := .rax) (by simp [sysvCalleeSaved]) keep7 reg10
  have pc10 : s10.rip = e.base + addr 10 := ip10.trans (pcAdd pc7 3)
  have sp10 : s10.regs.get .rsp = bp true e := (reg10 .rsp (by decide)).trans sp7
  have fr10 := fr7
  erw [← mem10] at fr10
  have c7 := single (off := 7) (i := t7) (s := s7) h v (Frame.clean v fr7) pc7
    rfl (by change 10 ≤ len true;decide) live7 eq7 (by rw [sp7];exact atFrame _ _) [] [] rfl rfl
  have rdi10 := (reg10 .rdi (by decide)).trans rdi7
  have rsi10 := (reg10 .rsi (by decide)).trans rsi7
  have rdx10 := (reg10 .rdx (by decide)).trans rdx7
  have rcx10 := (reg10 .rcx (by decide)).trans rcx7
  have rax10 : s10.regs.get .rax = addr (target m a) := val10.trans rdx7
  obtain ⟨s14,eq10⟩ : ∃ t, t = X86.step (t10) s10 := ⟨_,rfl⟩
  have facts10 := step_i6 a.preset s10 live10
  try dsimp only at facts10
  rw [show i6 a.preset = t10 by rw [ep];rfl,← eq10] at facts10
  obtain ⟨live14,fp14,mem14,ip14,df14,zf14,val14,reg14⟩ := facts10
  have keep14 : Saved e s14 := saveOther (r := .rax) (by simp [sysvCalleeSaved]) keep10 reg14
  have pc14 : s14.rip = e.base + addr 14 := ip14.trans (pcAdd pc10 4)
  have sp14 : s14.regs.get .rsp = bp true e := (reg14 .rsp (by decide)).trans sp10
  have fr14 := fr10
  erw [← mem14] at fr14
  have c10 := single (off := 10) (i := t10) (s := s10) h v (Frame.clean v fr10) pc10
    rfl (by change 14 ≤ len true;decide) live10 eq10 (by rw [sp10];exact atFrame _ _) [] [] rfl rfl
  have rdi14 := (reg14 .rdi (by decide)).trans rdi10
  have rsi14 := (reg14 .rsi (by decide)).trans rsi10
  have rdx14 := (reg14 .rdx (by decide)).trans rdx10
  have rcx14 := (reg14 .rcx (by decide)).trans rcx10
  have jump14 : (if Cc.eval .ne s14.flags then s14.rip + 2#64 + 21#64 else s14.rip + 2#64) =
      e.base + addr 37 := by
    change (if !s14.flags.zf then _ else _) = _
    rw [zf14,rax10,highWord,pc14]
    simp [addr,BitVec.ofNat_add,BitVec.add_assoc,show addr (high m a) ≠ 0#64 from highNe test]
  have can14 := bytesLoaded_canonical_at (loadParent h v (Frame.clean v fr14)) 37
    (by rw [linkedSize];decide)
  obtain ⟨s37,eq14⟩ : ∃ t, t = X86.step (t14) s14 := ⟨_,rfl⟩
  have facts14 := c_step_jcc s14 .ne 21#64 2 live14 (by erw [jump14];exact can14)
  try dsimp only at facts14
  erw [← eq14] at facts14
  obtain ⟨live37,fp37,mem37,ip37,df37,reg37⟩ := facts14
  have keep37 : Saved e s37 := by intro r hr; rw [reg37]; exact keep14 r hr
  have pc37 := ip37.trans jump14
  have sp37 : s37.regs.get .rsp = bp true e := by rw [reg37];exact sp14
  have fr37 := fr14
  erw [← mem37] at fr37
  have c14 := single (off := 14) (i := t14) (s := s14) h v (Frame.clean v fr14) pc14
    rfl (by change 16 ≤ len true;decide) live14 eq14 (by rw [sp14];exact atFrame _ _) [] [] rfl rfl
  have rdi37 := (congrArg (fun regs : _ => X86.Regs.get regs .rdi) reg37).trans rdi14
  have rsi37 := (congrArg (fun regs : _ => X86.Regs.get regs .rsi) reg37).trans rsi14
  have rdx37 := (congrArg (fun regs : _ => X86.Regs.get regs .rdx) reg37).trans rdx14
  have rcx37 := (congrArg (fun regs : _ => X86.Regs.get regs .rcx) reg37).trans rcx14
  obtain ⟨s42,eq37⟩ : ∃ t, t = X86.step (t37) s37 := ⟨_,rfl⟩
  have facts37 := step_f37 s37 live37
  try dsimp only at facts37
  erw [← eq37] at facts37
  obtain ⟨live42,fp42,mem42,ip42,df42,val42,reg42⟩ := facts37
  have keep42 : Saved e s42 := saveOther (r := .rax) (by simp [sysvCalleeSaved]) keep37 reg42
  have pc42 : s42.rip = e.base + addr 42 := ip42.trans (pcAdd pc37 5)
  have sp42 : s42.regs.get .rsp = bp true e := (reg42 .rsp (by decide)).trans sp37
  have fr42 := fr37
  erw [← mem42] at fr42
  have c37 := single (off := 37) (i := t37) (s := s37) h v (Frame.clean v fr37) pc37
    rfl (by change 42 ≤ len true;decide) live37 eq37 (by rw [sp37];exact atFrame _ _) [] [] rfl rfl
  have rdi42 := (reg42 .rdi (by decide)).trans rdi37
  have rsi42 := (reg42 .rsi (by decide)).trans rsi37
  have rdx42 := (reg42 .rdx (by decide)).trans rdx37
  have rcx42 := (reg42 .rcx (by decide)).trans rcx37
  refine ⟨s42,live42,pc42,sp42,?_,?_,keep42,val42,fr42,?_⟩
  · rw [df42,df37,df14,df10,df7,df4];exact v.direction
  · rw [fp42,fp37,fp14,fp10,fp7,fp4]
  · exact c0.join (c4.join (c7.join (c10.join (c14.join (c37)))))

theorem overfalse (h : Layout false e a c) (v : Valid e m a) (he : Entry m a)
    (test : high m a ≠ 0) :
    ∃ s, Bad false e m a s := by
  have ep : a.preset = .mainnet := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
  let s0 := e.cpu
  have fr0 := Frame.start h v
  have live0 : s0.ms = none := v.live
  have keep0 : Saved e s0 := fun _ _ => rfl
  have pc0 : s0.rip = e.base + addr 0 := by simpa [s0,h.entry] using v.pc
  have in0 : s0.regs.get .rdi = addr a.store := v.argValues 0 (by simp [argsList])
  have in1 : s0.regs.get .rsi = addr a.node := v.argValues 1 (by simp [argsList])
  have in2 : s0.regs.get .rdx = addr a.slot := v.argValues 2 (by simp [argsList])
  have in3 : s0.regs.get .rcx = addr a.out := v.argValues 3 (by simp [argsList])
  obtain ⟨s4,eq0⟩ : ∃ t, t = X86.step (f0) s0 := ⟨_,rfl⟩
  have facts0 := step_sub_rsp s0 live0
  try dsimp only at facts0
  erw [← eq0] at facts0
  obtain ⟨live4,fp4,mem4,ip4,df4,val4,reg4⟩ := facts0
  have keep4 : Saved e s4 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep0 reg4
  have pc4 : s4.rip = e.base + addr 4 := ip4.trans (pcAdd pc0 4)
  have sp4 : s4.regs.get .rsp = bp false e := val4.trans (preStack false e)
  have fr4 := fr0
  erw [← mem4] at fr4
  have c0 := single (off := 0) (i := f0) (s := s0) h v (Frame.clean v fr0) pc0
    rfl (by change 4 ≤ len false;decide) live0 eq0 (atTop e false) [] [] rfl rfl
  have rdi4 := (reg4 .rdi (by decide)).trans in0
  have rsi4 := (reg4 .rsi (by decide)).trans in1
  have rdx4 := (reg4 .rdx (by decide)).trans in2
  have rcx4 := (reg4 .rcx (by decide)).trans in3
  obtain ⟨s7,eq4⟩ : ∃ t, t = X86.step (f4) s4 := ⟨_,rfl⟩
  have facts4 := loadBase s4 .rdx .rdx 0 3 live4
  try dsimp only at facts4
  erw [← eq4] at facts4
  obtain ⟨live7,fp7,mem7,ip7,df7,val7,reg7⟩ := facts4
  have keep7 : Saved e s7 := saveOther (r := .rdx) (by simp [sysvCalleeSaved]) keep4 reg7
  have pc7 : s7.rip = e.base + addr 7 := ip7.trans (pcAdd pc4 3)
  have sp7 : s7.regs.get .rsp = bp false e := (reg7 .rsp (by decide)).trans sp4
  have fr7 := fr4
  erw [← mem7] at fr7
  have c4 := single (off := 4) (i := f4) (s := s4) h v (Frame.clean v fr4) pc4
    rfl (by change 7 ≤ len false;decide) live4 eq4 (by rw [sp4];exact atFrame _ _) [⟨false,addr a.slot,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f4,Ea.addr,Ea.offset,rdx4]) rfl
  have rdi7 := (reg7 .rdi (by decide)).trans rdi4
  have rsi7 := (reg7 .rsi (by decide)).trans rsi4
  have rdx7 : s7.regs.get .rdx = addr (u64At m a.slot) := by
    rw [val7,rdx4,show addr a.slot + 0 = addr a.slot by simp]
    exact inputLoad h v fr4 (he.slotFit) (fun _ w => .inr (.inr w))
  have rcx7 := (reg7 .rcx (by decide)).trans rcx4
  obtain ⟨s10,eq7⟩ : ∃ t, t = X86.step (f7) s7 := ⟨_,rfl⟩
  have facts7 := step_f7 s7 live7
  try dsimp only at facts7
  erw [← eq7] at facts7
  obtain ⟨live10,fp10,mem10,ip10,df10,val10,reg10⟩ := facts7
  have keep10 : Saved e s10 := saveOther (r := .rax) (by simp [sysvCalleeSaved]) keep7 reg10
  have pc10 : s10.rip = e.base + addr 10 := ip10.trans (pcAdd pc7 3)
  have sp10 : s10.regs.get .rsp = bp false e := (reg10 .rsp (by decide)).trans sp7
  have fr10 := fr7
  erw [← mem10] at fr10
  have c7 := single (off := 7) (i := f7) (s := s7) h v (Frame.clean v fr7) pc7
    rfl (by change 10 ≤ len false;decide) live7 eq7 (by rw [sp7];exact atFrame _ _) [] [] rfl rfl
  have rdi10 := (reg10 .rdi (by decide)).trans rdi7
  have rsi10 := (reg10 .rsi (by decide)).trans rsi7
  have rdx10 := (reg10 .rdx (by decide)).trans rdx7
  have rcx10 := (reg10 .rcx (by decide)).trans rcx7
  have rax10 : s10.regs.get .rax = addr (target m a) := val10.trans rdx7
  obtain ⟨s14,eq10⟩ : ∃ t, t = X86.step (f10) s10 := ⟨_,rfl⟩
  have facts10 := step_i6 a.preset s10 live10
  try dsimp only at facts10
  rw [show i6 a.preset = f10 by rw [ep];rfl,← eq10] at facts10
  obtain ⟨live14,fp14,mem14,ip14,df14,zf14,val14,reg14⟩ := facts10
  have keep14 : Saved e s14 := saveOther (r := .rax) (by simp [sysvCalleeSaved]) keep10 reg14
  have pc14 : s14.rip = e.base + addr 14 := ip14.trans (pcAdd pc10 4)
  have sp14 : s14.regs.get .rsp = bp false e := (reg14 .rsp (by decide)).trans sp10
  have fr14 := fr10
  erw [← mem14] at fr14
  have c10 := single (off := 10) (i := f10) (s := s10) h v (Frame.clean v fr10) pc10
    rfl (by change 14 ≤ len false;decide) live10 eq10 (by rw [sp10];exact atFrame _ _) [] [] rfl rfl
  have rdi14 := (reg14 .rdi (by decide)).trans rdi10
  have rsi14 := (reg14 .rsi (by decide)).trans rsi10
  have rdx14 := (reg14 .rdx (by decide)).trans rdx10
  have rcx14 := (reg14 .rcx (by decide)).trans rcx10
  have jump14 : (if Cc.eval .ne s14.flags then s14.rip + 2#64 + 21#64 else s14.rip + 2#64) =
      e.base + addr 37 := by
    change (if !s14.flags.zf then _ else _) = _
    rw [zf14,rax10,highWord,pc14]
    simp [addr,BitVec.ofNat_add,BitVec.add_assoc,show addr (high m a) ≠ 0#64 from highNe test]
  have can14 := bytesLoaded_canonical_at (loadParent h v (Frame.clean v fr14)) 37
    (by rw [linkedSize];decide)
  obtain ⟨s37,eq14⟩ : ∃ t, t = X86.step (f14) s14 := ⟨_,rfl⟩
  have facts14 := c_step_jcc s14 .ne 21#64 2 live14 (by erw [jump14];exact can14)
  try dsimp only at facts14
  erw [← eq14] at facts14
  obtain ⟨live37,fp37,mem37,ip37,df37,reg37⟩ := facts14
  have keep37 : Saved e s37 := by intro r hr; rw [reg37]; exact keep14 r hr
  have pc37 := ip37.trans jump14
  have sp37 : s37.regs.get .rsp = bp false e := by rw [reg37];exact sp14
  have fr37 := fr14
  erw [← mem37] at fr37
  have c14 := single (off := 14) (i := f14) (s := s14) h v (Frame.clean v fr14) pc14
    rfl (by change 16 ≤ len false;decide) live14 eq14 (by rw [sp14];exact atFrame _ _) [] [] rfl rfl
  have rdi37 := (congrArg (fun regs : _ => X86.Regs.get regs .rdi) reg37).trans rdi14
  have rsi37 := (congrArg (fun regs : _ => X86.Regs.get regs .rsi) reg37).trans rsi14
  have rdx37 := (congrArg (fun regs : _ => X86.Regs.get regs .rdx) reg37).trans rdx14
  have rcx37 := (congrArg (fun regs : _ => X86.Regs.get regs .rcx) reg37).trans rcx14
  obtain ⟨s42,eq37⟩ : ∃ t, t = X86.step (f37) s37 := ⟨_,rfl⟩
  have facts37 := step_f37 s37 live37
  try dsimp only at facts37
  erw [← eq37] at facts37
  obtain ⟨live42,fp42,mem42,ip42,df42,val42,reg42⟩ := facts37
  have keep42 : Saved e s42 := saveOther (r := .rax) (by simp [sysvCalleeSaved]) keep37 reg42
  have pc42 : s42.rip = e.base + addr 42 := ip42.trans (pcAdd pc37 5)
  have sp42 : s42.regs.get .rsp = bp false e := (reg42 .rsp (by decide)).trans sp37
  have fr42 := fr37
  erw [← mem42] at fr42
  have c37 := single (off := 37) (i := f37) (s := s37) h v (Frame.clean v fr37) pc37
    rfl (by change 42 ≤ len false;decide) live37 eq37 (by rw [sp37];exact atFrame _ _) [] [] rfl rfl
  have rdi42 := (reg42 .rdi (by decide)).trans rdi37
  have rsi42 := (reg42 .rsi (by decide)).trans rsi37
  have rdx42 := (reg42 .rdx (by decide)).trans rdx37
  have rcx42 := (reg42 .rcx (by decide)).trans rcx37
  refine ⟨s42,live42,pc42,sp42,?_,?_,keep42,val42,fr42,?_⟩
  · rw [df42,df37,df14,df10,df7,df4];exact v.direction
  · rw [fp42,fp37,fp14,fp10,fp7,fp4]
  · exact c0.join (c4.join (c7.join (c10.join (c14.join (c37)))))

theorem beginfalse (h : Layout false e a c) (v : Valid e m a) (he : Entry m a)
    (test : high m a = 0) :
    ∃ s, Pre false e m a c s := by
  have ep : a.preset = .mainnet := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
  let s0 := e.cpu
  have fr0 := Frame.start h v
  have live0 : s0.ms = none := v.live
  have keep0 : Saved e s0 := fun _ _ => rfl
  have pc0 : s0.rip = e.base + addr 0 := by simpa [s0,h.entry] using v.pc
  have in0 : s0.regs.get .rdi = addr a.store := v.argValues 0 (by simp [argsList])
  have in1 : s0.regs.get .rsi = addr a.node := v.argValues 1 (by simp [argsList])
  have in2 : s0.regs.get .rdx = addr a.slot := v.argValues 2 (by simp [argsList])
  have in3 : s0.regs.get .rcx = addr a.out := v.argValues 3 (by simp [argsList])
  obtain ⟨s4,eq0⟩ : ∃ t, t = X86.step (f0) s0 := ⟨_,rfl⟩
  have facts0 := step_sub_rsp s0 live0
  try dsimp only at facts0
  erw [← eq0] at facts0
  obtain ⟨live4,fp4,mem4,ip4,df4,val4,reg4⟩ := facts0
  have keep4 : Saved e s4 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep0 reg4
  have pc4 : s4.rip = e.base + addr 4 := ip4.trans (pcAdd pc0 4)
  have sp4 : s4.regs.get .rsp = bp false e := val4.trans (preStack false e)
  have fr4 := fr0
  erw [← mem4] at fr4
  have c0 := single (off := 0) (i := f0) (s := s0) h v (Frame.clean v fr0) pc0
    rfl (by change 4 ≤ len false;decide) live0 eq0 (atTop e false) [] [] rfl rfl
  have rdi4 := (reg4 .rdi (by decide)).trans in0
  have rsi4 := (reg4 .rsi (by decide)).trans in1
  have rdx4 := (reg4 .rdx (by decide)).trans in2
  have rcx4 := (reg4 .rcx (by decide)).trans in3
  obtain ⟨s7,eq4⟩ : ∃ t, t = X86.step (f4) s4 := ⟨_,rfl⟩
  have facts4 := loadBase s4 .rdx .rdx 0 3 live4
  try dsimp only at facts4
  erw [← eq4] at facts4
  obtain ⟨live7,fp7,mem7,ip7,df7,val7,reg7⟩ := facts4
  have keep7 : Saved e s7 := saveOther (r := .rdx) (by simp [sysvCalleeSaved]) keep4 reg7
  have pc7 : s7.rip = e.base + addr 7 := ip7.trans (pcAdd pc4 3)
  have sp7 : s7.regs.get .rsp = bp false e := (reg7 .rsp (by decide)).trans sp4
  have fr7 := fr4
  erw [← mem7] at fr7
  have c4 := single (off := 4) (i := f4) (s := s4) h v (Frame.clean v fr4) pc4
    rfl (by change 7 ≤ len false;decide) live4 eq4 (by rw [sp4];exact atFrame _ _) [⟨false,addr a.slot,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f4,Ea.addr,Ea.offset,rdx4]) rfl
  have rdi7 := (reg7 .rdi (by decide)).trans rdi4
  have rsi7 := (reg7 .rsi (by decide)).trans rsi4
  have rdx7 : s7.regs.get .rdx = addr (u64At m a.slot) := by
    rw [val7,rdx4,show addr a.slot + 0 = addr a.slot by simp]
    exact inputLoad h v fr4 (he.slotFit) (fun _ w => .inr (.inr w))
  have rcx7 := (reg7 .rcx (by decide)).trans rcx4
  obtain ⟨s10,eq7⟩ : ∃ t, t = X86.step (f7) s7 := ⟨_,rfl⟩
  have facts7 := step_f7 s7 live7
  try dsimp only at facts7
  erw [← eq7] at facts7
  obtain ⟨live10,fp10,mem10,ip10,df10,val10,reg10⟩ := facts7
  have keep10 : Saved e s10 := saveOther (r := .rax) (by simp [sysvCalleeSaved]) keep7 reg10
  have pc10 : s10.rip = e.base + addr 10 := ip10.trans (pcAdd pc7 3)
  have sp10 : s10.regs.get .rsp = bp false e := (reg10 .rsp (by decide)).trans sp7
  have fr10 := fr7
  erw [← mem10] at fr10
  have c7 := single (off := 7) (i := f7) (s := s7) h v (Frame.clean v fr7) pc7
    rfl (by change 10 ≤ len false;decide) live7 eq7 (by rw [sp7];exact atFrame _ _) [] [] rfl rfl
  have rdi10 := (reg10 .rdi (by decide)).trans rdi7
  have rsi10 := (reg10 .rsi (by decide)).trans rsi7
  have rdx10 := (reg10 .rdx (by decide)).trans rdx7
  have rcx10 := (reg10 .rcx (by decide)).trans rcx7
  have rax10 : s10.regs.get .rax = addr (target m a) := val10.trans rdx7
  obtain ⟨s14,eq10⟩ : ∃ t, t = X86.step (f10) s10 := ⟨_,rfl⟩
  have facts10 := step_i6 a.preset s10 live10
  try dsimp only at facts10
  rw [show i6 a.preset = f10 by rw [ep];rfl,← eq10] at facts10
  obtain ⟨live14,fp14,mem14,ip14,df14,zf14,val14,reg14⟩ := facts10
  have keep14 : Saved e s14 := saveOther (r := .rax) (by simp [sysvCalleeSaved]) keep10 reg14
  have pc14 : s14.rip = e.base + addr 14 := ip14.trans (pcAdd pc10 4)
  have sp14 : s14.regs.get .rsp = bp false e := (reg14 .rsp (by decide)).trans sp10
  have fr14 := fr10
  erw [← mem14] at fr14
  have c10 := single (off := 10) (i := f10) (s := s10) h v (Frame.clean v fr10) pc10
    rfl (by change 14 ≤ len false;decide) live10 eq10 (by rw [sp10];exact atFrame _ _) [] [] rfl rfl
  have rdi14 := (reg14 .rdi (by decide)).trans rdi10
  have rsi14 := (reg14 .rsi (by decide)).trans rsi10
  have rdx14 := (reg14 .rdx (by decide)).trans rdx10
  have rcx14 := (reg14 .rcx (by decide)).trans rcx10
  have jump14 : (if Cc.eval .ne s14.flags then s14.rip + 2#64 + 21#64 else s14.rip + 2#64) =
      e.base + addr 16 := by
    change (if !s14.flags.zf then _ else _) = _
    rw [zf14,rax10,highWord,pc14]
    simp [addr,BitVec.ofNat_add,BitVec.add_assoc,test]
  have can14 := bytesLoaded_canonical_at (loadParent h v (Frame.clean v fr14)) 16
    (by rw [linkedSize];decide)
  obtain ⟨s16,eq14⟩ : ∃ t, t = X86.step (f14) s14 := ⟨_,rfl⟩
  have facts14 := c_step_jcc s14 .ne 21#64 2 live14 (by erw [jump14];exact can14)
  try dsimp only at facts14
  erw [← eq14] at facts14
  obtain ⟨live16,fp16,mem16,ip16,df16,reg16⟩ := facts14
  have keep16 : Saved e s16 := by intro r hr; rw [reg16]; exact keep14 r hr
  have pc16 := ip16.trans jump14
  have sp16 : s16.regs.get .rsp = bp false e := by rw [reg16];exact sp14
  have fr16 := fr14
  erw [← mem16] at fr16
  have c14 := single (off := 14) (i := f14) (s := s14) h v (Frame.clean v fr14) pc14
    rfl (by change 16 ≤ len false;decide) live14 eq14 (by rw [sp14];exact atFrame _ _) [] [] rfl rfl
  have rdi16 := (congrArg (fun regs : _ => X86.Regs.get regs .rdi) reg16).trans rdi14
  have rsi16 := (congrArg (fun regs : _ => X86.Regs.get regs .rsi) reg16).trans rsi14
  have rdx16 := (congrArg (fun regs : _ => X86.Regs.get regs .rdx) reg16).trans rdx14
  have rcx16 := (congrArg (fun regs : _ => X86.Regs.get regs .rcx) reg16).trans rcx14
  obtain ⟨s20,eq16⟩ : ∃ t, t = X86.step (f16) s16 := ⟨_,rfl⟩
  have facts16 := step_i12 a.preset s16 live16
  try dsimp only at facts16
  rw [show i12 a.preset = f16 by rw [ep];rfl,← eq16] at facts16
  obtain ⟨live20,fp20,mem20,ip20,df20,val20,reg20⟩ := facts16
  have keep20 : Saved e s20 := saveOther (r := .rdx) (by simp [sysvCalleeSaved]) keep16 reg20
  have pc20 : s20.rip = e.base + addr 20 := ip20.trans (pcAdd pc16 4)
  have sp20 : s20.regs.get .rsp = bp false e := (reg20 .rsp (by decide)).trans sp16
  have fr20 := fr16
  erw [← mem20] at fr20
  have c16 := single (off := 16) (i := f16) (s := s16) h v (Frame.clean v fr16) pc16
    rfl (by change 20 ≤ len false;decide) live16 eq16 (by rw [sp16];exact atFrame _ _) [] [] rfl rfl
  have rdi20 := (reg20 .rdi (by decide)).trans rdi16
  have rsi20 := (reg20 .rsi (by decide)).trans rsi16
  have rdx20 : s20.regs.get .rdx = addr (scaled m a) := by rw [val20,rdx16];exact scaleWord m a
  have rcx20 := (reg20 .rcx (by decide)).trans rcx16
  obtain ⟨s24,eq20⟩ : ∃ t, t = X86.step (f20) s20 := ⟨_,rfl⟩
  have facts20 := saveReg s20 0 4 .rdx live20
  try dsimp only at facts20
  erw [← eq20] at facts20
  obtain ⟨live24,fp24,mem24,ip24,df24,reg24⟩ := facts20
  have keep24 : Saved e s24 := by intro r hr; rw [reg24]; exact keep20 r hr
  have pc24 : s24.rip = e.base + addr 24 := ip24.trans (pcAdd pc20 4)
  have sp24 : s24.regs.get .rsp = bp false e := by rw [reg24];exact sp20
  have loc20 : s20.regs.get .rsp + 0#64 = low false e + addr 8 := by rw [sp20];exact lowAdd false e 0
  erw [loc20,rdx20] at mem24
  have fr24 := fr20.write h v 8 (by decide) (addr (scaled m a)) (by simp [depth])
  erw [← mem24] at fr24
  have c20 := single (off := 20) (i := f20) (s := s20) h v (Frame.clean v fr20) pc20
    rfl (by change 24 ≤ len false;decide) live20 eq20 (by rw [sp20];exact atFrame _ _) [⟨true,low false e + addr 8,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f20,Ea.addr,Ea.offset,sp20,bp,addr] <;> bv_omega) rfl
  have rdi24 := (congrArg (fun regs : _ => X86.Regs.get regs .rdi) reg24).trans rdi20
  have rsi24 := (congrArg (fun regs : _ => X86.Regs.get regs .rsi) reg24).trans rsi20
  have rdx24 := (congrArg (fun regs : _ => X86.Regs.get regs .rdx) reg24).trans rdx20
  have rcx24 := (congrArg (fun regs : _ => X86.Regs.get regs .rcx) reg24).trans rcx20
  obtain ⟨s27,eq24⟩ : ∃ t, t = X86.step (f24) s24 := ⟨_,rfl⟩
  have facts24 := step_f24 s24 live24
  try dsimp only at facts24
  erw [← eq24] at facts24
  obtain ⟨live27,fp27,mem27,ip27,df27,val27,reg27⟩ := facts24
  have keep27 : Saved e s27 := saveOther (r := .rdx) (by simp [sysvCalleeSaved]) keep24 reg27
  have pc27 : s27.rip = e.base + addr 27 := ip27.trans (pcAdd pc24 3)
  have sp27 : s27.regs.get .rsp = bp false e := (reg27 .rsp (by decide)).trans sp24
  have fr27 := fr24
  erw [← mem27] at fr27
  have c24 := single (off := 24) (i := f24) (s := s24) h v (Frame.clean v fr24) pc24
    rfl (by change 27 ≤ len false;decide) live24 eq24 (by rw [sp24];exact atFrame _ _) [] [] rfl rfl
  have rdi27 := (reg27 .rdi (by decide)).trans rdi24
  have rsi27 := (reg27 .rsi (by decide)).trans rsi24
  have rdx27 : s27.regs.get .rdx = addr (tmp false e) := by rw [val27,sp24];exact (address _ _).symm
  have rcx27 := (reg27 .rcx (by decide)).trans rcx24
  have cont : s27.rip + 5#64 = e.base + addr (resume false) := pcAdd pc27 5
  have targetEq : s27.rip + 5#64 + disp false e c = c := by
    rw [cont,disp]; exact (show ∀ x y : Val, x + (y - x) = y by intro x y;bv_omega) _ _
  obtain ⟨s32,eq27⟩ : ∃ t, t = X86.step (f27 (disp false e c)) s27 := ⟨_,rfl⟩
  have facts27 := step_call_rel s27 (disp false e c) live27 (by rw [targetEq];exact h.canon)
  try dsimp only at facts27
  erw [← eq27] at facts27
  obtain ⟨live32,fp32,mem32,ip32,df32,val32,reg32⟩ := facts27
  have keep32 : Saved e s32 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep27 reg32
  have loc27 := moveFrame false e sp27
  rw [loc27,cont] at mem32
  have fr32 := fr27.write h v 0 (by decide) (e.base + addr (resume false)) (by simp [depth])
  erw [← mem32] at fr32
  have c27 := single (off := 27) (i := f27 (disp false e c)) (s := s27) h v (Frame.clean v fr27) pc27
    rfl (by change 32 ≤ len false;decide) live27 eq27 (by rw [sp27];exact atFrame _ _) [⟨true,low false e + addr 0,8⟩] ["lantern_ancestor"] (by change [DataAccess.mk true (s27.regs.get .rsp - 8#64) 8] = _;rw [loc27]) (callNameOk _ _ _ _ targetEq h.name)
  have rdi32 := (reg32 .rdi (by decide)).trans rdi27
  have rsi32 := (reg32 .rsi (by decide)).trans rsi27
  have rdx32 := (reg32 .rdx (by decide)).trans rdx27
  have rcx32 := (reg32 .rcx (by decide)).trans rcx27
  refine ⟨s32,live32,ip32.trans targetEq,?_,?_,?_,keep32,rdi32,rsi32,rdx32,rcx32,fr32,?_⟩
  · rw [val32,loc27];simp [addr]
  · rw [df32,df27,df24,df20,df16,df14,df10,df7,df4];exact v.direction
  · rw [fp32,fp27,fp24,fp20,fp16,fp14,fp10,fp7,fp4]
  · exact c0.join (c4.join (c7.join (c10.join (c14.join (c16.join (c20.join (c24.join (c27))))))))

theorem begintrue (h : Layout true e a c) (v : Valid e m a) (he : Entry m a)
    (test : high m a = 0) :
    ∃ s, Pre true e m a c s := by
  have ep : a.preset = .minimal := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
  let s0 := e.cpu
  have fr0 := Frame.start h v
  have live0 : s0.ms = none := v.live
  have keep0 : Saved e s0 := fun _ _ => rfl
  have pc0 : s0.rip = e.base + addr 0 := by simpa [s0,h.entry] using v.pc
  have in0 : s0.regs.get .rdi = addr a.store := v.argValues 0 (by simp [argsList])
  have in1 : s0.regs.get .rsi = addr a.node := v.argValues 1 (by simp [argsList])
  have in2 : s0.regs.get .rdx = addr a.slot := v.argValues 2 (by simp [argsList])
  have in3 : s0.regs.get .rcx = addr a.out := v.argValues 3 (by simp [argsList])
  obtain ⟨s4,eq0⟩ : ∃ t, t = X86.step (t0) s0 := ⟨_,rfl⟩
  have facts0 := step_sub_rsp s0 live0
  try dsimp only at facts0
  erw [← eq0] at facts0
  obtain ⟨live4,fp4,mem4,ip4,df4,val4,reg4⟩ := facts0
  have keep4 : Saved e s4 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep0 reg4
  have pc4 : s4.rip = e.base + addr 4 := ip4.trans (pcAdd pc0 4)
  have sp4 : s4.regs.get .rsp = bp true e := val4.trans (preStack true e)
  have fr4 := fr0
  erw [← mem4] at fr4
  have c0 := single (off := 0) (i := t0) (s := s0) h v (Frame.clean v fr0) pc0
    rfl (by change 4 ≤ len true;decide) live0 eq0 (atTop e true) [] [] rfl rfl
  have rdi4 := (reg4 .rdi (by decide)).trans in0
  have rsi4 := (reg4 .rsi (by decide)).trans in1
  have rdx4 := (reg4 .rdx (by decide)).trans in2
  have rcx4 := (reg4 .rcx (by decide)).trans in3
  obtain ⟨s7,eq4⟩ : ∃ t, t = X86.step (t4) s4 := ⟨_,rfl⟩
  have facts4 := loadBase s4 .rdx .rdx 0 3 live4
  try dsimp only at facts4
  erw [← eq4] at facts4
  obtain ⟨live7,fp7,mem7,ip7,df7,val7,reg7⟩ := facts4
  have keep7 : Saved e s7 := saveOther (r := .rdx) (by simp [sysvCalleeSaved]) keep4 reg7
  have pc7 : s7.rip = e.base + addr 7 := ip7.trans (pcAdd pc4 3)
  have sp7 : s7.regs.get .rsp = bp true e := (reg7 .rsp (by decide)).trans sp4
  have fr7 := fr4
  erw [← mem7] at fr7
  have c4 := single (off := 4) (i := t4) (s := s4) h v (Frame.clean v fr4) pc4
    rfl (by change 7 ≤ len true;decide) live4 eq4 (by rw [sp4];exact atFrame _ _) [⟨false,addr a.slot,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,t4,Ea.addr,Ea.offset,rdx4]) rfl
  have rdi7 := (reg7 .rdi (by decide)).trans rdi4
  have rsi7 := (reg7 .rsi (by decide)).trans rsi4
  have rdx7 : s7.regs.get .rdx = addr (u64At m a.slot) := by
    rw [val7,rdx4,show addr a.slot + 0 = addr a.slot by simp]
    exact inputLoad h v fr4 (he.slotFit) (fun _ w => .inr (.inr w))
  have rcx7 := (reg7 .rcx (by decide)).trans rcx4
  obtain ⟨s10,eq7⟩ : ∃ t, t = X86.step (t7) s7 := ⟨_,rfl⟩
  have facts7 := step_f7 s7 live7
  try dsimp only at facts7
  erw [← eq7] at facts7
  obtain ⟨live10,fp10,mem10,ip10,df10,val10,reg10⟩ := facts7
  have keep10 : Saved e s10 := saveOther (r := .rax) (by simp [sysvCalleeSaved]) keep7 reg10
  have pc10 : s10.rip = e.base + addr 10 := ip10.trans (pcAdd pc7 3)
  have sp10 : s10.regs.get .rsp = bp true e := (reg10 .rsp (by decide)).trans sp7
  have fr10 := fr7
  erw [← mem10] at fr10
  have c7 := single (off := 7) (i := t7) (s := s7) h v (Frame.clean v fr7) pc7
    rfl (by change 10 ≤ len true;decide) live7 eq7 (by rw [sp7];exact atFrame _ _) [] [] rfl rfl
  have rdi10 := (reg10 .rdi (by decide)).trans rdi7
  have rsi10 := (reg10 .rsi (by decide)).trans rsi7
  have rdx10 := (reg10 .rdx (by decide)).trans rdx7
  have rcx10 := (reg10 .rcx (by decide)).trans rcx7
  have rax10 : s10.regs.get .rax = addr (target m a) := val10.trans rdx7
  obtain ⟨s14,eq10⟩ : ∃ t, t = X86.step (t10) s10 := ⟨_,rfl⟩
  have facts10 := step_i6 a.preset s10 live10
  try dsimp only at facts10
  rw [show i6 a.preset = t10 by rw [ep];rfl,← eq10] at facts10
  obtain ⟨live14,fp14,mem14,ip14,df14,zf14,val14,reg14⟩ := facts10
  have keep14 : Saved e s14 := saveOther (r := .rax) (by simp [sysvCalleeSaved]) keep10 reg14
  have pc14 : s14.rip = e.base + addr 14 := ip14.trans (pcAdd pc10 4)
  have sp14 : s14.regs.get .rsp = bp true e := (reg14 .rsp (by decide)).trans sp10
  have fr14 := fr10
  erw [← mem14] at fr14
  have c10 := single (off := 10) (i := t10) (s := s10) h v (Frame.clean v fr10) pc10
    rfl (by change 14 ≤ len true;decide) live10 eq10 (by rw [sp10];exact atFrame _ _) [] [] rfl rfl
  have rdi14 := (reg14 .rdi (by decide)).trans rdi10
  have rsi14 := (reg14 .rsi (by decide)).trans rsi10
  have rdx14 := (reg14 .rdx (by decide)).trans rdx10
  have rcx14 := (reg14 .rcx (by decide)).trans rcx10
  have jump14 : (if Cc.eval .ne s14.flags then s14.rip + 2#64 + 21#64 else s14.rip + 2#64) =
      e.base + addr 16 := by
    change (if !s14.flags.zf then _ else _) = _
    rw [zf14,rax10,highWord,pc14]
    simp [addr,BitVec.ofNat_add,BitVec.add_assoc,test]
  have can14 := bytesLoaded_canonical_at (loadParent h v (Frame.clean v fr14)) 16
    (by rw [linkedSize];decide)
  obtain ⟨s16,eq14⟩ : ∃ t, t = X86.step (t14) s14 := ⟨_,rfl⟩
  have facts14 := c_step_jcc s14 .ne 21#64 2 live14 (by erw [jump14];exact can14)
  try dsimp only at facts14
  erw [← eq14] at facts14
  obtain ⟨live16,fp16,mem16,ip16,df16,reg16⟩ := facts14
  have keep16 : Saved e s16 := by intro r hr; rw [reg16]; exact keep14 r hr
  have pc16 := ip16.trans jump14
  have sp16 : s16.regs.get .rsp = bp true e := by rw [reg16];exact sp14
  have fr16 := fr14
  erw [← mem16] at fr16
  have c14 := single (off := 14) (i := t14) (s := s14) h v (Frame.clean v fr14) pc14
    rfl (by change 16 ≤ len true;decide) live14 eq14 (by rw [sp14];exact atFrame _ _) [] [] rfl rfl
  have rdi16 := (congrArg (fun regs : _ => X86.Regs.get regs .rdi) reg16).trans rdi14
  have rsi16 := (congrArg (fun regs : _ => X86.Regs.get regs .rsi) reg16).trans rsi14
  have rdx16 := (congrArg (fun regs : _ => X86.Regs.get regs .rdx) reg16).trans rdx14
  have rcx16 := (congrArg (fun regs : _ => X86.Regs.get regs .rcx) reg16).trans rcx14
  obtain ⟨s20,eq16⟩ : ∃ t, t = X86.step (t16) s16 := ⟨_,rfl⟩
  have facts16 := step_i12 a.preset s16 live16
  try dsimp only at facts16
  rw [show i12 a.preset = t16 by rw [ep];rfl,← eq16] at facts16
  obtain ⟨live20,fp20,mem20,ip20,df20,val20,reg20⟩ := facts16
  have keep20 : Saved e s20 := saveOther (r := .rdx) (by simp [sysvCalleeSaved]) keep16 reg20
  have pc20 : s20.rip = e.base + addr 20 := ip20.trans (pcAdd pc16 4)
  have sp20 : s20.regs.get .rsp = bp true e := (reg20 .rsp (by decide)).trans sp16
  have fr20 := fr16
  erw [← mem20] at fr20
  have c16 := single (off := 16) (i := t16) (s := s16) h v (Frame.clean v fr16) pc16
    rfl (by change 20 ≤ len true;decide) live16 eq16 (by rw [sp16];exact atFrame _ _) [] [] rfl rfl
  have rdi20 := (reg20 .rdi (by decide)).trans rdi16
  have rsi20 := (reg20 .rsi (by decide)).trans rsi16
  have rdx20 : s20.regs.get .rdx = addr (scaled m a) := by rw [val20,rdx16];exact scaleWord m a
  have rcx20 := (reg20 .rcx (by decide)).trans rcx16
  obtain ⟨s24,eq20⟩ : ∃ t, t = X86.step (t20) s20 := ⟨_,rfl⟩
  have facts20 := saveReg s20 0 4 .rdx live20
  try dsimp only at facts20
  erw [← eq20] at facts20
  obtain ⟨live24,fp24,mem24,ip24,df24,reg24⟩ := facts20
  have keep24 : Saved e s24 := by intro r hr; rw [reg24]; exact keep20 r hr
  have pc24 : s24.rip = e.base + addr 24 := ip24.trans (pcAdd pc20 4)
  have sp24 : s24.regs.get .rsp = bp true e := by rw [reg24];exact sp20
  have loc20 : s20.regs.get .rsp + 0#64 = low true e + addr 8 := by rw [sp20];exact lowAdd true e 0
  erw [loc20,rdx20] at mem24
  have fr24 := fr20.write h v 8 (by decide) (addr (scaled m a)) (by simp [depth])
  erw [← mem24] at fr24
  have c20 := single (off := 20) (i := t20) (s := s20) h v (Frame.clean v fr20) pc20
    rfl (by change 24 ≤ len true;decide) live20 eq20 (by rw [sp20];exact atFrame _ _) [⟨true,low true e + addr 8,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,t20,Ea.addr,Ea.offset,sp20,bp,addr] <;> bv_omega) rfl
  have rdi24 := (congrArg (fun regs : _ => X86.Regs.get regs .rdi) reg24).trans rdi20
  have rsi24 := (congrArg (fun regs : _ => X86.Regs.get regs .rsi) reg24).trans rsi20
  have rdx24 := (congrArg (fun regs : _ => X86.Regs.get regs .rdx) reg24).trans rdx20
  have rcx24 := (congrArg (fun regs : _ => X86.Regs.get regs .rcx) reg24).trans rcx20
  obtain ⟨s27,eq24⟩ : ∃ t, t = X86.step (t24) s24 := ⟨_,rfl⟩
  have facts24 := step_f24 s24 live24
  try dsimp only at facts24
  erw [← eq24] at facts24
  obtain ⟨live27,fp27,mem27,ip27,df27,val27,reg27⟩ := facts24
  have keep27 : Saved e s27 := saveOther (r := .rdx) (by simp [sysvCalleeSaved]) keep24 reg27
  have pc27 : s27.rip = e.base + addr 27 := ip27.trans (pcAdd pc24 3)
  have sp27 : s27.regs.get .rsp = bp true e := (reg27 .rsp (by decide)).trans sp24
  have fr27 := fr24
  erw [← mem27] at fr27
  have c24 := single (off := 24) (i := t24) (s := s24) h v (Frame.clean v fr24) pc24
    rfl (by change 27 ≤ len true;decide) live24 eq24 (by rw [sp24];exact atFrame _ _) [] [] rfl rfl
  have rdi27 := (reg27 .rdi (by decide)).trans rdi24
  have rsi27 := (reg27 .rsi (by decide)).trans rsi24
  have rdx27 : s27.regs.get .rdx = addr (tmp true e) := by rw [val27,sp24];exact (address _ _).symm
  have rcx27 := (reg27 .rcx (by decide)).trans rcx24
  have cont : s27.rip + 5#64 = e.base + addr (resume true) := pcAdd pc27 5
  have targetEq : s27.rip + 5#64 + disp true e c = c := by
    rw [cont,disp]; exact (show ∀ x y : Val, x + (y - x) = y by intro x y;bv_omega) _ _
  obtain ⟨s32,eq27⟩ : ∃ t, t = X86.step (t27 (disp true e c)) s27 := ⟨_,rfl⟩
  have facts27 := step_call_rel s27 (disp true e c) live27 (by rw [targetEq];exact h.canon)
  try dsimp only at facts27
  erw [← eq27] at facts27
  obtain ⟨live32,fp32,mem32,ip32,df32,val32,reg32⟩ := facts27
  have keep32 : Saved e s32 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep27 reg32
  have loc27 := moveFrame true e sp27
  rw [loc27,cont] at mem32
  have fr32 := fr27.write h v 0 (by decide) (e.base + addr (resume true)) (by simp [depth])
  erw [← mem32] at fr32
  have c27 := single (off := 27) (i := t27 (disp true e c)) (s := s27) h v (Frame.clean v fr27) pc27
    rfl (by change 32 ≤ len true;decide) live27 eq27 (by rw [sp27];exact atFrame _ _) [⟨true,low true e + addr 0,8⟩] ["lantern_ancestor"] (by change [DataAccess.mk true (s27.regs.get .rsp - 8#64) 8] = _;rw [loc27]) (callNameOk _ _ _ _ targetEq h.name)
  have rdi32 := (reg32 .rdi (by decide)).trans rdi27
  have rsi32 := (reg32 .rsi (by decide)).trans rsi27
  have rdx32 := (reg32 .rdx (by decide)).trans rdx27
  have rcx32 := (reg32 .rcx (by decide)).trans rcx27
  refine ⟨s32,live32,ip32.trans targetEq,?_,?_,?_,keep32,rdi32,rsi32,rdx32,rcx32,fr32,?_⟩
  · rw [val32,loc27];simp [addr]
  · rw [df32,df27,df24,df20,df16,df14,df10,df7,df4];exact v.direction
  · rw [fp32,fp27,fp24,fp20,fp16,fp14,fp10,fp7,fp4]
  · exact c0.join (c4.join (c7.join (c10.join (c14.join (c16.join (c20.join (c24.join (c27))))))))

end Lantern.Proofs.X86_64.CheckpointBlock

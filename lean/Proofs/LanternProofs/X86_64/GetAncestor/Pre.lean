import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.GetAncestor.Before


namespace Lantern.Proofs.X86_64.GetAncestor

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetAncestor
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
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
    calls e [(s,f47 d)] = ["lantern_ancestor"] := by
  change [e.calleeName (s.rip + 5#64 + d)] = _
  rw [eq,nm]

theorem begintrue (h : Layout true e a c) (v : Valid e m a) (_he : Entry m a) :
    ∃ s, Pre true e m a c s := by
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
  have facts0 := step_sub_rsp8 s0 live0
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
  have cont : s4.rip + 5#64 = e.base + addr (resume true) := pcAdd pc4 5
  have targetEq : s4.rip + 5#64 + disp true e c = c := by
    rw [cont,disp]; exact (show ∀ x y : Val, x + (y - x) = y by intro x y;bv_omega) _ _
  obtain ⟨s9,eq4⟩ : ∃ t, t = X86.step (t4 (disp true e c)) s4 := ⟨_,rfl⟩
  have facts4 := step_call_rel s4 (disp true e c) live4 (by rw [targetEq];exact h.canon)
  try dsimp only at facts4
  erw [← eq4] at facts4
  obtain ⟨live9,fp9,mem9,ip9,df9,val9,reg9⟩ := facts4
  have keep9 : Saved e s9 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep4 reg9
  have loc4 := moveFrame true e sp4
  rw [loc4,cont] at mem9
  have fr9 := fr4.write h v 0 (by decide) (e.base + addr (resume true)) (by simp [depth])
  erw [← mem9] at fr9
  have c4 := single (off := 4) (i := t4 (disp true e c)) (s := s4) h v (Frame.clean v fr4) pc4
    rfl (by change 9 ≤ len true;decide) live4 eq4 (by rw [sp4];exact atFrame _ _) [⟨true,low true e + addr 0,8⟩] ["lantern_ancestor"] (by change [DataAccess.mk true (s4.regs.get .rsp - 8#64) 8] = _;rw [loc4]) (callNameOk _ _ _ _ targetEq h.name)
  have rdi9 := (reg9 .rdi (by decide)).trans rdi4
  have rsi9 := (reg9 .rsi (by decide)).trans rsi4
  have rdx9 := (reg9 .rdx (by decide)).trans rdx4
  have rcx9 := (reg9 .rcx (by decide)).trans rcx4
  refine ⟨s9,live9,ip9.trans targetEq,?_,?_,?_,keep9,rdi9,?_,?_,?_,fr9,?_⟩
  · rw [val9,loc4];simp [addr]
  · rw [df9,df4];exact v.direction
  · rw [fp9,fp4]
  · rw [inner,ite_eq_left (show a.fork = .gloas by simpa using h.chosen.symm)];exact rsi9
  · rw [inner,ite_eq_left (show a.fork = .gloas by simpa using h.chosen.symm)];exact rdx9
  · rw [inner,ite_eq_left (show a.fork = .gloas by simpa using h.chosen.symm)];exact rcx9
  · exact c0.join (c4)

theorem beginfalse (h : Layout false e a c) (v : Valid e m a) (he : Entry m a) :
    ∃ s, Pre false e m a c s := by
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
  obtain ⟨s9,eq4⟩ : ∃ t, t = X86.step (f4) s4 := ⟨_,rfl⟩
  have facts4 := saveReg s4 40 5 .rcx live4
  try dsimp only at facts4
  erw [← eq4] at facts4
  obtain ⟨live9,fp9,mem9,ip9,df9,reg9⟩ := facts4
  have keep9 : Saved e s9 := by intro r hr; rw [reg9]; exact keep4 r hr
  have pc9 : s9.rip = e.base + addr 9 := ip9.trans (pcAdd pc4 5)
  have sp9 : s9.regs.get .rsp = bp false e := by rw [reg9];exact sp4
  have loc4 : s4.regs.get .rsp + 40#64 = low false e + addr 48 := by rw [sp4];exact lowAdd false e 40
  erw [loc4,rcx4] at mem9
  have fr9 := fr4.write h v 48 (by decide) (addr a.out) (by simp [depth])
  erw [← mem9] at fr9
  have c4 := single (off := 4) (i := f4) (s := s4) h v (Frame.clean v fr4) pc4
    rfl (by change 9 ≤ len false;decide) live4 eq4 (by rw [sp4];exact atFrame _ _) [⟨true,low false e + addr 48,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f4,Ea.addr,Ea.offset,sp4,bp,addr] <;> bv_omega) rfl
  have rdi9 := (congrArg (fun regs : _ => X86.Regs.get regs .rdi) reg9).trans rdi4
  have rsi9 := (congrArg (fun regs : _ => X86.Regs.get regs .rsi) reg9).trans rsi4
  have rdx9 := (congrArg (fun regs : _ => X86.Regs.get regs .rdx) reg9).trans rdx4
  have rcx9 := (congrArg (fun regs : _ => X86.Regs.get regs .rcx) reg9).trans rcx4
  obtain ⟨s12,eq9⟩ : ∃ t, t = X86.step (f9) s9 := ⟨_,rfl⟩
  have facts9 := loadBase s9 .rsi .rsi 0 3 live9
  try dsimp only at facts9
  erw [← eq9] at facts9
  obtain ⟨live12,fp12,mem12,ip12,df12,val12,reg12⟩ := facts9
  have keep12 : Saved e s12 := saveOther (r := .rsi) (by simp [sysvCalleeSaved]) keep9 reg12
  have pc12 : s12.rip = e.base + addr 12 := ip12.trans (pcAdd pc9 3)
  have sp12 : s12.regs.get .rsp = bp false e := (reg12 .rsp (by decide)).trans sp9
  have fr12 := fr9
  erw [← mem12] at fr12
  have c9 := single (off := 9) (i := f9) (s := s9) h v (Frame.clean v fr9) pc9
    rfl (by change 12 ≤ len false;decide) live9 eq9 (by rw [sp9];exact atFrame _ _) [⟨false,addr a.node,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f9,Ea.addr,Ea.offset,rsi9]) rfl
  have rdi12 := (reg12 .rdi (by decide)).trans rdi9
  have rsi12 : s12.regs.get .rsi = addr (u64At m a.node) := by
    rw [val12,rsi9,show addr a.node + 0 = addr a.node by simp]
    exact inputLoad h v fr9 (by have := he.nodeFit;have := minWidth a;unfold Fits at *;omega) (by intro q w;exact .inr (.inl (by have := minWidth a;unfold Within at *;omega)))
  have rdx12 := (reg12 .rdx (by decide)).trans rdx9
  have rcx12 := (reg12 .rcx (by decide)).trans rcx9
  obtain ⟨s15,eq12⟩ : ∃ t, t = X86.step (f12) s12 := ⟨_,rfl⟩
  have facts12 := loadBase s12 .rdx .rdx 0 3 live12
  try dsimp only at facts12
  erw [← eq12] at facts12
  obtain ⟨live15,fp15,mem15,ip15,df15,val15,reg15⟩ := facts12
  have keep15 : Saved e s15 := saveOther (r := .rdx) (by simp [sysvCalleeSaved]) keep12 reg15
  have pc15 : s15.rip = e.base + addr 15 := ip15.trans (pcAdd pc12 3)
  have sp15 : s15.regs.get .rsp = bp false e := (reg15 .rsp (by decide)).trans sp12
  have fr15 := fr12
  erw [← mem15] at fr15
  have c12 := single (off := 12) (i := f12) (s := s12) h v (Frame.clean v fr12) pc12
    rfl (by change 15 ≤ len false;decide) live12 eq12 (by rw [sp12];exact atFrame _ _) [⟨false,addr a.slot,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f12,Ea.addr,Ea.offset,rdx12]) rfl
  have rdi15 := (reg15 .rdi (by decide)).trans rdi12
  have rsi15 := (reg15 .rsi (by decide)).trans rsi12
  have rdx15 : s15.regs.get .rdx = addr (u64At m a.slot) := by
    rw [val15,rdx12,show addr a.slot + 0 = addr a.slot by simp]
    exact inputLoad h v fr12 (he.slotFit) (fun _ w => .inr (.inr w))
  have rcx15 := (reg15 .rcx (by decide)).trans rcx12
  obtain ⟨s19,eq15⟩ : ∃ t, t = X86.step (f15) s15 := ⟨_,rfl⟩
  have facts15 := saveReg s15 0 4 .rsi live15
  try dsimp only at facts15
  erw [← eq15] at facts15
  obtain ⟨live19,fp19,mem19,ip19,df19,reg19⟩ := facts15
  have keep19 : Saved e s19 := by intro r hr; rw [reg19]; exact keep15 r hr
  have pc19 : s19.rip = e.base + addr 19 := ip19.trans (pcAdd pc15 4)
  have sp19 : s19.regs.get .rsp = bp false e := by rw [reg19];exact sp15
  have loc15 : s15.regs.get .rsp + 0#64 = low false e + addr 8 := by rw [sp15];exact lowAdd false e 0
  erw [loc15,rsi15] at mem19
  have fr19 := fr15.write h v 8 (by decide) (addr (index m a)) (by simp [depth])
  erw [← mem19] at fr19
  have c15 := single (off := 15) (i := f15) (s := s15) h v (Frame.clean v fr15) pc15
    rfl (by change 19 ≤ len false;decide) live15 eq15 (by rw [sp15];exact atFrame _ _) [⟨true,low false e + addr 8,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f15,Ea.addr,Ea.offset,sp15,bp,addr] <;> bv_omega) rfl
  have rdi19 := (congrArg (fun regs : _ => X86.Regs.get regs .rdi) reg19).trans rdi15
  have rsi19 := (congrArg (fun regs : _ => X86.Regs.get regs .rsi) reg19).trans rsi15
  have rdx19 := (congrArg (fun regs : _ => X86.Regs.get regs .rdx) reg19).trans rdx15
  have rcx19 := (congrArg (fun regs : _ => X86.Regs.get regs .rcx) reg19).trans rcx15
  obtain ⟨s28,eq19⟩ : ∃ t, t = X86.step (f19) s19 := ⟨_,rfl⟩
  have facts19 := saveImm s19 8 9 live19
  try dsimp only at facts19
  erw [← eq19] at facts19
  obtain ⟨live28,fp28,mem28,ip28,df28,reg28⟩ := facts19
  have keep28 : Saved e s28 := by intro r hr; rw [reg28]; exact keep19 r hr
  have pc28 : s28.rip = e.base + addr 28 := ip28.trans (pcAdd pc19 9)
  have sp28 : s28.regs.get .rsp = bp false e := by rw [reg28];exact sp19
  have loc19 : s19.regs.get .rsp + 8#64 = low false e + addr 16 := by rw [sp19];exact lowAdd false e 8
  erw [loc19] at mem28
  have fr28 := fr19.write h v 16 (by decide) (2) (by simp [depth])
  erw [← mem28] at fr28
  have c19 := single (off := 19) (i := f19) (s := s19) h v (Frame.clean v fr19) pc19
    rfl (by change 28 ≤ len false;decide) live19 eq19 (by rw [sp19];exact atFrame _ _) [⟨true,low false e + addr 16,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f19,Ea.addr,Ea.offset,sp19,bp,addr] <;> bv_omega) rfl
  have rdi28 := (congrArg (fun regs : _ => X86.Regs.get regs .rdi) reg28).trans rdi19
  have rsi28 := (congrArg (fun regs : _ => X86.Regs.get regs .rsi) reg28).trans rsi19
  have rdx28 := (congrArg (fun regs : _ => X86.Regs.get regs .rdx) reg28).trans rdx19
  have rcx28 := (congrArg (fun regs : _ => X86.Regs.get regs .rcx) reg28).trans rcx19
  obtain ⟨s33,eq28⟩ : ∃ t, t = X86.step (f28) s28 := ⟨_,rfl⟩
  have facts28 := saveReg s28 16 5 .rdx live28
  try dsimp only at facts28
  erw [← eq28] at facts28
  obtain ⟨live33,fp33,mem33,ip33,df33,reg33⟩ := facts28
  have keep33 : Saved e s33 := by intro r hr; rw [reg33]; exact keep28 r hr
  have pc33 : s33.rip = e.base + addr 33 := ip33.trans (pcAdd pc28 5)
  have sp33 : s33.regs.get .rsp = bp false e := by rw [reg33];exact sp28
  have loc28 : s28.regs.get .rsp + 16#64 = low false e + addr 24 := by rw [sp28];exact lowAdd false e 16
  erw [loc28,rdx28] at mem33
  have fr33 := fr28.write h v 24 (by decide) (addr (target m a)) (by simp [depth])
  erw [← mem33] at fr33
  have c28 := single (off := 28) (i := f28) (s := s28) h v (Frame.clean v fr28) pc28
    rfl (by change 33 ≤ len false;decide) live28 eq28 (by rw [sp28];exact atFrame _ _) [⟨true,low false e + addr 24,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f28,Ea.addr,Ea.offset,sp28,bp,addr] <;> bv_omega) rfl
  have rdi33 := (congrArg (fun regs : _ => X86.Regs.get regs .rdi) reg33).trans rdi28
  have rsi33 := (congrArg (fun regs : _ => X86.Regs.get regs .rsi) reg33).trans rsi28
  have rdx33 := (congrArg (fun regs : _ => X86.Regs.get regs .rdx) reg33).trans rdx28
  have rcx33 := (congrArg (fun regs : _ => X86.Regs.get regs .rcx) reg33).trans rcx28
  obtain ⟨s37,eq33⟩ : ∃ t, t = X86.step (f33) s33 := ⟨_,rfl⟩
  have facts33 := lea33 s33 live33
  try dsimp only at facts33
  erw [← eq33] at facts33
  obtain ⟨live37,fp37,mem37,ip37,df37,val37,reg37⟩ := facts33
  have keep37 : Saved e s37 := saveOther (r := .rsi) (by simp [sysvCalleeSaved]) keep33 reg37
  have pc37 : s37.rip = e.base + addr 37 := ip37.trans (pcAdd pc33 4)
  have sp37 : s37.regs.get .rsp = bp false e := (reg37 .rsp (by decide)).trans sp33
  have fr37 := fr33
  erw [← mem37] at fr37
  have c33 := single (off := 33) (i := f33) (s := s33) h v (Frame.clean v fr33) pc33
    rfl (by change 37 ≤ len false;decide) live33 eq33 (by rw [sp33];exact atFrame _ _) [] [] rfl rfl
  have rdi37 := (reg37 .rdi (by decide)).trans rdi33
  have rsi37 : s37.regs.get .rsi = low false e + addr 8 := by rw [val37,sp33];exact lowAdd false e 0
  have rdx37 := (reg37 .rdx (by decide)).trans rdx33
  have rcx37 := (reg37 .rcx (by decide)).trans rcx33
  obtain ⟨s42,eq37⟩ : ∃ t, t = X86.step (f37) s37 := ⟨_,rfl⟩
  have facts37 := lea37 s37 live37
  try dsimp only at facts37
  erw [← eq37] at facts37
  obtain ⟨live42,fp42,mem42,ip42,df42,val42,reg42⟩ := facts37
  have keep42 : Saved e s42 := saveOther (r := .rdx) (by simp [sysvCalleeSaved]) keep37 reg42
  have pc42 : s42.rip = e.base + addr 42 := ip42.trans (pcAdd pc37 5)
  have sp42 : s42.regs.get .rsp = bp false e := (reg42 .rsp (by decide)).trans sp37
  have fr42 := fr37
  erw [← mem42] at fr42
  have c37 := single (off := 37) (i := f37) (s := s37) h v (Frame.clean v fr37) pc37
    rfl (by change 42 ≤ len false;decide) live37 eq37 (by rw [sp37];exact atFrame _ _) [] [] rfl rfl
  have rdi42 := (reg42 .rdi (by decide)).trans rdi37
  have rsi42 := (reg42 .rsi (by decide)).trans rsi37
  have rdx42 : s42.regs.get .rdx = low false e + addr 24 := by rw [val42,sp37];exact lowAdd false e 16
  have rcx42 := (reg42 .rcx (by decide)).trans rcx37
  obtain ⟨s47,eq42⟩ : ∃ t, t = X86.step (f42) s42 := ⟨_,rfl⟩
  have facts42 := lea42 s42 live42
  try dsimp only at facts42
  erw [← eq42] at facts42
  obtain ⟨live47,fp47,mem47,ip47,df47,val47,reg47⟩ := facts42
  have keep47 : Saved e s47 := saveOther (r := .rcx) (by simp [sysvCalleeSaved]) keep42 reg47
  have pc47 : s47.rip = e.base + addr 47 := ip47.trans (pcAdd pc42 5)
  have sp47 : s47.regs.get .rsp = bp false e := (reg47 .rsp (by decide)).trans sp42
  have fr47 := fr42
  erw [← mem47] at fr47
  have c42 := single (off := 42) (i := f42) (s := s42) h v (Frame.clean v fr42) pc42
    rfl (by change 47 ≤ len false;decide) live42 eq42 (by rw [sp42];exact atFrame _ _) [] [] rfl rfl
  have rdi47 := (reg47 .rdi (by decide)).trans rdi42
  have rsi47 := (reg47 .rsi (by decide)).trans rsi42
  have rdx47 := (reg47 .rdx (by decide)).trans rdx42
  have rcx47 : s47.regs.get .rcx = low false e + addr 32 := by rw [val47,sp42];exact lowAdd false e 24
  have cont : s47.rip + 5#64 = e.base + addr (resume false) := pcAdd pc47 5
  have targetEq : s47.rip + 5#64 + disp false e c = c := by
    rw [cont,disp]; exact (show ∀ x y : Val, x + (y - x) = y by intro x y;bv_omega) _ _
  obtain ⟨s52,eq47⟩ : ∃ t, t = X86.step (f47 (disp false e c)) s47 := ⟨_,rfl⟩
  have facts47 := step_call_rel s47 (disp false e c) live47 (by rw [targetEq];exact h.canon)
  try dsimp only at facts47
  erw [← eq47] at facts47
  obtain ⟨live52,fp52,mem52,ip52,df52,val52,reg52⟩ := facts47
  have keep52 : Saved e s52 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep47 reg52
  have loc47 := moveFrame false e sp47
  rw [loc47,cont] at mem52
  have fr52 := fr47.write h v 0 (by decide) (e.base + addr (resume false)) (by simp [depth])
  erw [← mem52] at fr52
  have c47 := single (off := 47) (i := f47 (disp false e c)) (s := s47) h v (Frame.clean v fr47) pc47
    rfl (by change 52 ≤ len false;decide) live47 eq47 (by rw [sp47];exact atFrame _ _) [⟨true,low false e + addr 0,8⟩] ["lantern_ancestor"] (by change [DataAccess.mk true (s47.regs.get .rsp - 8#64) 8] = _;rw [loc47]) (callNameOk _ _ _ _ targetEq h.name)
  have rdi52 := (reg52 .rdi (by decide)).trans rdi47
  have rsi52 := (reg52 .rsi (by decide)).trans rsi47
  have rdx52 := (reg52 .rdx (by decide)).trans rdx47
  have rcx52 := (reg52 .rcx (by decide)).trans rcx47
  refine ⟨s52,live52,ip52.trans targetEq,?_,?_,?_,keep52,rdi52,?_,?_,?_,fr52,?_⟩
  · rw [val52,loc47];simp [addr]
  · rw [df52,df47,df42,df37,df33,df28,df19,df15,df12,df9,df4];exact v.direction
  · rw [fp52,fp47,fp42,fp37,fp33,fp28,fp19,fp15,fp12,fp9,fp4]
  · rw [inner,ite_eq_right (show a.fork ≠ .gloas by simpa using h.chosen.symm)];exact (rsi52).trans (address (low false e) 8).symm
  · rw [inner,ite_eq_right (show a.fork ≠ .gloas by simpa using h.chosen.symm)];exact (rdx52).trans (address (low false e) 24).symm
  · rw [inner,ite_eq_right (show a.fork ≠ .gloas by simpa using h.chosen.symm)];exact (rcx52).trans (address (low false e) 32).symm
  · exact c0.join (c4.join (c9.join (c12.join (c15.join (c19.join (c28.join (c33.join (c37.join (c42.join (c47))))))))))

end Lantern.Proofs.X86_64.GetAncestor

import LanternProofs.BoostApplies.Backend
import LanternProofs.X86_64.BoostApplies.Frame
namespace Lantern.X86_64.BoostApplies

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BoostApplies Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem blockThresholdTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s w}, w < cap → (backend e m a).thresholdTest w s →
    ∃ t, (if w < threshold m a then (backend e m a).weak t else (backend e m a).allow t) ∧ (backend e m a).segment s t (ticksThresholdTest a .x86_64) := by
  intro s69 w hw hs
  obtain ⟨h69,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s72,E69⟩ : ∃ t, t = step i69 s69 := ⟨_,rfl⟩
  have L69 : s69.regs.get .rdx = addr (a.scores) := by rw [arg2]
  have A69 : accessOf i69 s69 = [⟨false,addr (a.scores),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i69,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L69
  have p69 := atom ha h69 (op:=i69) rfl (by change 72 ≤ 185;decide) E69 rfl rfl rfl (.read (a.scores)) A69
  obtain ⟨T69,U69,k69⟩ := i69Write h69.atPc E69
  obtain ⟨h72,m69⟩ := h69.same T69
  have v69 : s72.regs.get .rax = addr (threshold m a) := by rw [U69,L69,h69.read ha he (show Grant a false a.scores from he.scoreWord (Or.inl rfl)) (rfl)] <;> rfl
  obtain ⟨s75,E72⟩ : ∃ t, t = step i72 s72 := ⟨_,rfl⟩
  have p72 := atom ha h72 (op:=i72) rfl (by change 75 ≤ 185;decide) E72 rfl rfl rfl .none rfl
  obtain ⟨T72,F72,k72⟩ := i72Write h72.atPc E72
  obtain ⟨h75,m72⟩ := h72.same T72
  have hx : w < cap := hw
  have hy : threshold m a < cap := SeenSize.u64At_lt ..
  by_cases ok : w < threshold m a
  · simp only [ite_eq_left ok]
    obtain ⟨s77,E75⟩ : ∃ t, t = step i75 s75 := ⟨_,rfl⟩
    have p75 := atom ha h75 (op:=i75) rfl (by change 77 ≤ 185;decide) E75 rfl rfl rfl .none rfl
    have flag75 : Cc.eval .ae s75.flags = false := by
      rw [F72,((k69 .r8 (by decide)).trans arg4),v69];change (!Cc.eval .b (Flags.sub .q _ _ _)) = _; rw [below _ _ hx hy];simp [ok]
    obtain ⟨T75,k75,_⟩ := jump75 ha h75.atPc h75.guard E75 false flag75
    obtain ⟨h77,m75⟩ := h75.same T75
    exact ⟨s77,⟨h77,
        ((congrArg (fun b => b.get .rdi) k75).trans ((congrArg (fun b => b.get .rdi) k72).trans ((k69 .rdi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rsi) k75).trans ((congrArg (fun b => b.get .rsi) k72).trans ((k69 .rsi (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k75).trans ((congrArg (fun b => b.get .rcx) k72).trans ((k69 .rcx (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .rbx) k75).trans ((congrArg (fun b => b.get .rbx) k72).trans ((k69 .rbx (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .rbp) k75).trans ((congrArg (fun b => b.get .rbp) k72).trans ((k69 .rbp (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r12) k75).trans ((congrArg (fun b => b.get .r12) k72).trans ((k69 .r12 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r13) k75).trans ((congrArg (fun b => b.get .r13) k72).trans ((k69 .r13 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r14) k75).trans ((congrArg (fun b => b.get .r14) k72).trans ((k69 .r14 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r15) k75).trans ((congrArg (fun b => b.get .r15) k72).trans ((k69 .r15 (by decide)).trans arg10))),
        ((congrArg Mem.read m75).trans ((congrArg Mem.read m72).trans ((congrArg Mem.read m69).trans mem)))⟩,
      (p69.join (p72.join p75))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s156,E75⟩ : ∃ t, t = step i75 s75 := ⟨_,rfl⟩
    have p75 := atom ha h75 (op:=i75) rfl (by change 77 ≤ 185;decide) E75 rfl rfl rfl .none rfl
    have flag75 : Cc.eval .ae s75.flags = true := by
      rw [F72,((k69 .r8 (by decide)).trans arg4),v69];change (!Cc.eval .b (Flags.sub .q _ _ _)) = _; rw [below _ _ hx hy];simp [ok]
    obtain ⟨T75,k75,_⟩ := jump75 ha h75.atPc h75.guard E75 true flag75
    obtain ⟨h156,m75⟩ := h75.same T75
    exact ⟨s156,⟨h156,
        ((congrArg (fun b => b.get .rcx) k75).trans ((congrArg (fun b => b.get .rcx) k72).trans ((k69 .rcx (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .rbx) k75).trans ((congrArg (fun b => b.get .rbx) k72).trans ((k69 .rbx (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .rbp) k75).trans ((congrArg (fun b => b.get .rbp) k72).trans ((k69 .rbp (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r12) k75).trans ((congrArg (fun b => b.get .r12) k72).trans ((k69 .r12 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r13) k75).trans ((congrArg (fun b => b.get .r13) k72).trans ((k69 .r13 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r14) k75).trans ((congrArg (fun b => b.get .r14) k72).trans ((k69 .r14 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r15) k75).trans ((congrArg (fun b => b.get .r15) k72).trans ((k69 .r15 (by decide)).trans arg10))),
        ((congrArg Mem.read m75).trans ((congrArg Mem.read m72).trans ((congrArg Mem.read m69).trans mem)))⟩,
      (p69.join (p72.join p75))⟩

end Lantern.X86_64.BoostApplies

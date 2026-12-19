import LanternProofs.X86_64.UpgradeSize.Select
namespace Lantern.X86_64.UpgradeSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeSize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem blockAdvanceScan (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n pos}, (backend e m a).advanceAt pos i (n+1) s →
    ∃ t, (backend e m a).scan pos (i+1) n t ∧ (backend e m a).segment s t (scanNext .x86_64 a) := by
  intro s i n pos hs
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  by_cases hz : a.other = 0
  · simp only [scanNext,ite_eq_left hz]
    rw [ite_eq_left hz] at cur
    let s234 := s
    have h234 := cur
    have next : addr (a.item i) + addr 192 = addr (a.item (i+1)) := by
      rw [addrPlus,Args.item,Args.item,Nat.succ_mul,Nat.add_assoc,Args.stride,ite_eq_left hz]
    have sub : addr (n+1) - addr 1 = addr n := by rw [← addrPlus,BitVec.add_sub_cancel]
    obtain ⟨s241,E234⟩ : ∃ t, t = step i166 s234 := ⟨_,rfl⟩
    have p234 := atom ha h234 (op:=i166) rfl (by change 241 ≤ 259;decide) E234 rfl rfl rfl .none rfl
    obtain ⟨T234,U234,k234⟩ := i166Write h234.atPc E234
    obtain ⟨h241,m234⟩ := h234.same T234
    have v234 : s241.regs.get .rsi = addr (a.item (i+1)) := by rw [U234,arg2,show (192 : Val) = addr 192 from rfl,next] <;> rfl
    obtain ⟨s245,E241⟩ : ∃ t, t = step i167 s241 := ⟨_,rfl⟩
    have p241 := atom ha h241 (op:=i167) rfl (by change 245 ≤ 259;decide) E241 rfl rfl rfl .none rfl
    obtain ⟨T241,U241,k241⟩ := i167Write h241.atPc E241
    obtain ⟨h245,m241⟩ := h241.same T241
    have v241 : s245.regs.get .r10 = addr (n) := by rw [U241,((k234 .r10 (by decide)).trans arg3),show (1 : Val) = addr 1 from rfl,sub] <;> rfl
    obtain ⟨s217,E245⟩ : ∃ t, t = step i168 s245 := ⟨_,rfl⟩
    have p245 := atom ha h245 (op:=i168) rfl (by change 247 ≤ 259;decide) E245 rfl rfl rfl .none rfl
    obtain ⟨T245,k245⟩ := jump168 ha h245.atPc h245.guard E245
    obtain ⟨h217,m245⟩ := h245.same T245
    exact ⟨s217,⟨by rw [ite_eq_left hz];exact h217,
        ((congrArg (fun b => b.get .rdx) k245).trans ((k241 .rdx (by decide)).trans ((k234 .rdx (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .r8) k245).trans ((k241 .r8 (by decide)).trans ((k234 .r8 (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rsi) k245).trans ((k241 .rsi (by decide)).trans v234)),
        ((congrArg (fun b => b.get .r10) k245).trans v241),
        (fun ne => False.elim (ne hz)),
        (fun ne => False.elim (ne hz)),
        ((congrArg (fun b => b.get .rbx) k245).trans ((k241 .rbx (by decide)).trans ((k234 .rbx (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbp) k245).trans ((k241 .rbp (by decide)).trans ((k234 .rbp (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r12) k245).trans ((k241 .r12 (by decide)).trans ((k234 .r12 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r13) k245).trans ((k241 .r13 (by decide)).trans ((k234 .r13 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r14) k245).trans ((k241 .r14 (by decide)).trans ((k234 .r14 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r15) k245).trans ((k241 .r15 (by decide)).trans ((k234 .r15 (by decide)).trans arg11))),
        ((congrArg Mem.read m245).trans ((congrArg Mem.read m241).trans ((congrArg Mem.read m234).trans mem)))⟩,
      (p234.join (p241.join p245))⟩
  · simp only [scanNext,ite_eq_right hz]
    rw [ite_eq_right hz] at cur
    let s200 := s
    have h200 := cur
    have next : addr (a.item i) + addr 128 = addr (a.item (i+1)) := by
      rw [addrPlus,Args.item,Args.item,Nat.succ_mul,Nat.add_assoc,Args.stride,ite_eq_right hz]
    have sub : addr (n+1) - addr 1 = addr n := by rw [← addrPlus,BitVec.add_sub_cancel]
    have nextPay : addr (a.pay i) + addr 8 = addr (a.pay (i+1)) := by rw [addrPlus,Args.pay,Args.pay,Nat.succ_mul,Nat.add_assoc]
    obtain ⟨s207,E200⟩ : ∃ t, t = step i156 s200 := ⟨_,rfl⟩
    have p200 := atom ha h200 (op:=i156) rfl (by change 207 ≤ 259;decide) E200 rfl rfl rfl .none rfl
    obtain ⟨T200,U200,k200⟩ := i156Write h200.atPc E200
    obtain ⟨h207,m200⟩ := h200.same T200
    have v200 : s207.regs.get .rsi = addr (a.item (i+1)) := by rw [U200,arg2,show (128 : Val) = addr 128 from rfl,next] <;> rfl
    obtain ⟨s211,E207⟩ : ∃ t, t = step i157 s207 := ⟨_,rfl⟩
    have p207 := atom ha h207 (op:=i157) rfl (by change 211 ≤ 259;decide) E207 rfl rfl rfl .none rfl
    obtain ⟨T207,U207,k207⟩ := i157Write h207.atPc E207
    obtain ⟨h211,m207⟩ := h207.same T207
    have v207 : s211.regs.get .rdi = addr (a.pay (i+1)) := by rw [U207,((k200 .rdi (by decide)).trans (arg4 hz)),show (8 : Val) = addr 8 from rfl,nextPay] <;> rfl
    obtain ⟨s215,E211⟩ : ∃ t, t = step i158 s211 := ⟨_,rfl⟩
    have p211 := atom ha h211 (op:=i158) rfl (by change 215 ≤ 259;decide) E211 rfl rfl rfl .none rfl
    obtain ⟨T211,U211,k211⟩ := i158Write h211.atPc E211
    obtain ⟨h215,m211⟩ := h211.same T211
    have v211 : s215.regs.get .r10 = addr (n) := by rw [U211,((k207 .r10 (by decide)).trans ((k200 .r10 (by decide)).trans arg3)),show (1 : Val) = addr 1 from rfl,sub] <;> rfl
    obtain ⟨s168,E215⟩ : ∃ t, t = step i159 s215 := ⟨_,rfl⟩
    have p215 := atom ha h215 (op:=i159) rfl (by change 217 ≤ 259;decide) E215 rfl rfl rfl .none rfl
    obtain ⟨T215,k215⟩ := jump159 ha h215.atPc h215.guard E215
    obtain ⟨h168,m215⟩ := h215.same T215
    exact ⟨s168,⟨by rw [ite_eq_right hz];exact h168,
        ((congrArg (fun b => b.get .rdx) k215).trans ((k211 .rdx (by decide)).trans ((k207 .rdx (by decide)).trans ((k200 .rdx (by decide)).trans arg0)))),
        ((congrArg (fun b => b.get .r8) k215).trans ((k211 .r8 (by decide)).trans ((k207 .r8 (by decide)).trans ((k200 .r8 (by decide)).trans arg1)))),
        ((congrArg (fun b => b.get .rsi) k215).trans ((k211 .rsi (by decide)).trans ((k207 .rsi (by decide)).trans v200))),
        ((congrArg (fun b => b.get .r10) k215).trans v211),
        (fun _ => ((congrArg (fun b => b.get .rdi) k215).trans ((k211 .rdi (by decide)).trans v207))),
        (fun _ => ((congrArg (fun b => b.get .r11) k215).trans ((k211 .r11 (by decide)).trans ((k207 .r11 (by decide)).trans ((k200 .r11 (by decide)).trans (arg5 hz)))))),
        ((congrArg (fun b => b.get .rbx) k215).trans ((k211 .rbx (by decide)).trans ((k207 .rbx (by decide)).trans ((k200 .rbx (by decide)).trans arg6)))),
        ((congrArg (fun b => b.get .rbp) k215).trans ((k211 .rbp (by decide)).trans ((k207 .rbp (by decide)).trans ((k200 .rbp (by decide)).trans arg7)))),
        ((congrArg (fun b => b.get .r12) k215).trans ((k211 .r12 (by decide)).trans ((k207 .r12 (by decide)).trans ((k200 .r12 (by decide)).trans arg8)))),
        ((congrArg (fun b => b.get .r13) k215).trans ((k211 .r13 (by decide)).trans ((k207 .r13 (by decide)).trans ((k200 .r13 (by decide)).trans arg9)))),
        ((congrArg (fun b => b.get .r14) k215).trans ((k211 .r14 (by decide)).trans ((k207 .r14 (by decide)).trans ((k200 .r14 (by decide)).trans arg10)))),
        ((congrArg (fun b => b.get .r15) k215).trans ((k211 .r15 (by decide)).trans ((k207 .r15 (by decide)).trans ((k200 .r15 (by decide)).trans arg11)))),
        ((congrArg Mem.read m215).trans ((congrArg Mem.read m211).trans ((congrArg Mem.read m207).trans ((congrArg Mem.read m200).trans mem))))⟩,
      (p200.join (p207.join (p211.join p215)))⟩

end Lantern.X86_64.UpgradeSize

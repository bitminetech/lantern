import LanternProofs.X86_64.UpgradeSize.Inspect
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

theorem inspectBuilder (ha : admitted e m a) (he : Entry m a) {s i n pos}
    (total : i+(n+1) = a.count) (hz : a.other = 0) (cr : (a.record i).credential = 176#8)
    (hs : (backend e m a).scan pos i (n+1) s) :
    ∃ t, inspected e m a pos i (n+1) t ∧ (backend e m a).segment s t (checks .x86_64 a i) := by
  have lt : i < a.count := by omega
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  simp [checks,inspected,Args.queued,hz,cr]
  rw [ite_eq_left hz] at cur
  let s217 := s
  have h217 := cur
  obtain ⟨s220,E217⟩ : ∃ t, t = step i160 s217 := ⟨_,rfl⟩
  have p217 := atom ha h217 (op:=i160) rfl (by change 220 ≤ 259;decide) E217 rfl rfl rfl .none rfl
  obtain ⟨T217,F217,k217⟩ := i160Write h217.atPc E217
  obtain ⟨h220,m217⟩ := h217.same T217
  obtain ⟨s222,E220⟩ : ∃ t, t = step i161 s220 := ⟨_,rfl⟩
  have p220 := atom ha h220 (op:=i161) rfl (by change 222 ≤ 259;decide) E220 rfl rfl rfl .none rfl
  have flag220 : Cc.eval .e s220.flags = false := by
    rw [F217,testZero];exact decide_eq_false (by rw [arg3];exact notZero (by omega) (boundedCount he total))
  obtain ⟨T220,k220,_⟩ := jump161 ha h220.atPc h220.guard E220 false flag220
  obtain ⟨h222,m220⟩ := h220.same T220
  obtain ⟨s226,E222⟩ : ∃ t, t = step i162 s222 := ⟨_,rfl⟩
  have L222 : s222.regs.get .rsi + 48 = addr (a.item i+48) := by rw [((congrArg (fun b => b.get .rsi) k220).trans ((congrArg (fun b => b.get .rsi) k217).trans arg2))];exact addrPlus _ 48
  have A222 : accessOf i162 s222 = [⟨false,addr (a.item i+48),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i162,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L222
  have p222 := atom ha h222 (op:=i162) rfl (by change 226 ≤ 259;decide) E222 rfl rfl rfl (.byte (a.item i+48)) A222
  obtain ⟨T222,F222,k222⟩ := i162Write h222.atPc E222
  obtain ⟨h226,m222⟩ := h222.same T222
  obtain ⟨s228,E226⟩ : ∃ t, t = step i163 s226 := ⟨_,rfl⟩
  have p226 := atom ha h226 (op:=i163) rfl (by change 228 ≤ 259;decide) E226 rfl rfl rfl .none rfl
  have flag226 : Cc.eval .ne s226.flags = false := by
    rw [F222,L222,readOne,((congrArg Mem.read m220).trans ((congrArg Mem.read m217).trans mem)),he.source.credential i lt,show (176 : Val) = (176#8).zeroExtend 64 from rfl,neB];exact decide_eq_false (fun h => h cr)
  obtain ⟨T226,k226,_⟩ := jump163 ha h226.atPc h226.guard E226 false flag226
  obtain ⟨h228,m226⟩ := h226.same T226
  exact ⟨s228,⟨by rw [ite_eq_left hz];exact h228,
      ((congrArg (fun b => b.get .rdx) k226).trans ((congrArg (fun b => b.get .rdx) k222).trans ((congrArg (fun b => b.get .rdx) k220).trans ((congrArg (fun b => b.get .rdx) k217).trans arg0)))),
      ((congrArg (fun b => b.get .r8) k226).trans ((congrArg (fun b => b.get .r8) k222).trans ((congrArg (fun b => b.get .r8) k220).trans ((congrArg (fun b => b.get .r8) k217).trans arg1)))),
      ((congrArg (fun b => b.get .rsi) k226).trans ((congrArg (fun b => b.get .rsi) k222).trans ((congrArg (fun b => b.get .rsi) k220).trans ((congrArg (fun b => b.get .rsi) k217).trans arg2)))),
      ((congrArg (fun b => b.get .r10) k226).trans ((congrArg (fun b => b.get .r10) k222).trans ((congrArg (fun b => b.get .r10) k220).trans ((congrArg (fun b => b.get .r10) k217).trans arg3)))),
      (fun ne => False.elim (ne hz)),
      (fun ne => False.elim (ne hz)),
      ((congrArg (fun b => b.get .rbx) k226).trans ((congrArg (fun b => b.get .rbx) k222).trans ((congrArg (fun b => b.get .rbx) k220).trans ((congrArg (fun b => b.get .rbx) k217).trans arg6)))),
      ((congrArg (fun b => b.get .rbp) k226).trans ((congrArg (fun b => b.get .rbp) k222).trans ((congrArg (fun b => b.get .rbp) k220).trans ((congrArg (fun b => b.get .rbp) k217).trans arg7)))),
      ((congrArg (fun b => b.get .r12) k226).trans ((congrArg (fun b => b.get .r12) k222).trans ((congrArg (fun b => b.get .r12) k220).trans ((congrArg (fun b => b.get .r12) k217).trans arg8)))),
      ((congrArg (fun b => b.get .r13) k226).trans ((congrArg (fun b => b.get .r13) k222).trans ((congrArg (fun b => b.get .r13) k220).trans ((congrArg (fun b => b.get .r13) k217).trans arg9)))),
      ((congrArg (fun b => b.get .r14) k226).trans ((congrArg (fun b => b.get .r14) k222).trans ((congrArg (fun b => b.get .r14) k220).trans ((congrArg (fun b => b.get .r14) k217).trans arg10)))),
      ((congrArg (fun b => b.get .r15) k226).trans ((congrArg (fun b => b.get .r15) k222).trans ((congrArg (fun b => b.get .r15) k220).trans ((congrArg (fun b => b.get .r15) k217).trans arg11)))),
      ((congrArg Mem.read m226).trans ((congrArg Mem.read m222).trans ((congrArg Mem.read m220).trans ((congrArg Mem.read m217).trans mem))))⟩,
    (p217.join (p220.join (p222.join p226)))⟩

end Lantern.X86_64.UpgradeSize

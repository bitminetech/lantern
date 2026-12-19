import LanternProofs.SlotsRoom
import LanternProofs.X86_64.SlotsRoom.Frame
namespace Lantern.X86_64.SlotsRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SlotsRoom Lantern.Contract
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

theorem blockGrowth (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → steps ≤ z.row.limit → (backend e m a).atNeed h steps z s →
    ∃ t, (if steps*z.row.growth ≤ z.free then (backend e m a).onward h t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (checkNeed a h .x86_64) := by
  intro s128 h steps z rs cur bound hs
  obtain ⟨h128,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨s132,E128⟩ : ∃ t, t = step i128 s128 := ⟨_,rfl⟩
  have L128 : s128.regs.get .r10 + 24 = addr (a.table+h+24) := by rw [arg2] <;> exact addrPlus _ 24
  have A128 : accessOf i128 s128 = [⟨false,addr (a.table+h+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i128,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L128
  have p128 := atom ha h128 (op:=i128) rfl (by change 132 ≤ 265;decide) E128 rfl rfl rfl (.read (a.table+h+24)) A128
  obtain ⟨T128,U128,k128⟩ := i128Write h128.atPc E128
  obtain ⟨h132,m128⟩ := h128.same T128
  have v128 : s132.regs.get .rcx = addr (z.row.growth) := by rw [U128,L128,h128.read ha he (cur.tableWord he (by decide) (by decide)) (cur.loaded.growth)] <;> rfl
  obtain ⟨s136,E132⟩ : ∃ t, t = step i132 s132 := ⟨_,rfl⟩
  have p132 := atom ha h132 (op:=i132) rfl (by change 136 ≤ 265;decide) E132 rfl rfl rfl .none rfl
  obtain ⟨T132,U132,k132⟩ := i132Write h132.atPc E132
  obtain ⟨h136,m132⟩ := h132.same T132
  have v132 : s136.regs.get .rcx = addr (steps*z.row.growth) := by rw [U132,v128,((k128 .rsi (by decide)).trans arg5),BitVec.mul_comm,addrMul] <;> rfl
  obtain ⟨s139,E136⟩ : ∃ t, t = step i136 s136 := ⟨_,rfl⟩
  have p136 := atom ha h136 (op:=i136) rfl (by change 139 ≤ 265;decide) E136 rfl rfl rfl .none rfl
  obtain ⟨T136,F136,k136⟩ := i136Write h136.atPc E136
  obtain ⟨h139,m136⟩ := h136.same T136
  by_cases ok : steps*z.row.growth ≤ z.free
  · simp only [ite_eq_left ok]
    obtain ⟨s141,E139⟩ : ∃ t, t = step i139 s139 := ⟨_,rfl⟩
    have p139 := atom ha h139 (op:=i139) rfl (by change 141 ≤ 265;decide) E139 rfl rfl rfl .none rfl
    have flag139 : Cc.eval .b s139.flags = false := by
      rw [F136,((k132 .rax (by decide)).trans ((k128 .rax (by decide)).trans arg6)),v132,below _ _ (cur.valid.freeLt he) ((limitTest cur.valid).mp bound)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T139,k139,_⟩ := jump139 ha h139.atPc h139.guard E139 false flag139
    obtain ⟨h141,m139⟩ := h139.same T139
    exact ⟨s141,⟨h141,
        ((congrArg (fun b => b.get .rdi) k139).trans ((congrArg (fun b => b.get .rdi) k136).trans ((k132 .rdi (by decide)).trans ((k128 .rdi (by decide)).trans arg0)))),
        ((congrArg (fun b => b.get .r8) k139).trans ((congrArg (fun b => b.get .r8) k136).trans ((k132 .r8 (by decide)).trans ((k128 .r8 (by decide)).trans arg1)))),
        ((congrArg (fun b => b.get .r10) k139).trans ((congrArg (fun b => b.get .r10) k136).trans ((k132 .r10 (by decide)).trans ((k128 .r10 (by decide)).trans arg2)))),
        ((congrArg (fun b => b.get .r9) k139).trans ((congrArg (fun b => b.get .r9) k136).trans ((k132 .r9 (by decide)).trans ((k128 .r9 (by decide)).trans arg3)))),
        ((congrArg (fun b => b.get .r11) k139).trans ((congrArg (fun b => b.get .r11) k136).trans ((k132 .r11 (by decide)).trans ((k128 .r11 (by decide)).trans arg4)))),
        ((congrArg (fun b => b.get .rbx) k139).trans ((congrArg (fun b => b.get .rbx) k136).trans ((k132 .rbx (by decide)).trans ((k128 .rbx (by decide)).trans arg7)))),
        ((congrArg (fun b => b.get .rbp) k139).trans ((congrArg (fun b => b.get .rbp) k136).trans ((k132 .rbp (by decide)).trans ((k128 .rbp (by decide)).trans arg8)))),
        ((congrArg (fun b => b.get .r12) k139).trans ((congrArg (fun b => b.get .r12) k136).trans ((k132 .r12 (by decide)).trans ((k128 .r12 (by decide)).trans arg9)))),
        ((congrArg (fun b => b.get .r13) k139).trans ((congrArg (fun b => b.get .r13) k136).trans ((k132 .r13 (by decide)).trans ((k128 .r13 (by decide)).trans arg10)))),
        ((congrArg (fun b => b.get .r14) k139).trans ((congrArg (fun b => b.get .r14) k136).trans ((k132 .r14 (by decide)).trans ((k128 .r14 (by decide)).trans arg11)))),
        ((congrArg (fun b => b.get .r15) k139).trans ((congrArg (fun b => b.get .r15) k136).trans ((k132 .r15 (by decide)).trans ((k128 .r15 (by decide)).trans arg12)))),
        ((congrArg Mem.read m139).trans ((congrArg Mem.read m136).trans ((congrArg Mem.read m132).trans ((congrArg Mem.read m128).trans mem))))⟩,
      (p128.join (p132.join (p136.join p139)))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s259,E139⟩ : ∃ t, t = step i139 s139 := ⟨_,rfl⟩
    have p139 := atom ha h139 (op:=i139) rfl (by change 141 ≤ 265;decide) E139 rfl rfl rfl .none rfl
    have flag139 : Cc.eval .b s139.flags = true := by
      rw [F136,((k132 .rax (by decide)).trans ((k128 .rax (by decide)).trans arg6)),v132,below _ _ (cur.valid.freeLt he) ((limitTest cur.valid).mp bound)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T139,k139,_⟩ := jump139 ha h139.atPc h139.guard E139 true flag139
    obtain ⟨h259,m139⟩ := h139.same T139
    exact ⟨s259,⟨h259,
        ((congrArg (fun b => b.get .rbx) k139).trans ((congrArg (fun b => b.get .rbx) k136).trans ((k132 .rbx (by decide)).trans ((k128 .rbx (by decide)).trans arg7)))),
        ((congrArg (fun b => b.get .rbp) k139).trans ((congrArg (fun b => b.get .rbp) k136).trans ((k132 .rbp (by decide)).trans ((k128 .rbp (by decide)).trans arg8)))),
        ((congrArg (fun b => b.get .r12) k139).trans ((congrArg (fun b => b.get .r12) k136).trans ((k132 .r12 (by decide)).trans ((k128 .r12 (by decide)).trans arg9)))),
        ((congrArg (fun b => b.get .r13) k139).trans ((congrArg (fun b => b.get .r13) k136).trans ((k132 .r13 (by decide)).trans ((k128 .r13 (by decide)).trans arg10)))),
        ((congrArg (fun b => b.get .r14) k139).trans ((congrArg (fun b => b.get .r14) k136).trans ((k132 .r14 (by decide)).trans ((k128 .r14 (by decide)).trans arg11)))),
        ((congrArg (fun b => b.get .r15) k139).trans ((congrArg (fun b => b.get .r15) k136).trans ((k132 .r15 (by decide)).trans ((k128 .r15 (by decide)).trans arg12)))),
        ((congrArg Mem.read m139).trans ((congrArg Mem.read m136).trans ((congrArg Mem.read m132).trans ((congrArg Mem.read m128).trans mem))))⟩,
      (p128.join (p132.join (p136.join p139)))⟩

end Lantern.X86_64.SlotsRoom

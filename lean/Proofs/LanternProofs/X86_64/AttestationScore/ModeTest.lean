import LanternProofs.AttestationScore.Backend
import LanternProofs.X86_64.AttestationScore.Frame
namespace Lantern.X86_64.AttestationScore

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AttestationScore Lantern.Contract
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

theorem blockModeTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).modeTest i n w j s →
    ∃ t, (if selector m a = 3 then (backend e m a).fullTest i n w j t else (backend e m a).parentTest i n w j t) ∧ (backend e m a).segment s t (ticksModeTest a .x86_64) := by
  intro s88 i n w j hi hj hs
  obtain ⟨h88,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨s95,E88⟩ : ∃ t, t = step (i88 a.preset) s88 := ⟨_,rfl⟩
  have p88 := atom ha h88 (op:=(i88 a.preset)) rfl (by change 95 ≤ 306;decide) E88 rfl rfl rfl .none rfl
  obtain ⟨T88,U88,k88⟩ := i88Write a.preset h88.atPc E88
  obtain ⟨h95,m88⟩ := h88.same T88
  have v88 : s95.regs.get .rax = addr (offset a j) := by rw [U88,arg7,← BitVec.ofNat_mul] <;> rfl
  obtain ⟨s98,E95⟩ : ∃ t, t = step i95 s95 := ⟨_,rfl⟩
  have p95 := atom ha h95 (op:=i95) rfl (by change 98 ≤ 306;decide) E95 rfl rfl rfl .none rfl
  obtain ⟨T95,U95,k95⟩ := i95Write h95.atPc E95
  obtain ⟨h98,m95⟩ := h95.same T95
  have v95 : s98.regs.get .rax = addr (node a j) := by rw [U95,v88,((k88 .r8 (by decide)).trans arg3),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s102,E98⟩ : ∃ t, t = step i98 s98 := ⟨_,rfl⟩
  have L98 : s98.regs.get .rsi + 8 = addr (a.query+8) := by rw [((k95 .rsi (by decide)).trans ((k88 .rsi (by decide)).trans arg0))] <;> exact addrPlus _ 8
  have A98 : accessOf i98 s98 = [⟨false,addr (a.query+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i98,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L98
  have p98 := atom ha h98 (op:=i98) rfl (by change 102 ≤ 306;decide) E98 rfl rfl rfl (.read (a.query+8)) A98
  obtain ⟨T98,U98,k98⟩ := i98Write h98.atPc E98
  obtain ⟨h102,m98⟩ := h98.same T98
  have v98 : s102.regs.get .rdi = addr (selector m a) := by rw [U98,L98,h98.read ha he (he.queryWord (i:=8) (by simp)) (rfl)] <;> rfl
  obtain ⟨s106,E102⟩ : ∃ t, t = step i102 s102 := ⟨_,rfl⟩
  have p102 := atom ha h102 (op:=i102) rfl (by change 106 ≤ 306;decide) E102 rfl rfl rfl .none rfl
  obtain ⟨T102,F102,k102⟩ := i102Write h102.atPc E102
  obtain ⟨h106,m102⟩ := h102.same T102
  have hx : selector m a < cap := SeenSize.u64At_lt ..
  have hy : 3 < cap := by decide
  have hh : addr (selector m a) = addr (3) ↔ selector m a = 3 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : selector m a = 3
  · simp only [ite_eq_left ok]
    have same : addr (selector m a) = addr (3) := hh.mpr ok
    obtain ⟨s167,E106⟩ : ∃ t, t = step i106 s106 := ⟨_,rfl⟩
    have p106 := atom ha h106 (op:=i106) rfl (by change 108 ≤ 306;decide) E106 rfl rfl rfl .none rfl
    have flag106 : Cc.eval .e s106.flags = true := by
      rw [F102,v98,show (3 : Val) = addr 3 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T106,k106,_⟩ := jump106 ha h106.atPc h106.guard E106 true flag106
    obtain ⟨h167,m106⟩ := h106.same T106
    exact ⟨s167,⟨h167,
        ((congrArg (fun b => b.get .rsi) k106).trans ((congrArg (fun b => b.get .rsi) k102).trans ((k98 .rsi (by decide)).trans ((k95 .rsi (by decide)).trans ((k88 .rsi (by decide)).trans arg0))))),
        ((congrArg (fun b => b.get .rdx) k106).trans ((congrArg (fun b => b.get .rdx) k102).trans ((k98 .rdx (by decide)).trans ((k95 .rdx (by decide)).trans ((k88 .rdx (by decide)).trans arg1))))),
        ((congrArg (fun b => b.get .rcx) k106).trans ((congrArg (fun b => b.get .rcx) k102).trans ((k98 .rcx (by decide)).trans ((k95 .rcx (by decide)).trans ((k88 .rcx (by decide)).trans arg2))))),
        ((congrArg (fun b => b.get .r8) k106).trans ((congrArg (fun b => b.get .r8) k102).trans ((k98 .r8 (by decide)).trans ((k95 .r8 (by decide)).trans ((k88 .r8 (by decide)).trans arg3))))),
        ((congrArg (fun b => b.get .r9) k106).trans ((congrArg (fun b => b.get .r9) k102).trans ((k98 .r9 (by decide)).trans ((k95 .r9 (by decide)).trans ((k88 .r9 (by decide)).trans arg4))))),
        ((congrArg (fun b => b.get .r10) k106).trans ((congrArg (fun b => b.get .r10) k102).trans ((k98 .r10 (by decide)).trans ((k95 .r10 (by decide)).trans ((k88 .r10 (by decide)).trans arg5))))),
        ((congrArg (fun b => b.get .r11) k106).trans ((congrArg (fun b => b.get .r11) k102).trans ((k98 .r11 (by decide)).trans ((k95 .r11 (by decide)).trans ((k88 .r11 (by decide)).trans arg6))))),
        ((congrArg (fun b => b.get .rax) k106).trans ((congrArg (fun b => b.get .rax) k102).trans ((k98 .rax (by decide)).trans v95))),
        ((congrArg (fun b => b.get .rbx) k106).trans ((congrArg (fun b => b.get .rbx) k102).trans ((k98 .rbx (by decide)).trans ((k95 .rbx (by decide)).trans ((k88 .rbx (by decide)).trans arg8))))),
        ((congrArg (fun b => b.get .rbp) k106).trans ((congrArg (fun b => b.get .rbp) k102).trans ((k98 .rbp (by decide)).trans ((k95 .rbp (by decide)).trans ((k88 .rbp (by decide)).trans arg9))))),
        ((congrArg (fun b => b.get .r12) k106).trans ((congrArg (fun b => b.get .r12) k102).trans ((k98 .r12 (by decide)).trans ((k95 .r12 (by decide)).trans ((k88 .r12 (by decide)).trans arg10))))),
        ((congrArg (fun b => b.get .r13) k106).trans ((congrArg (fun b => b.get .r13) k102).trans ((k98 .r13 (by decide)).trans ((k95 .r13 (by decide)).trans ((k88 .r13 (by decide)).trans arg11))))),
        ((congrArg (fun b => b.get .r14) k106).trans ((congrArg (fun b => b.get .r14) k102).trans ((k98 .r14 (by decide)).trans ((k95 .r14 (by decide)).trans ((k88 .r14 (by decide)).trans arg12))))),
        ((congrArg (fun b => b.get .r15) k106).trans ((congrArg (fun b => b.get .r15) k102).trans ((k98 .r15 (by decide)).trans ((k95 .r15 (by decide)).trans ((k88 .r15 (by decide)).trans arg13))))),
        ((congrArg Mem.read m106).trans ((congrArg Mem.read m102).trans ((congrArg Mem.read m98).trans ((congrArg Mem.read m95).trans ((congrArg Mem.read m88).trans mem)))))⟩,
      (p88.join (p95.join (p98.join (p102.join p106))))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (selector m a) = addr (3) := fun eq => ok (hh.mp eq)
    obtain ⟨s108,E106⟩ : ∃ t, t = step i106 s106 := ⟨_,rfl⟩
    have p106 := atom ha h106 (op:=i106) rfl (by change 108 ≤ 306;decide) E106 rfl rfl rfl .none rfl
    have flag106 : Cc.eval .e s106.flags = false := by
      rw [F102,v98,show (3 : Val) = addr 3 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T106,k106,_⟩ := jump106 ha h106.atPc h106.guard E106 false flag106
    obtain ⟨h108,m106⟩ := h106.same T106
    exact ⟨s108,⟨h108,
        ((congrArg (fun b => b.get .rsi) k106).trans ((congrArg (fun b => b.get .rsi) k102).trans ((k98 .rsi (by decide)).trans ((k95 .rsi (by decide)).trans ((k88 .rsi (by decide)).trans arg0))))),
        ((congrArg (fun b => b.get .rdx) k106).trans ((congrArg (fun b => b.get .rdx) k102).trans ((k98 .rdx (by decide)).trans ((k95 .rdx (by decide)).trans ((k88 .rdx (by decide)).trans arg1))))),
        ((congrArg (fun b => b.get .rcx) k106).trans ((congrArg (fun b => b.get .rcx) k102).trans ((k98 .rcx (by decide)).trans ((k95 .rcx (by decide)).trans ((k88 .rcx (by decide)).trans arg2))))),
        ((congrArg (fun b => b.get .r8) k106).trans ((congrArg (fun b => b.get .r8) k102).trans ((k98 .r8 (by decide)).trans ((k95 .r8 (by decide)).trans ((k88 .r8 (by decide)).trans arg3))))),
        ((congrArg (fun b => b.get .r9) k106).trans ((congrArg (fun b => b.get .r9) k102).trans ((k98 .r9 (by decide)).trans ((k95 .r9 (by decide)).trans ((k88 .r9 (by decide)).trans arg4))))),
        ((congrArg (fun b => b.get .r10) k106).trans ((congrArg (fun b => b.get .r10) k102).trans ((k98 .r10 (by decide)).trans ((k95 .r10 (by decide)).trans ((k88 .r10 (by decide)).trans arg5))))),
        ((congrArg (fun b => b.get .r11) k106).trans ((congrArg (fun b => b.get .r11) k102).trans ((k98 .r11 (by decide)).trans ((k95 .r11 (by decide)).trans ((k88 .r11 (by decide)).trans arg6))))),
        ((congrArg (fun b => b.get .rax) k106).trans ((congrArg (fun b => b.get .rax) k102).trans ((k98 .rax (by decide)).trans v95))),
        ((congrArg (fun b => b.get .rbx) k106).trans ((congrArg (fun b => b.get .rbx) k102).trans ((k98 .rbx (by decide)).trans ((k95 .rbx (by decide)).trans ((k88 .rbx (by decide)).trans arg8))))),
        ((congrArg (fun b => b.get .rbp) k106).trans ((congrArg (fun b => b.get .rbp) k102).trans ((k98 .rbp (by decide)).trans ((k95 .rbp (by decide)).trans ((k88 .rbp (by decide)).trans arg9))))),
        ((congrArg (fun b => b.get .r12) k106).trans ((congrArg (fun b => b.get .r12) k102).trans ((k98 .r12 (by decide)).trans ((k95 .r12 (by decide)).trans ((k88 .r12 (by decide)).trans arg10))))),
        ((congrArg (fun b => b.get .r13) k106).trans ((congrArg (fun b => b.get .r13) k102).trans ((k98 .r13 (by decide)).trans ((k95 .r13 (by decide)).trans ((k88 .r13 (by decide)).trans arg11))))),
        ((congrArg (fun b => b.get .r14) k106).trans ((congrArg (fun b => b.get .r14) k102).trans ((k98 .r14 (by decide)).trans ((k95 .r14 (by decide)).trans ((k88 .r14 (by decide)).trans arg12))))),
        ((congrArg (fun b => b.get .r15) k106).trans ((congrArg (fun b => b.get .r15) k102).trans ((k98 .r15 (by decide)).trans ((k95 .r15 (by decide)).trans ((k88 .r15 (by decide)).trans arg13))))),
        ((congrArg Mem.read m106).trans ((congrArg Mem.read m102).trans ((congrArg Mem.read m98).trans ((congrArg Mem.read m95).trans ((congrArg Mem.read m88).trans mem)))))⟩,
      (p88.join (p95.join (p98.join (p102.join p106))))⟩

end Lantern.X86_64.AttestationScore

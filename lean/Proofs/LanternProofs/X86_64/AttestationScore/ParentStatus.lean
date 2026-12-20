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

theorem blockParentStatus (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j y}, i+n+1 = a.validators → j < a.nodes → y < a.nodes → (backend e m a).parentStatus i n w j y s →
    ∃ t, (if invalid m a y = 1 then (backend e m a).nextV i n w t else (backend e m a).slotTest i n w j t) ∧ (backend e m a).segment s t (ticksParentStatus a y .x86_64) := by
  intro s121 i n w j y hi hj hyLive hs
  obtain ⟨h121,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,arg14,mem⟩ := hs
  obtain ⟨s128,E121⟩ : ∃ t, t = step (i121 a.preset) s121 := ⟨_,rfl⟩
  have p121 := atom ha h121 (op:=(i121 a.preset)) rfl (by change 128 ≤ 306;decide) E121 rfl rfl rfl .none rfl
  obtain ⟨T121,U121,k121⟩ := i121Write a.preset h121.atPc E121
  obtain ⟨h128,m121⟩ := h121.same T121
  have v121 : s128.regs.get .rdi = addr (offset a y) := by rw [U121,arg8,← BitVec.ofNat_mul] <;> rfl
  obtain ⟨s131,E128⟩ : ∃ t, t = step i128 s128 := ⟨_,rfl⟩
  have p128 := atom ha h128 (op:=i128) rfl (by change 131 ≤ 306;decide) E128 rfl rfl rfl .none rfl
  obtain ⟨T128,U128,k128⟩ := i128Write h128.atPc E128
  obtain ⟨h131,m128⟩ := h128.same T128
  have v128 : s131.regs.get .rdi = addr (node a y) := by rw [U128,v121,((k121 .r8 (by decide)).trans arg3),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s138,E131⟩ : ∃ t, t = step i131 s131 := ⟨_,rfl⟩
  have L131 : s131.regs.get .rdi + 208 = addr (node a y+208) := by rw [v128] <;> exact addrPlus _ 208
  have A131 : accessOf i131 s131 = [⟨false,addr (node a y+208),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i131,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L131
  have p131 := atom ha h131 (op:=i131) rfl (by change 138 ≤ 306;decide) E131 rfl rfl rfl (.read (node a y+208)) A131
  obtain ⟨T131,U131,k131⟩ := i131Write h131.atPc E131
  obtain ⟨h138,m131⟩ := h131.same T131
  have v131 : s138.regs.get .rdi = addr (invalid m a y) := by rw [U131,L131,h131.read ha he (he.nodeWord hyLive (by simp)) (rfl)] <;> rfl
  obtain ⟨s142,E138⟩ : ∃ t, t = step i138 s138 := ⟨_,rfl⟩
  have p138 := atom ha h138 (op:=i138) rfl (by change 142 ≤ 306;decide) E138 rfl rfl rfl .none rfl
  obtain ⟨T138,F138,k138⟩ := i138Write h138.atPc E138
  obtain ⟨h142,m138⟩ := h138.same T138
  have hx : invalid m a y < cap := SeenSize.u64At_lt ..
  have hy : 1 < cap := by decide
  have hh : addr (invalid m a y) = addr (1) ↔ invalid m a y = 1 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : invalid m a y = 1
  · simp only [ite_eq_left ok]
    have same : addr (invalid m a y) = addr (1) := hh.mpr ok
    obtain ⟨s270,E142⟩ : ∃ t, t = step i142 s142 := ⟨_,rfl⟩
    have p142 := atom ha h142 (op:=i142) rfl (by change 144 ≤ 306;decide) E142 rfl rfl rfl .none rfl
    have flag142 : Cc.eval .e s142.flags = true := by
      rw [F138,v131,show (1 : Val) = addr 1 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T142,k142,_⟩ := jump142 ha h142.atPc h142.guard E142 true flag142
    obtain ⟨h270,m142⟩ := h142.same T142
    exact ⟨s270,⟨h270,
        ((congrArg (fun b => b.get .rsi) k142).trans ((congrArg (fun b => b.get .rsi) k138).trans ((k131 .rsi (by decide)).trans ((k128 .rsi (by decide)).trans ((k121 .rsi (by decide)).trans arg0))))),
        ((congrArg (fun b => b.get .rdx) k142).trans ((congrArg (fun b => b.get .rdx) k138).trans ((k131 .rdx (by decide)).trans ((k128 .rdx (by decide)).trans ((k121 .rdx (by decide)).trans arg1))))),
        ((congrArg (fun b => b.get .rcx) k142).trans ((congrArg (fun b => b.get .rcx) k138).trans ((k131 .rcx (by decide)).trans ((k128 .rcx (by decide)).trans ((k121 .rcx (by decide)).trans arg2))))),
        ((congrArg (fun b => b.get .r8) k142).trans ((congrArg (fun b => b.get .r8) k138).trans ((k131 .r8 (by decide)).trans ((k128 .r8 (by decide)).trans ((k121 .r8 (by decide)).trans arg3))))),
        ((congrArg (fun b => b.get .r9) k142).trans ((congrArg (fun b => b.get .r9) k138).trans ((k131 .r9 (by decide)).trans ((k128 .r9 (by decide)).trans ((k121 .r9 (by decide)).trans arg4))))),
        ((congrArg (fun b => b.get .r10) k142).trans ((congrArg (fun b => b.get .r10) k138).trans ((k131 .r10 (by decide)).trans ((k128 .r10 (by decide)).trans ((k121 .r10 (by decide)).trans arg5))))),
        ((congrArg (fun b => b.get .r11) k142).trans ((congrArg (fun b => b.get .r11) k138).trans ((k131 .r11 (by decide)).trans ((k128 .r11 (by decide)).trans ((k121 .r11 (by decide)).trans arg6))))),
        ((congrArg (fun b => b.get .rbx) k142).trans ((congrArg (fun b => b.get .rbx) k138).trans ((k131 .rbx (by decide)).trans ((k128 .rbx (by decide)).trans ((k121 .rbx (by decide)).trans arg9))))),
        ((congrArg (fun b => b.get .rbp) k142).trans ((congrArg (fun b => b.get .rbp) k138).trans ((k131 .rbp (by decide)).trans ((k128 .rbp (by decide)).trans ((k121 .rbp (by decide)).trans arg10))))),
        ((congrArg (fun b => b.get .r12) k142).trans ((congrArg (fun b => b.get .r12) k138).trans ((k131 .r12 (by decide)).trans ((k128 .r12 (by decide)).trans ((k121 .r12 (by decide)).trans arg11))))),
        ((congrArg (fun b => b.get .r13) k142).trans ((congrArg (fun b => b.get .r13) k138).trans ((k131 .r13 (by decide)).trans ((k128 .r13 (by decide)).trans ((k121 .r13 (by decide)).trans arg12))))),
        ((congrArg (fun b => b.get .r14) k142).trans ((congrArg (fun b => b.get .r14) k138).trans ((k131 .r14 (by decide)).trans ((k128 .r14 (by decide)).trans ((k121 .r14 (by decide)).trans arg13))))),
        ((congrArg (fun b => b.get .r15) k142).trans ((congrArg (fun b => b.get .r15) k138).trans ((k131 .r15 (by decide)).trans ((k128 .r15 (by decide)).trans ((k121 .r15 (by decide)).trans arg14))))),
        ((congrArg Mem.read m142).trans ((congrArg Mem.read m138).trans ((congrArg Mem.read m131).trans ((congrArg Mem.read m128).trans ((congrArg Mem.read m121).trans mem)))))⟩,
      (p121.join (p128.join (p131.join (p138.join p142))))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (invalid m a y) = addr (1) := fun eq => ok (hh.mp eq)
    obtain ⟨s144,E142⟩ : ∃ t, t = step i142 s142 := ⟨_,rfl⟩
    have p142 := atom ha h142 (op:=i142) rfl (by change 144 ≤ 306;decide) E142 rfl rfl rfl .none rfl
    have flag142 : Cc.eval .e s142.flags = false := by
      rw [F138,v131,show (1 : Val) = addr 1 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T142,k142,_⟩ := jump142 ha h142.atPc h142.guard E142 false flag142
    obtain ⟨h144,m142⟩ := h142.same T142
    exact ⟨s144,⟨h144,
        ((congrArg (fun b => b.get .rsi) k142).trans ((congrArg (fun b => b.get .rsi) k138).trans ((k131 .rsi (by decide)).trans ((k128 .rsi (by decide)).trans ((k121 .rsi (by decide)).trans arg0))))),
        ((congrArg (fun b => b.get .rdx) k142).trans ((congrArg (fun b => b.get .rdx) k138).trans ((k131 .rdx (by decide)).trans ((k128 .rdx (by decide)).trans ((k121 .rdx (by decide)).trans arg1))))),
        ((congrArg (fun b => b.get .rcx) k142).trans ((congrArg (fun b => b.get .rcx) k138).trans ((k131 .rcx (by decide)).trans ((k128 .rcx (by decide)).trans ((k121 .rcx (by decide)).trans arg2))))),
        ((congrArg (fun b => b.get .r8) k142).trans ((congrArg (fun b => b.get .r8) k138).trans ((k131 .r8 (by decide)).trans ((k128 .r8 (by decide)).trans ((k121 .r8 (by decide)).trans arg3))))),
        ((congrArg (fun b => b.get .r9) k142).trans ((congrArg (fun b => b.get .r9) k138).trans ((k131 .r9 (by decide)).trans ((k128 .r9 (by decide)).trans ((k121 .r9 (by decide)).trans arg4))))),
        ((congrArg (fun b => b.get .r10) k142).trans ((congrArg (fun b => b.get .r10) k138).trans ((k131 .r10 (by decide)).trans ((k128 .r10 (by decide)).trans ((k121 .r10 (by decide)).trans arg5))))),
        ((congrArg (fun b => b.get .r11) k142).trans ((congrArg (fun b => b.get .r11) k138).trans ((k131 .r11 (by decide)).trans ((k128 .r11 (by decide)).trans ((k121 .r11 (by decide)).trans arg6))))),
        ((congrArg (fun b => b.get .rax) k142).trans ((congrArg (fun b => b.get .rax) k138).trans ((k131 .rax (by decide)).trans ((k128 .rax (by decide)).trans ((k121 .rax (by decide)).trans arg7))))),
        ((congrArg (fun b => b.get .rbx) k142).trans ((congrArg (fun b => b.get .rbx) k138).trans ((k131 .rbx (by decide)).trans ((k128 .rbx (by decide)).trans ((k121 .rbx (by decide)).trans arg9))))),
        ((congrArg (fun b => b.get .rbp) k142).trans ((congrArg (fun b => b.get .rbp) k138).trans ((k131 .rbp (by decide)).trans ((k128 .rbp (by decide)).trans ((k121 .rbp (by decide)).trans arg10))))),
        ((congrArg (fun b => b.get .r12) k142).trans ((congrArg (fun b => b.get .r12) k138).trans ((k131 .r12 (by decide)).trans ((k128 .r12 (by decide)).trans ((k121 .r12 (by decide)).trans arg11))))),
        ((congrArg (fun b => b.get .r13) k142).trans ((congrArg (fun b => b.get .r13) k138).trans ((k131 .r13 (by decide)).trans ((k128 .r13 (by decide)).trans ((k121 .r13 (by decide)).trans arg12))))),
        ((congrArg (fun b => b.get .r14) k142).trans ((congrArg (fun b => b.get .r14) k138).trans ((k131 .r14 (by decide)).trans ((k128 .r14 (by decide)).trans ((k121 .r14 (by decide)).trans arg13))))),
        ((congrArg (fun b => b.get .r15) k142).trans ((congrArg (fun b => b.get .r15) k138).trans ((k131 .r15 (by decide)).trans ((k128 .r15 (by decide)).trans ((k121 .r15 (by decide)).trans arg14))))),
        ((congrArg Mem.read m142).trans ((congrArg Mem.read m138).trans ((congrArg Mem.read m131).trans ((congrArg Mem.read m128).trans ((congrArg Mem.read m121).trans mem)))))⟩,
      (p121.join (p128.join (p131.join (p138.join p142))))⟩

end Lantern.X86_64.AttestationScore

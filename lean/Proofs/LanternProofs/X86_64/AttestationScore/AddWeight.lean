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

theorem blockAddWeight (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).addWeight i n w s →
    ∃ t, (if subtotal w + balance m a i < cap then (backend e m a).nextV i n (w+balance m a i) t else (backend e m a).carry i n w t) ∧ (backend e m a).segment s t (ticksAddWeight a i .x86_64) := by
  intro s257 i n w hi hs
  obtain ⟨h257,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs

  have hy : balance m a i < cap := SeenSize.u64At_lt ..
  have hw : subtotal w < cap := Nat.mod_lt _ (by decide)
  have sumEq : addr (subtotal w + balance m a i) = addr (subtotal (w+balance m a i)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr,BitVec.toNat_ofNat,subtotal,cap,Nat.mod_mod,Nat.mod_add_mod]
  have same (ok : subtotal w + balance m a i < cap) :
      packed (n+1) w = packed (n+1) (w+balance m a i) := by
    unfold packed
    by_cases h : w < cap
    · rw [show subtotal w = w from Nat.mod_eq_of_lt h] at ok
      rw [ite_eq_left h,ite_eq_left ok]
    · rw [ite_eq_right h,ite_eq_right (by omega)]
  obtain ⟨s261,E257⟩ : ∃ t, t = step i257 s257 := ⟨_,rfl⟩
  have L257 : s257.regs.get .rcx + 16 = addr (member a i+16) := by rw [arg2] <;> exact addrPlus _ 16
  have A257 : accessOf i257 s257 = [⟨false,addr (member a i+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i257,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L257
  have p257 := atom ha h257 (op:=i257) rfl (by change 261 ≤ 306;decide) E257 rfl rfl rfl (.read (member a i+16)) A257
  obtain ⟨T257,U257,k257⟩ := i257Write h257.atPc E257
  obtain ⟨h261,m257⟩ := h257.same T257
  have v257 : s261.regs.get .rax = addr (balance m a i) := by rw [U257,L257,h257.read ha he (he.memberWord (k:=16) (by omega) (by simp)) (rfl)] <;> rfl
  obtain ⟨s264,E261⟩ : ∃ t, t = step i261 s261 := ⟨_,rfl⟩
  have p261 := atom ha h261 (op:=i261) rfl (by change 264 ≤ 306;decide) E261 rfl rfl rfl .none rfl
  obtain ⟨T261,U261,F261,k261⟩ := i261Write h261.atPc E261
  obtain ⟨h264,m261⟩ := h261.same T261
  have v261 : s264.regs.get .r11 = addr (subtotal w+balance m a i) := by rw [U261,((k257 .r11 (by decide)).trans arg6),v257,addrPlus] <;> rfl
  by_cases ok : subtotal w + balance m a i < cap
  · simp only [ite_eq_left ok]
    obtain ⟨s270,E264⟩ : ∃ t, t = step i264 s264 := ⟨_,rfl⟩
    have p264 := atom ha h264 (op:=i264) rfl (by change 266 ≤ 306;decide) E264 rfl rfl rfl .none rfl
    have flag264 : Cc.eval .ae s264.flags = true := by
      rw [F261,((k257 .r11 (by decide)).trans arg6),v257];change (!Cc.eval .b (Flags.add .q _ _ _)) = _;rw [carry,addrNat hw,addrNat hy];simp [cap] at * <;> omega
    obtain ⟨T264,k264,_⟩ := jump264 ha h264.atPc h264.guard E264 true flag264
    obtain ⟨h270,m264⟩ := h264.same T264
    exact ⟨s270,⟨h270,
        ((congrArg (fun b => b.get .rsi) k264).trans ((k261 .rsi (by decide)).trans ((k257 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k264).trans ((k261 .rdx (by decide)).trans ((k257 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k264).trans ((k261 .rcx (by decide)).trans ((k257 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k264).trans ((k261 .r8 (by decide)).trans ((k257 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k264).trans ((k261 .r9 (by decide)).trans ((k257 .r9 (by decide)).trans arg4))),
        (((congrArg (fun b => b.get .r10) k264).trans ((k261 .r10 (by decide)).trans ((k257 .r10 (by decide)).trans arg5))).trans (congrArg addr (same ok))),
        (((congrArg (fun b => b.get .r11) k264).trans v261).trans sumEq),
        ((congrArg (fun b => b.get .rbx) k264).trans ((k261 .rbx (by decide)).trans ((k257 .rbx (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbp) k264).trans ((k261 .rbp (by decide)).trans ((k257 .rbp (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r12) k264).trans ((k261 .r12 (by decide)).trans ((k257 .r12 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r13) k264).trans ((k261 .r13 (by decide)).trans ((k257 .r13 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r14) k264).trans ((k261 .r14 (by decide)).trans ((k257 .r14 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r15) k264).trans ((k261 .r15 (by decide)).trans ((k257 .r15 (by decide)).trans arg12))),
        ((congrArg Mem.read m264).trans ((congrArg Mem.read m261).trans ((congrArg Mem.read m257).trans mem)))⟩,
      (p257.join (p261.join p264))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s266,E264⟩ : ∃ t, t = step i264 s264 := ⟨_,rfl⟩
    have p264 := atom ha h264 (op:=i264) rfl (by change 266 ≤ 306;decide) E264 rfl rfl rfl .none rfl
    have flag264 : Cc.eval .ae s264.flags = false := by
      rw [F261,((k257 .r11 (by decide)).trans arg6),v257];change (!Cc.eval .b (Flags.add .q _ _ _)) = _;rw [carry,addrNat hw,addrNat hy];simp [cap] at * <;> omega
    obtain ⟨T264,k264,_⟩ := jump264 ha h264.atPc h264.guard E264 false flag264
    obtain ⟨h266,m264⟩ := h264.same T264
    exact ⟨s266,⟨h266,
        ((congrArg (fun b => b.get .rsi) k264).trans ((k261 .rsi (by decide)).trans ((k257 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k264).trans ((k261 .rdx (by decide)).trans ((k257 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k264).trans ((k261 .rcx (by decide)).trans ((k257 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k264).trans ((k261 .r8 (by decide)).trans ((k257 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k264).trans ((k261 .r9 (by decide)).trans ((k257 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k264).trans ((k261 .r10 (by decide)).trans ((k257 .r10 (by decide)).trans arg5))),
        (((congrArg (fun b => b.get .r11) k264).trans v261).trans sumEq),
        ((congrArg (fun b => b.get .rbx) k264).trans ((k261 .rbx (by decide)).trans ((k257 .rbx (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbp) k264).trans ((k261 .rbp (by decide)).trans ((k257 .rbp (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r12) k264).trans ((k261 .r12 (by decide)).trans ((k257 .r12 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r13) k264).trans ((k261 .r13 (by decide)).trans ((k257 .r13 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r14) k264).trans ((k261 .r14 (by decide)).trans ((k257 .r14 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r15) k264).trans ((k261 .r15 (by decide)).trans ((k257 .r15 (by decide)).trans arg12))),
        ((congrArg Mem.read m264).trans ((congrArg Mem.read m261).trans ((congrArg Mem.read m257).trans mem)))⟩,
      (p257.join (p261.join p264))⟩

end Lantern.X86_64.AttestationScore

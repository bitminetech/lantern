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

theorem blockSelect (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).select i n w s →
    ∃ t, (if Lantern.Reference.BoostApplies.flags m a i = 18 then (backend e m a).invalid t else (backend e m a).present i n w t) ∧ (backend e m a).segment s t (ticksSelect a i .x86_64) := by
  intro s26 i n w hi hw hs
  obtain ⟨h26,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  have bits : addr (u64At m (member a i+24)) &&& addr 22 = addr (Lantern.Reference.BoostApplies.flags m a i) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨s30,E26⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  have L26 : s26.regs.get .r9 + 24 = addr (member a i+24) := by rw [arg5] <;> exact addrPlus _ 24
  have A26 : accessOf i26 s26 = [⟨false,addr (member a i+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L26
  have p26 := atom ha h26 (op:=i26) rfl (by change 30 ≤ 185;decide) E26 rfl rfl rfl (.read (member a i+24)) A26
  obtain ⟨T26,U26,k26⟩ := i26Write h26.atPc E26
  obtain ⟨h30,m26⟩ := h26.same T26
  have v26 : s30.regs.get .rax = addr (u64At m (member a i+24)) := by rw [U26,L26,h26.read ha he (he.memberWord (by omega) (Or.inr rfl)) (rfl)] <;> rfl
  obtain ⟨s34,E30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  have p30 := atom ha h30 (op:=i30) rfl (by change 34 ≤ 185;decide) E30 rfl rfl rfl .none rfl
  obtain ⟨T30,U30,k30⟩ := i30Write h30.atPc E30
  obtain ⟨h34,m30⟩ := h30.same T30
  have v30 : s34.regs.get .rax = addr (Lantern.Reference.BoostApplies.flags m a i) := by rw [U30,v26,show (22 : Val) = addr 22 from rfl,bits] <;> rfl
  obtain ⟨s38,E34⟩ : ∃ t, t = step i34 s34 := ⟨_,rfl⟩
  have p34 := atom ha h34 (op:=i34) rfl (by change 38 ≤ 185;decide) E34 rfl rfl rfl .none rfl
  obtain ⟨T34,F34,k34⟩ := i34Write h34.atPc E34
  obtain ⟨h38,m34⟩ := h34.same T34
  have hx : Lantern.Reference.BoostApplies.flags m a i < cap := by unfold Lantern.Reference.BoostApplies.flags;exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hy : 18 < cap := by decide
  have hh : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (18) ↔ Lantern.Reference.BoostApplies.flags m a i = 18 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : Lantern.Reference.BoostApplies.flags m a i = 18
  · simp only [ite_eq_left ok]
    have same : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (18) := hh.mpr ok
    obtain ⟨s179,E38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
    have p38 := atom ha h38 (op:=i38) rfl (by change 44 ≤ 185;decide) E38 rfl rfl rfl .none rfl
    have flag38 : Cc.eval .e s38.flags = true := by
      rw [F34,v30,show (18 : Val) = addr 18 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T38,k38,_⟩ := jump38 ha h38.atPc h38.guard E38 true flag38
    obtain ⟨h179,m38⟩ := h38.same T38
    exact ⟨s179,⟨h179,
        ((congrArg (fun b => b.get .rbx) k38).trans ((congrArg (fun b => b.get .rbx) k34).trans ((k30 .rbx (by decide)).trans ((k26 .rbx (by decide)).trans arg7)))),
        ((congrArg (fun b => b.get .rbp) k38).trans ((congrArg (fun b => b.get .rbp) k34).trans ((k30 .rbp (by decide)).trans ((k26 .rbp (by decide)).trans arg8)))),
        ((congrArg (fun b => b.get .r12) k38).trans ((congrArg (fun b => b.get .r12) k34).trans ((k30 .r12 (by decide)).trans ((k26 .r12 (by decide)).trans arg9)))),
        ((congrArg (fun b => b.get .r13) k38).trans ((congrArg (fun b => b.get .r13) k34).trans ((k30 .r13 (by decide)).trans ((k26 .r13 (by decide)).trans arg10)))),
        ((congrArg (fun b => b.get .r14) k38).trans ((congrArg (fun b => b.get .r14) k34).trans ((k30 .r14 (by decide)).trans ((k26 .r14 (by decide)).trans arg11)))),
        ((congrArg (fun b => b.get .r15) k38).trans ((congrArg (fun b => b.get .r15) k34).trans ((k30 .r15 (by decide)).trans ((k26 .r15 (by decide)).trans arg12)))),
        ((congrArg Mem.read m38).trans ((congrArg Mem.read m34).trans ((congrArg Mem.read m30).trans ((congrArg Mem.read m26).trans mem))))⟩,
      (p26.join (p30.join (p34.join p38)))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (Lantern.Reference.BoostApplies.flags m a i) = addr (18) := fun eq => ok (hh.mp eq)
    obtain ⟨s44,E38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
    have p38 := atom ha h38 (op:=i38) rfl (by change 44 ≤ 185;decide) E38 rfl rfl rfl .none rfl
    have flag38 : Cc.eval .e s38.flags = false := by
      rw [F34,v30,show (18 : Val) = addr 18 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T38,k38,_⟩ := jump38 ha h38.atPc h38.guard E38 false flag38
    obtain ⟨h44,m38⟩ := h38.same T38
    exact ⟨s44,⟨h44,
        ((congrArg (fun b => b.get .rdi) k38).trans ((congrArg (fun b => b.get .rdi) k34).trans ((k30 .rdi (by decide)).trans ((k26 .rdi (by decide)).trans arg0)))),
        ((congrArg (fun b => b.get .rsi) k38).trans ((congrArg (fun b => b.get .rsi) k34).trans ((k30 .rsi (by decide)).trans ((k26 .rsi (by decide)).trans arg1)))),
        ((congrArg (fun b => b.get .rdx) k38).trans ((congrArg (fun b => b.get .rdx) k34).trans ((k30 .rdx (by decide)).trans ((k26 .rdx (by decide)).trans arg2)))),
        ((congrArg (fun b => b.get .rcx) k38).trans ((congrArg (fun b => b.get .rcx) k34).trans ((k30 .rcx (by decide)).trans ((k26 .rcx (by decide)).trans arg3)))),
        ((congrArg (fun b => b.get .r8) k38).trans ((congrArg (fun b => b.get .r8) k34).trans ((k30 .r8 (by decide)).trans ((k26 .r8 (by decide)).trans arg4)))),
        ((congrArg (fun b => b.get .r9) k38).trans ((congrArg (fun b => b.get .r9) k34).trans ((k30 .r9 (by decide)).trans ((k26 .r9 (by decide)).trans arg5)))),
        ((congrArg (fun b => b.get .r10) k38).trans ((congrArg (fun b => b.get .r10) k34).trans ((k30 .r10 (by decide)).trans ((k26 .r10 (by decide)).trans arg6)))),
        ((congrArg (fun b => b.get .rax) k38).trans ((congrArg (fun b => b.get .rax) k34).trans v30)),
        ((congrArg (fun b => b.get .rbx) k38).trans ((congrArg (fun b => b.get .rbx) k34).trans ((k30 .rbx (by decide)).trans ((k26 .rbx (by decide)).trans arg7)))),
        ((congrArg (fun b => b.get .rbp) k38).trans ((congrArg (fun b => b.get .rbp) k34).trans ((k30 .rbp (by decide)).trans ((k26 .rbp (by decide)).trans arg8)))),
        ((congrArg (fun b => b.get .r12) k38).trans ((congrArg (fun b => b.get .r12) k34).trans ((k30 .r12 (by decide)).trans ((k26 .r12 (by decide)).trans arg9)))),
        ((congrArg (fun b => b.get .r13) k38).trans ((congrArg (fun b => b.get .r13) k34).trans ((k30 .r13 (by decide)).trans ((k26 .r13 (by decide)).trans arg10)))),
        ((congrArg (fun b => b.get .r14) k38).trans ((congrArg (fun b => b.get .r14) k34).trans ((k30 .r14 (by decide)).trans ((k26 .r14 (by decide)).trans arg11)))),
        ((congrArg (fun b => b.get .r15) k38).trans ((congrArg (fun b => b.get .r15) k34).trans ((k30 .r15 (by decide)).trans ((k26 .r15 (by decide)).trans arg12)))),
        ((congrArg Mem.read m38).trans ((congrArg Mem.read m34).trans ((congrArg Mem.read m30).trans ((congrArg Mem.read m26).trans mem))))⟩,
      (p26.join (p30.join (p34.join p38)))⟩

end Lantern.X86_64.BoostApplies

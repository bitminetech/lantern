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

theorem blockAuthorTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).authorTest i n s →
    ∃ t, (if proposer m (node a i) = proposer m a.parent then (backend e m a).slotTest i n t else (backend e m a).nextB i n t) ∧ (backend e m a).segment s t (ticksAuthorTest a i .x86_64) := by
  intro s125 i n hi hs
  obtain ⟨h125,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs

  have smallNode (j : Nat) (hj : j < a.nodes) : node a j < cap := by
    have fit := (he.nodeWord hj (Or.inl rfl)).fits
    unfold Fits at fit;unfold cap;omega
  have smallParent : a.parent < cap := by
    obtain ⟨j,hj,r⟩ := he.live
    rw [r];exact smallNode j hj
  obtain ⟨s129,E125⟩ : ∃ t, t = step i125 s125 := ⟨_,rfl⟩
  have L125 : s125.regs.get .r9 + 72 = addr (node a i+72) := by rw [arg4] <;> exact addrPlus _ 72
  have A125 : accessOf i125 s125 = [⟨false,addr (node a i+72),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i125,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L125
  have p125 := atom ha h125 (op:=i125) rfl (by change 129 ≤ 185;decide) E125 rfl rfl rfl (.read (node a i+72)) A125
  obtain ⟨T125,U125,k125⟩ := i125Write h125.atPc E125
  obtain ⟨h129,m125⟩ := h125.same T125
  have v125 : s129.regs.get .rax = addr (proposer m (node a i)) := by rw [U125,L125,h125.read ha he (he.nodeWord (by omega) (Or.inr (Or.inl rfl))) (rfl)] <;> rfl
  obtain ⟨s132,E129⟩ : ∃ t, t = step i129 s129 := ⟨_,rfl⟩
  have p129 := atom ha h129 (op:=i129) rfl (by change 132 ≤ 185;decide) E129 rfl rfl rfl .none rfl
  obtain ⟨T129,F129,k129⟩ := i129Write h129.atPc E129
  obtain ⟨h132,m129⟩ := h129.same T129
  have hx : proposer m (node a i) < cap := SeenSize.u64At_lt ..
  have hy : proposer m a.parent < cap := SeenSize.u64At_lt ..
  have hh : addr (proposer m (node a i)) = addr (proposer m a.parent) ↔ proposer m (node a i) = proposer m a.parent := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : proposer m (node a i) = proposer m a.parent
  · simp only [ite_eq_left ok]
    have same : addr (proposer m (node a i)) = addr (proposer m a.parent) := hh.mpr ok
    obtain ⟨s134,E132⟩ : ∃ t, t = step i132 s132 := ⟨_,rfl⟩
    have p132 := atom ha h132 (op:=i132) rfl (by change 134 ≤ 185;decide) E132 rfl rfl rfl .none rfl
    have flag132 : Cc.eval .ne s132.flags = false := by
      rw [F129,v125,((k125 .r8 (by decide)).trans arg3)];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T132,k132,_⟩ := jump132 ha h132.atPc h132.guard E132 false flag132
    obtain ⟨h134,m132⟩ := h132.same T132
    exact ⟨s134,⟨h134,
        ((congrArg (fun b => b.get .rsi) k132).trans ((congrArg (fun b => b.get .rsi) k129).trans ((k125 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k132).trans ((congrArg (fun b => b.get .rdx) k129).trans ((k125 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k132).trans ((congrArg (fun b => b.get .rcx) k129).trans ((k125 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k132).trans ((congrArg (fun b => b.get .r8) k129).trans ((k125 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k132).trans ((congrArg (fun b => b.get .r9) k129).trans ((k125 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k132).trans ((congrArg (fun b => b.get .r10) k129).trans ((k125 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .rbx) k132).trans ((congrArg (fun b => b.get .rbx) k129).trans ((k125 .rbx (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbp) k132).trans ((congrArg (fun b => b.get .rbp) k129).trans ((k125 .rbp (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r12) k132).trans ((congrArg (fun b => b.get .r12) k129).trans ((k125 .r12 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r13) k132).trans ((congrArg (fun b => b.get .r13) k129).trans ((k125 .r13 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r14) k132).trans ((congrArg (fun b => b.get .r14) k129).trans ((k125 .r14 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r15) k132).trans ((congrArg (fun b => b.get .r15) k129).trans ((k125 .r15 (by decide)).trans arg11))),
        ((congrArg Mem.read m132).trans ((congrArg Mem.read m129).trans ((congrArg Mem.read m125).trans mem)))⟩,
      (p125.join (p129.join p132))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (proposer m (node a i)) = addr (proposer m a.parent) := fun eq => ok (hh.mp eq)
    obtain ⟨s143,E132⟩ : ∃ t, t = step i132 s132 := ⟨_,rfl⟩
    have p132 := atom ha h132 (op:=i132) rfl (by change 134 ≤ 185;decide) E132 rfl rfl rfl .none rfl
    have flag132 : Cc.eval .ne s132.flags = true := by
      rw [F129,v125,((k125 .r8 (by decide)).trans arg3)];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T132,k132,_⟩ := jump132 ha h132.atPc h132.guard E132 true flag132
    obtain ⟨h143,m132⟩ := h132.same T132
    exact ⟨s143,⟨h143,
        ((congrArg (fun b => b.get .rsi) k132).trans ((congrArg (fun b => b.get .rsi) k129).trans ((k125 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k132).trans ((congrArg (fun b => b.get .rdx) k129).trans ((k125 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k132).trans ((congrArg (fun b => b.get .rcx) k129).trans ((k125 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k132).trans ((congrArg (fun b => b.get .r8) k129).trans ((k125 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k132).trans ((congrArg (fun b => b.get .r9) k129).trans ((k125 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k132).trans ((congrArg (fun b => b.get .r10) k129).trans ((k125 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .rbx) k132).trans ((congrArg (fun b => b.get .rbx) k129).trans ((k125 .rbx (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbp) k132).trans ((congrArg (fun b => b.get .rbp) k129).trans ((k125 .rbp (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r12) k132).trans ((congrArg (fun b => b.get .r12) k129).trans ((k125 .r12 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r13) k132).trans ((congrArg (fun b => b.get .r13) k129).trans ((k125 .r13 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r14) k132).trans ((congrArg (fun b => b.get .r14) k129).trans ((k125 .r14 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r15) k132).trans ((congrArg (fun b => b.get .r15) k129).trans ((k125 .r15 (by decide)).trans arg11))),
        ((congrArg Mem.read m132).trans ((congrArg Mem.read m129).trans ((congrArg Mem.read m125).trans mem)))⟩,
      (p125.join (p129.join p132))⟩

end Lantern.X86_64.BoostApplies

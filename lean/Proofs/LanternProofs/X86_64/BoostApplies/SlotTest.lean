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

theorem blockSlotTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).slotTest i n s →
    ∃ t, (if slot m (node a i) = slot m a.parent then (backend e m a).deny t else (backend e m a).nextB i n t) ∧ (backend e m a).segment s t (ticksSlotTest a i .x86_64) := by
  intro s134 i n hi hs
  obtain ⟨h134,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs

  have smallNode (j : Nat) (hj : j < a.nodes) : node a j < cap := by
    have fit := (he.nodeWord hj (Or.inl rfl)).fits
    unfold Fits at fit;unfold cap;omega
  have smallParent : a.parent < cap := by
    obtain ⟨j,hj,r⟩ := he.live
    rw [r];exact smallNode j hj
  obtain ⟨s138,E134⟩ : ∃ t, t = step i134 s134 := ⟨_,rfl⟩
  have L134 : s134.regs.get .r9 + 64 = addr (node a i+64) := by rw [arg4] <;> exact addrPlus _ 64
  have A134 : accessOf i134 s134 = [⟨false,addr (node a i+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i134,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L134
  have p134 := atom ha h134 (op:=i134) rfl (by change 138 ≤ 185;decide) E134 rfl rfl rfl (.read (node a i+64)) A134
  obtain ⟨T134,U134,k134⟩ := i134Write h134.atPc E134
  obtain ⟨h138,m134⟩ := h134.same T134
  have v134 : s138.regs.get .rax = addr (slot m (node a i)) := by rw [U134,L134,h134.read ha he (he.nodeWord (by omega) (Or.inl rfl)) (rfl)] <;> rfl
  obtain ⟨s141,E138⟩ : ∃ t, t = step i138 s138 := ⟨_,rfl⟩
  have p138 := atom ha h138 (op:=i138) rfl (by change 141 ≤ 185;decide) E138 rfl rfl rfl .none rfl
  obtain ⟨T138,F138,k138⟩ := i138Write h138.atPc E138
  obtain ⟨h141,m138⟩ := h138.same T138
  have hx : slot m (node a i) < cap := SeenSize.u64At_lt ..
  have hy : slot m a.parent < cap := SeenSize.u64At_lt ..
  have hh : addr (slot m (node a i)) = addr (slot m a.parent) ↔ slot m (node a i) = slot m a.parent := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : slot m (node a i) = slot m a.parent
  · simp only [ite_eq_left ok]
    have same : addr (slot m (node a i)) = addr (slot m a.parent) := hh.mpr ok
    obtain ⟨s167,E141⟩ : ∃ t, t = step i141 s141 := ⟨_,rfl⟩
    have p141 := atom ha h141 (op:=i141) rfl (by change 143 ≤ 185;decide) E141 rfl rfl rfl .none rfl
    have flag141 : Cc.eval .e s141.flags = true := by
      rw [F138,v134,((k134 .rdx (by decide)).trans arg1)];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T141,k141,_⟩ := jump141 ha h141.atPc h141.guard E141 true flag141
    obtain ⟨h167,m141⟩ := h141.same T141
    exact ⟨s167,⟨h167,
        ((congrArg (fun b => b.get .rcx) k141).trans ((congrArg (fun b => b.get .rcx) k138).trans ((k134 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .rbx) k141).trans ((congrArg (fun b => b.get .rbx) k138).trans ((k134 .rbx (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbp) k141).trans ((congrArg (fun b => b.get .rbp) k138).trans ((k134 .rbp (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r12) k141).trans ((congrArg (fun b => b.get .r12) k138).trans ((k134 .r12 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r13) k141).trans ((congrArg (fun b => b.get .r13) k138).trans ((k134 .r13 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r14) k141).trans ((congrArg (fun b => b.get .r14) k138).trans ((k134 .r14 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r15) k141).trans ((congrArg (fun b => b.get .r15) k138).trans ((k134 .r15 (by decide)).trans arg11))),
        ((congrArg Mem.read m141).trans ((congrArg Mem.read m138).trans ((congrArg Mem.read m134).trans mem)))⟩,
      (p134.join (p138.join p141))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (slot m (node a i)) = addr (slot m a.parent) := fun eq => ok (hh.mp eq)
    obtain ⟨s143,E141⟩ : ∃ t, t = step i141 s141 := ⟨_,rfl⟩
    have p141 := atom ha h141 (op:=i141) rfl (by change 143 ≤ 185;decide) E141 rfl rfl rfl .none rfl
    have flag141 : Cc.eval .e s141.flags = false := by
      rw [F138,v134,((k134 .rdx (by decide)).trans arg1)];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T141,k141,_⟩ := jump141 ha h141.atPc h141.guard E141 false flag141
    obtain ⟨h143,m141⟩ := h141.same T141
    exact ⟨s143,⟨h143,
        ((congrArg (fun b => b.get .rsi) k141).trans ((congrArg (fun b => b.get .rsi) k138).trans ((k134 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k141).trans ((congrArg (fun b => b.get .rdx) k138).trans ((k134 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k141).trans ((congrArg (fun b => b.get .rcx) k138).trans ((k134 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k141).trans ((congrArg (fun b => b.get .r8) k138).trans ((k134 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k141).trans ((congrArg (fun b => b.get .r9) k138).trans ((k134 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k141).trans ((congrArg (fun b => b.get .r10) k138).trans ((k134 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .rbx) k141).trans ((congrArg (fun b => b.get .rbx) k138).trans ((k134 .rbx (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbp) k141).trans ((congrArg (fun b => b.get .rbp) k138).trans ((k134 .rbp (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r12) k141).trans ((congrArg (fun b => b.get .r12) k138).trans ((k134 .r12 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r13) k141).trans ((congrArg (fun b => b.get .r13) k138).trans ((k134 .r13 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r14) k141).trans ((congrArg (fun b => b.get .r14) k138).trans ((k134 .r14 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r15) k141).trans ((congrArg (fun b => b.get .r15) k138).trans ((k134 .r15 (by decide)).trans arg11))),
        ((congrArg Mem.read m141).trans ((congrArg Mem.read m138).trans ((congrArg Mem.read m134).trans mem)))⟩,
      (p134.join (p138.join p141))⟩

end Lantern.X86_64.BoostApplies

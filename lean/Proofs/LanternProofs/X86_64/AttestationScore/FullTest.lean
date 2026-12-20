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

theorem blockFullTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).fullTest i n w j s →
    ∃ t, (if invalid m a j = 1 then (backend e m a).nextV i n w t else (backend e m a).setFull i n w j t) ∧ (backend e m a).segment s t (ticksFullTest a j .x86_64) := by
  intro s167 i n w j hi hj hs
  obtain ⟨h167,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨s174,E167⟩ : ∃ t, t = step i167 s167 := ⟨_,rfl⟩
  have L167 : s167.regs.get .rax + 208 = addr (node a j+208) := by rw [arg7] <;> exact addrPlus _ 208
  have A167 : accessOf i167 s167 = [⟨false,addr (node a j+208),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i167,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L167
  have p167 := atom ha h167 (op:=i167) rfl (by change 174 ≤ 306;decide) E167 rfl rfl rfl (.read (node a j+208)) A167
  obtain ⟨T167,U167,k167⟩ := i167Write h167.atPc E167
  obtain ⟨h174,m167⟩ := h167.same T167
  have v167 : s174.regs.get .rdi = addr (invalid m a j) := by rw [U167,L167,h167.read ha he (he.nodeWord hj (by simp)) (rfl)] <;> rfl
  obtain ⟨s178,E174⟩ : ∃ t, t = step i174 s174 := ⟨_,rfl⟩
  have p174 := atom ha h174 (op:=i174) rfl (by change 178 ≤ 306;decide) E174 rfl rfl rfl .none rfl
  obtain ⟨T174,F174,k174⟩ := i174Write h174.atPc E174
  obtain ⟨h178,m174⟩ := h174.same T174
  have hx : invalid m a j < cap := SeenSize.u64At_lt ..
  have hy : 1 < cap := by decide
  have hh : addr (invalid m a j) = addr (1) ↔ invalid m a j = 1 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : invalid m a j = 1
  · simp only [ite_eq_left ok]
    have same : addr (invalid m a j) = addr (1) := hh.mpr ok
    obtain ⟨s270,E178⟩ : ∃ t, t = step i178 s178 := ⟨_,rfl⟩
    have p178 := atom ha h178 (op:=i178) rfl (by change 180 ≤ 306;decide) E178 rfl rfl rfl .none rfl
    have flag178 : Cc.eval .e s178.flags = true := by
      rw [F174,v167,show (1 : Val) = addr 1 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T178,k178,_⟩ := jump178 ha h178.atPc h178.guard E178 true flag178
    obtain ⟨h270,m178⟩ := h178.same T178
    exact ⟨s270,⟨h270,
        ((congrArg (fun b => b.get .rsi) k178).trans ((congrArg (fun b => b.get .rsi) k174).trans ((k167 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k178).trans ((congrArg (fun b => b.get .rdx) k174).trans ((k167 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k178).trans ((congrArg (fun b => b.get .rcx) k174).trans ((k167 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k178).trans ((congrArg (fun b => b.get .r8) k174).trans ((k167 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k178).trans ((congrArg (fun b => b.get .r9) k174).trans ((k167 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k178).trans ((congrArg (fun b => b.get .r10) k174).trans ((k167 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k178).trans ((congrArg (fun b => b.get .r11) k174).trans ((k167 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rbx) k178).trans ((congrArg (fun b => b.get .rbx) k174).trans ((k167 .rbx (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .rbp) k178).trans ((congrArg (fun b => b.get .rbp) k174).trans ((k167 .rbp (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r12) k178).trans ((congrArg (fun b => b.get .r12) k174).trans ((k167 .r12 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r13) k178).trans ((congrArg (fun b => b.get .r13) k174).trans ((k167 .r13 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r14) k178).trans ((congrArg (fun b => b.get .r14) k174).trans ((k167 .r14 (by decide)).trans arg12))),
        ((congrArg (fun b => b.get .r15) k178).trans ((congrArg (fun b => b.get .r15) k174).trans ((k167 .r15 (by decide)).trans arg13))),
        ((congrArg Mem.read m178).trans ((congrArg Mem.read m174).trans ((congrArg Mem.read m167).trans mem)))⟩,
      (p167.join (p174.join p178))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (invalid m a j) = addr (1) := fun eq => ok (hh.mp eq)
    obtain ⟨s180,E178⟩ : ∃ t, t = step i178 s178 := ⟨_,rfl⟩
    have p178 := atom ha h178 (op:=i178) rfl (by change 180 ≤ 306;decide) E178 rfl rfl rfl .none rfl
    have flag178 : Cc.eval .e s178.flags = false := by
      rw [F174,v167,show (1 : Val) = addr 1 from rfl];simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q,show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same]
    obtain ⟨T178,k178,_⟩ := jump178 ha h178.atPc h178.guard E178 false flag178
    obtain ⟨h180,m178⟩ := h178.same T178
    exact ⟨s180,⟨h180,
        ((congrArg (fun b => b.get .rsi) k178).trans ((congrArg (fun b => b.get .rsi) k174).trans ((k167 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k178).trans ((congrArg (fun b => b.get .rdx) k174).trans ((k167 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k178).trans ((congrArg (fun b => b.get .rcx) k174).trans ((k167 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k178).trans ((congrArg (fun b => b.get .r8) k174).trans ((k167 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k178).trans ((congrArg (fun b => b.get .r9) k174).trans ((k167 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k178).trans ((congrArg (fun b => b.get .r10) k174).trans ((k167 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k178).trans ((congrArg (fun b => b.get .r11) k174).trans ((k167 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rax) k178).trans ((congrArg (fun b => b.get .rax) k174).trans ((k167 .rax (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbx) k178).trans ((congrArg (fun b => b.get .rbx) k174).trans ((k167 .rbx (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .rbp) k178).trans ((congrArg (fun b => b.get .rbp) k174).trans ((k167 .rbp (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r12) k178).trans ((congrArg (fun b => b.get .r12) k174).trans ((k167 .r12 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r13) k178).trans ((congrArg (fun b => b.get .r13) k174).trans ((k167 .r13 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r14) k178).trans ((congrArg (fun b => b.get .r14) k174).trans ((k167 .r14 (by decide)).trans arg12))),
        ((congrArg (fun b => b.get .r15) k178).trans ((congrArg (fun b => b.get .r15) k174).trans ((k167 .r15 (by decide)).trans arg13))),
        ((congrArg Mem.read m178).trans ((congrArg Mem.read m174).trans ((congrArg Mem.read m167).trans mem)))⟩,
      (p167.join (p174.join p178))⟩

end Lantern.X86_64.AttestationScore

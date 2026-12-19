import LanternProofs.X86_64.UpgradeSize.Extra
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

theorem blockReport (ha : admitted e m a) (he : Entry m a) :
    ∀ {s pos}, pos < cap → (backend e m a).publishAt pos s →
    ∃ t, (backend e m a).done Status.OK t ∧ Output m a pos ((backend e m a).mem t) ∧ (backend e m a).segment s t (success .x86_64 a) := by
  intro s45 pos hp hs
  obtain ⟨h45,r2,r4,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s46,E45⟩ : ∃ t, t = step i45 s45 := ⟨_,rfl⟩
  have G45 := he.sizeWord
  have L45 : (s45.regs.get .rdx) = addr a.size := by rw [r2]
  have A45 : accessOf i45 s45 = [⟨true,addr a.size,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i45,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L45
  have w45 := atom ha h45 (op:=i45) rfl (by change 250 ≤ 259;decide) E45 rfl rfl rfl (.write a.size) A45
  obtain ⟨T45,k45⟩ := i45Write h45.atPc E45
  have S45 : s45.regs.get .r8 = addr pos := r4
  rw [L45,S45] at T45
  obtain ⟨h46,put45⟩ := h45.store G45 (hp) T45
  obtain ⟨s47,E46⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  have w46 := atom ha h46 (op:=i46) rfl (by change 252 ≤ 259;decide) E46 rfl rfl rfl .none rfl
  obtain ⟨T46,U46,k46⟩ := i46Write h46.atPc E46
  obtain ⟨h47,m46⟩ := h46.same T46
  have v46 : s47.regs.get .rax = addr 0 := by rw [U46] <;> rfl
  have published : HoldsU64 s47.mem.read a.size pos := by rw [m46];exact put45
  have out : Output m a pos s47.mem.read := by
    rw [Output,ite_eq_left hp]
    exact ⟨published,fun q hw => (h47.guard.outside q hw).trans (ha.2.memory q)⟩
  exact ⟨s47,⟨h47,
    v46,
    ((k46 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k45).trans r9)),
    ((k46 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k45).trans r10)),
    ((k46 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k45).trans r11)),
    ((k46 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k45).trans r12)),
    ((k46 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k45).trans r13)),
    ((k46 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k45).trans r14))⟩,
    out,w45.join w46⟩

theorem blockError (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).failed s → ∃ t, (backend e m a).done Status.INVALID_OVERFLOW t ∧ (backend e m a).mem t = m ∧ (backend e m a).segment s t (overflow .x86_64) := by
  intro s48 hs
  obtain ⟨h48,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s49,E48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
  have w48 := atom ha h48 (op:=i48) rfl (by change 258 ≤ 259;decide) E48 rfl rfl rfl .none rfl
  obtain ⟨T48,U48,k48⟩ := i48Write h48.atPc E48
  obtain ⟨h49,m48⟩ := h48.same T48
  have v48 : s49.regs.get .rax = addr 4 := by rw [U48] <;> rfl
  exact ⟨s49,⟨h49,
    v48,
    ((k48 .rbx (by decide)).trans r9),
    ((k48 .rbp (by decide)).trans r10),
    ((k48 .r12 (by decide)).trans r11),
    ((k48 .r13 (by decide)).trans r12),
    ((k48 .r14 (by decide)).trans r13),
    ((k48 .r15 (by decide)).trans r14)⟩,
    (congrArg Mem.read m48).trans mem,w48⟩

end Lantern.X86_64.UpgradeSize

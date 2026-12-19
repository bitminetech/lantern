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

theorem blockItem (ha : admitted e m a) (he : Entry m a) :
    ∀ {s p n ns left}, Walk m a p (n::ns) → left < cap → (backend e m a).probe p (n::ns).length left s →
    ∃ t, (if n ≤ left then (backend e m a).advance p ns.length left n t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (Lantern.Reference.SlotsRoom.item p .x86_64) := by
  intro s233 p n ns left w hl hs
  obtain ⟨h233,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s236,E233⟩ : ∃ t, t = step i233 s233 := ⟨_,rfl⟩
  have L233 : s233.regs.get .rsi = addr (p) := by rw [arg2]
  have A233 : accessOf i233 s233 = [⟨false,addr (p),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i233,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L233
  have p233 := atom ha h233 (op:=i233) rfl (by change 236 ≤ 265;decide) E233 rfl rfl rfl (.read (p)) A233
  obtain ⟨T233,U233,k233⟩ := i233Write h233.atPc E233
  obtain ⟨h236,m233⟩ := h233.same T233
  have v233 : s236.regs.get .rcx = addr (n) := by rw [U233,L233,h233.read ha he (w.word he) (w.read)] <;> rfl
  obtain ⟨s239,E236⟩ : ∃ t, t = step i236 s236 := ⟨_,rfl⟩
  have p236 := atom ha h236 (op:=i236) rfl (by change 239 ≤ 265;decide) E236 rfl rfl rfl .none rfl
  obtain ⟨T236,F236,k236⟩ := i236Write h236.atPc E236
  obtain ⟨h239,m236⟩ := h236.same T236
  by_cases ok : n ≤ left
  · simp only [ite_eq_left ok]
    obtain ⟨s241,E239⟩ : ∃ t, t = step i239 s239 := ⟨_,rfl⟩
    have p239 := atom ha h239 (op:=i239) rfl (by change 241 ≤ 265;decide) E239 rfl rfl rfl .none rfl
    have flag239 : Cc.eval .b s239.flags = false := by
      rw [F236,((k233 .r9 (by decide)).trans arg4),v233,below _ _ (hl) (w.read ▸ SaturatingSub.u64At_lt m _)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T239,k239,_⟩ := jump239 ha h239.atPc h239.guard E239 false flag239
    obtain ⟨h241,m239⟩ := h239.same T239
    exact ⟨s241,⟨h241,
        ((congrArg (fun b => b.get .r8) k239).trans ((congrArg (fun b => b.get .r8) k236).trans ((k233 .r8 (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .r11) k239).trans ((congrArg (fun b => b.get .r11) k236).trans ((k233 .r11 (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rsi) k239).trans ((congrArg (fun b => b.get .rsi) k236).trans ((k233 .rsi (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .rax) k239).trans ((congrArg (fun b => b.get .rax) k236).trans ((k233 .rax (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k239).trans ((congrArg (fun b => b.get .r9) k236).trans ((k233 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .rcx) k239).trans ((congrArg (fun b => b.get .rcx) k236).trans v233)),
        ((congrArg (fun b => b.get .rbx) k239).trans ((congrArg (fun b => b.get .rbx) k236).trans ((k233 .rbx (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .rbp) k239).trans ((congrArg (fun b => b.get .rbp) k236).trans ((k233 .rbp (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r12) k239).trans ((congrArg (fun b => b.get .r12) k236).trans ((k233 .r12 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r13) k239).trans ((congrArg (fun b => b.get .r13) k236).trans ((k233 .r13 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r14) k239).trans ((congrArg (fun b => b.get .r14) k236).trans ((k233 .r14 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r15) k239).trans ((congrArg (fun b => b.get .r15) k236).trans ((k233 .r15 (by decide)).trans arg10))),
        ((congrArg Mem.read m239).trans ((congrArg Mem.read m236).trans ((congrArg Mem.read m233).trans mem)))⟩,
      (p233.join (p236.join p239))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s259,E239⟩ : ∃ t, t = step i239 s239 := ⟨_,rfl⟩
    have p239 := atom ha h239 (op:=i239) rfl (by change 241 ≤ 265;decide) E239 rfl rfl rfl .none rfl
    have flag239 : Cc.eval .b s239.flags = true := by
      rw [F236,((k233 .r9 (by decide)).trans arg4),v233,below _ _ (hl) (w.read ▸ SaturatingSub.u64At_lt m _)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T239,k239,_⟩ := jump239 ha h239.atPc h239.guard E239 true flag239
    obtain ⟨h259,m239⟩ := h239.same T239
    exact ⟨s259,⟨h259,
        ((congrArg (fun b => b.get .rbx) k239).trans ((congrArg (fun b => b.get .rbx) k236).trans ((k233 .rbx (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .rbp) k239).trans ((congrArg (fun b => b.get .rbp) k236).trans ((k233 .rbp (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r12) k239).trans ((congrArg (fun b => b.get .r12) k236).trans ((k233 .r12 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r13) k239).trans ((congrArg (fun b => b.get .r13) k236).trans ((k233 .r13 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r14) k239).trans ((congrArg (fun b => b.get .r14) k236).trans ((k233 .r14 (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r15) k239).trans ((congrArg (fun b => b.get .r15) k236).trans ((k233 .r15 (by decide)).trans arg10))),
        ((congrArg Mem.read m239).trans ((congrArg Mem.read m236).trans ((congrArg Mem.read m233).trans mem)))⟩,
      (p233.join (p236.join p239))⟩

end Lantern.X86_64.SlotsRoom

import LanternProofs.BlockRoom.Backend
import LanternProofs.X86_64.BlockRoom.Frame
namespace Lantern.X86_64.BlockRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockRoom Lantern.Contract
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

theorem blockExecution (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).execution s →
    ∃ t, (if a.execution then (backend e m a).deposits t else (backend e m a).succeed t) ∧ (backend e m a).segment s t (ticksExecution a .x86_64) := by
  intro s325  hs
  obtain ⟨h325,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s329,E325⟩ : ∃ t, t = step i325 s325 := ⟨_,rfl⟩
  have L325 : s325.regs.get .r10 + 56 = addr (a.table+56) := by rw [arg2] <;> exact addrPlus _ 56
  have A325 : accessOf i325 s325 = [⟨false,addr (a.table+56),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i325,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L325
  have p325 := atom ha h325 (op:=i325) rfl (by change 329 ≤ 868;decide) E325 rfl rfl rfl (.read (a.table+56)) A325
  obtain ⟨T325,U325,k325⟩ := i325Write h325.atPc E325
  obtain ⟨h329,m325⟩ := h325.same T325
  have v325 : s329.regs.get .r8 = addr (a.field 56) := by rw [U325,L325,h325.read ha he (he.tableWord 56 (by decide) (by decide)) (he.layout 56 (by decide) (by decide))] <;> rfl
  by_cases ok : a.execution
  · simp only [ite_eq_left ok]
    obtain ⟨s332,E329⟩ : ∃ t, t = step i329 s329 := ⟨_,rfl⟩
    have p329 := atom ha h329 (op:=i329) rfl (by change 332 ≤ 868;decide) E329 rfl rfl rfl .none rfl
    obtain ⟨T329,F329,k329⟩ := i329Write h329.atPc E329
    obtain ⟨h332,m329⟩ := h329.same T329
    obtain ⟨s338,E332⟩ : ∃ t, t = step i332 s332 := ⟨_,rfl⟩
    have p332 := atom ha h332 (op:=i332) rfl (by change 338 ≤ 868;decide) E332 rfl rfl rfl .none rfl
    have flag332 : Cc.eval .e s332.flags = false := by
      rw [F329,testZero];exact decide_eq_false (by rw [v325];exact notZero (Nat.pos_of_ne_zero (fun eq => (zero56 a).mp eq ok)) (show a.field 56 < cap by rw [← he.layout 56 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _))
    obtain ⟨T332,k332,_⟩ := jump332 ha h332.atPc h332.guard E332 false flag332
    obtain ⟨h338,m332⟩ := h332.same T332
    exact ⟨s338,⟨h338,
        ((congrArg (fun b => b.get .rdi) k332).trans ((congrArg (fun b => b.get .rdi) k329).trans ((k325 .rdi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rsi) k332).trans ((congrArg (fun b => b.get .rsi) k329).trans ((k325 .rsi (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .r10) k332).trans ((congrArg (fun b => b.get .r10) k329).trans ((k325 .r10 (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r11) k332).trans ((congrArg (fun b => b.get .r11) k329).trans ((k325 .r11 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r8) k332).trans ((congrArg (fun b => b.get .r8) k329).trans v325)),
        ((congrArg (fun b => b.get .rbx) k332).trans ((congrArg (fun b => b.get .rbx) k329).trans ((k325 .rbx (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .rbp) k332).trans ((congrArg (fun b => b.get .rbp) k329).trans ((k325 .rbp (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r12) k332).trans ((congrArg (fun b => b.get .r12) k329).trans ((k325 .r12 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r13) k332).trans ((congrArg (fun b => b.get .r13) k329).trans ((k325 .r13 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r14) k332).trans ((congrArg (fun b => b.get .r14) k329).trans ((k325 .r14 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r15) k332).trans ((congrArg (fun b => b.get .r15) k329).trans ((k325 .r15 (by decide)).trans arg9))),
        ((congrArg Mem.read m332).trans ((congrArg Mem.read m329).trans ((congrArg Mem.read m325).trans mem)))⟩,
      (p325.join (p329.join p332))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s332,E329⟩ : ∃ t, t = step i329 s329 := ⟨_,rfl⟩
    have p329 := atom ha h329 (op:=i329) rfl (by change 332 ≤ 868;decide) E329 rfl rfl rfl .none rfl
    obtain ⟨T329,F329,k329⟩ := i329Write h329.atPc E329
    obtain ⟨h332,m329⟩ := h329.same T329
    obtain ⟨s856,E332⟩ : ∃ t, t = step i332 s332 := ⟨_,rfl⟩
    have p332 := atom ha h332 (op:=i332) rfl (by change 338 ≤ 868;decide) E332 rfl rfl rfl .none rfl
    have flag332 : Cc.eval .e s332.flags = true := by
      rw [F329,testZero];exact decide_eq_true (by rw [v325,(zero56 a).mpr ok];rfl)
    obtain ⟨T332,k332,_⟩ := jump332 ha h332.atPc h332.guard E332 true flag332
    obtain ⟨h856,m332⟩ := h332.same T332
    exact ⟨s856,⟨h856,
        ((congrArg (fun b => b.get .rbx) k332).trans ((congrArg (fun b => b.get .rbx) k329).trans ((k325 .rbx (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .rbp) k332).trans ((congrArg (fun b => b.get .rbp) k329).trans ((k325 .rbp (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r12) k332).trans ((congrArg (fun b => b.get .r12) k329).trans ((k325 .r12 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r13) k332).trans ((congrArg (fun b => b.get .r13) k329).trans ((k325 .r13 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r14) k332).trans ((congrArg (fun b => b.get .r14) k329).trans ((k325 .r14 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r15) k332).trans ((congrArg (fun b => b.get .r15) k329).trans ((k325 .r15 (by decide)).trans arg9))),
        ((congrArg Mem.read m332).trans ((congrArg Mem.read m329).trans ((congrArg Mem.read m325).trans mem)))⟩,
      (p325.join (p329.join p332))⟩

end Lantern.X86_64.BlockRoom

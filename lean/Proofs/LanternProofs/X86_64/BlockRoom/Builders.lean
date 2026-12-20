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

theorem blockBuilders (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).builders s →
    ∃ t, (if a.fork = .gloas then (backend e m a).builderRows t else (backend e m a).succeed t) ∧ (backend e m a).segment s t (ticksBuilders a .x86_64) := by
  intro s525  hs
  obtain ⟨h525,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s529,E525⟩ : ∃ t, t = step i525 s525 := ⟨_,rfl⟩
  have L525 : s525.regs.get .r10 + 88 = addr (a.table+88) := by rw [arg2] <;> exact addrPlus _ 88
  have A525 : accessOf i525 s525 = [⟨false,addr (a.table+88),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i525,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L525
  have p525 := atom ha h525 (op:=i525) rfl (by change 529 ≤ 868;decide) E525 rfl rfl rfl (.read (a.table+88)) A525
  obtain ⟨T525,U525,k525⟩ := i525Write h525.atPc E525
  obtain ⟨h529,m525⟩ := h525.same T525
  have v525 : s529.regs.get .rcx = addr (a.field 88) := by rw [U525,L525,h525.read ha he (he.tableWord 88 (by decide) (by decide)) (he.layout 88 (by decide) (by decide))] <;> rfl
  by_cases ok : a.fork = .gloas
  · simp only [ite_eq_left ok]
    obtain ⟨s532,E529⟩ : ∃ t, t = step i529 s529 := ⟨_,rfl⟩
    have p529 := atom ha h529 (op:=i529) rfl (by change 532 ≤ 868;decide) E529 rfl rfl rfl .none rfl
    obtain ⟨T529,F529,k529⟩ := i529Write h529.atPc E529
    obtain ⟨h532,m529⟩ := h529.same T529
    obtain ⟨s538,E532⟩ : ∃ t, t = step i532 s532 := ⟨_,rfl⟩
    have p532 := atom ha h532 (op:=i532) rfl (by change 538 ≤ 868;decide) E532 rfl rfl rfl .none rfl
    have flag532 : Cc.eval .e s532.flags = false := by
      rw [F529,testZero];exact decide_eq_false (by rw [v525];exact notZero (Nat.pos_of_ne_zero (fun eq => (zero88 a).mp eq ok)) (show a.field 88 < cap by rw [← he.layout 88 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _))
    obtain ⟨T532,k532,_⟩ := jump532 ha h532.atPc h532.guard E532 false flag532
    obtain ⟨h538,m532⟩ := h532.same T532
    exact ⟨s538,⟨h538,
        ((congrArg (fun b => b.get .rdi) k532).trans ((congrArg (fun b => b.get .rdi) k529).trans ((k525 .rdi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rsi) k532).trans ((congrArg (fun b => b.get .rsi) k529).trans ((k525 .rsi (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .r10) k532).trans ((congrArg (fun b => b.get .r10) k529).trans ((k525 .r10 (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k532).trans ((congrArg (fun b => b.get .r8) k529).trans ((k525 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .rbx) k532).trans ((congrArg (fun b => b.get .rbx) k529).trans ((k525 .rbx (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .rbp) k532).trans ((congrArg (fun b => b.get .rbp) k529).trans ((k525 .rbp (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r12) k532).trans ((congrArg (fun b => b.get .r12) k529).trans ((k525 .r12 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r13) k532).trans ((congrArg (fun b => b.get .r13) k529).trans ((k525 .r13 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r14) k532).trans ((congrArg (fun b => b.get .r14) k529).trans ((k525 .r14 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r15) k532).trans ((congrArg (fun b => b.get .r15) k529).trans ((k525 .r15 (by decide)).trans arg9))),
        ((congrArg Mem.read m532).trans ((congrArg Mem.read m529).trans ((congrArg Mem.read m525).trans mem)))⟩,
      (p525.join (p529.join p532))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s532,E529⟩ : ∃ t, t = step i529 s529 := ⟨_,rfl⟩
    have p529 := atom ha h529 (op:=i529) rfl (by change 532 ≤ 868;decide) E529 rfl rfl rfl .none rfl
    obtain ⟨T529,F529,k529⟩ := i529Write h529.atPc E529
    obtain ⟨h532,m529⟩ := h529.same T529
    obtain ⟨s856,E532⟩ : ∃ t, t = step i532 s532 := ⟨_,rfl⟩
    have p532 := atom ha h532 (op:=i532) rfl (by change 538 ≤ 868;decide) E532 rfl rfl rfl .none rfl
    have flag532 : Cc.eval .e s532.flags = true := by
      rw [F529,testZero];exact decide_eq_true (by rw [v525,(zero88 a).mpr ok];rfl)
    obtain ⟨T532,k532,_⟩ := jump532 ha h532.atPc h532.guard E532 true flag532
    obtain ⟨h856,m532⟩ := h532.same T532
    exact ⟨s856,⟨h856,
        ((congrArg (fun b => b.get .rbx) k532).trans ((congrArg (fun b => b.get .rbx) k529).trans ((k525 .rbx (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .rbp) k532).trans ((congrArg (fun b => b.get .rbp) k529).trans ((k525 .rbp (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r12) k532).trans ((congrArg (fun b => b.get .r12) k529).trans ((k525 .r12 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r13) k532).trans ((congrArg (fun b => b.get .r13) k529).trans ((k525 .r13 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r14) k532).trans ((congrArg (fun b => b.get .r14) k529).trans ((k525 .r14 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r15) k532).trans ((congrArg (fun b => b.get .r15) k529).trans ((k525 .r15 (by decide)).trans arg9))),
        ((congrArg Mem.read m532).trans ((congrArg Mem.read m529).trans ((congrArg Mem.read m525).trans mem)))⟩,
      (p525.join (p529.join p532))⟩

end Lantern.X86_64.BlockRoom

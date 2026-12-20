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

theorem blockPhase (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → (backend e m a).phase s →
    ∃ t, (if a.fork = .phase0 then (backend e m a).attStart t else (backend e m a).previousFlags t) ∧ (backend e m a).segment s t (ticksPhase a .x86_64) := by
  intro s186 hl hs
  obtain ⟨h186,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s190,E186⟩ : ∃ t, t = step i186 s186 := ⟨_,rfl⟩
  have L186 : s186.regs.get .r10 + 40 = addr (a.table+40) := by rw [arg2] <;> exact addrPlus _ 40
  have A186 : accessOf i186 s186 = [⟨false,addr (a.table+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i186,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L186
  have p186 := atom ha h186 (op:=i186) rfl (by change 190 ≤ 868;decide) E186 rfl rfl rfl (.read (a.table+40)) A186
  obtain ⟨T186,U186,k186⟩ := i186Write h186.atPc E186
  obtain ⟨h190,m186⟩ := h186.same T186
  have v186 : s190.regs.get .rcx = addr (a.field 40) := by rw [U186,L186,h186.read ha he (he.tableWord 40 (by decide) (by decide)) (he.layout 40 (by decide) (by decide))] <;> rfl
  by_cases ok : a.fork = .phase0
  · simp only [ite_eq_left ok]
    obtain ⟨s193,E190⟩ : ∃ t, t = step i190 s190 := ⟨_,rfl⟩
    have p190 := atom ha h190 (op:=i190) rfl (by change 193 ≤ 868;decide) E190 rfl rfl rfl .none rfl
    obtain ⟨T190,F190,k190⟩ := i190Write h190.atPc E190
    obtain ⟨h193,m190⟩ := h190.same T190
    obtain ⟨s737,E193⟩ : ∃ t, t = step i193 s193 := ⟨_,rfl⟩
    have p193 := atom ha h193 (op:=i193) rfl (by change 199 ≤ 868;decide) E193 rfl rfl rfl .none rfl
    have flag193 : Cc.eval .e s193.flags = true := by
      rw [F190,testZero];exact decide_eq_true (by rw [v186,(zero40 a hl).mpr ok];rfl)
    obtain ⟨T193,k193,_⟩ := jump193 ha h193.atPc h193.guard E193 true flag193
    obtain ⟨h737,m193⟩ := h193.same T193
    exact ⟨s737,⟨h737,
        ((congrArg (fun b => b.get .rdi) k193).trans ((congrArg (fun b => b.get .rdi) k190).trans ((k186 .rdi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rsi) k193).trans ((congrArg (fun b => b.get .rsi) k190).trans ((k186 .rsi (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .r10) k193).trans ((congrArg (fun b => b.get .r10) k190).trans ((k186 .r10 (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .rbx) k193).trans ((congrArg (fun b => b.get .rbx) k190).trans ((k186 .rbx (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .rbp) k193).trans ((congrArg (fun b => b.get .rbp) k190).trans ((k186 .rbp (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r12) k193).trans ((congrArg (fun b => b.get .r12) k190).trans ((k186 .r12 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r13) k193).trans ((congrArg (fun b => b.get .r13) k190).trans ((k186 .r13 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r14) k193).trans ((congrArg (fun b => b.get .r14) k190).trans ((k186 .r14 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r15) k193).trans ((congrArg (fun b => b.get .r15) k190).trans ((k186 .r15 (by decide)).trans arg9))),
        ((congrArg Mem.read m193).trans ((congrArg Mem.read m190).trans ((congrArg Mem.read m186).trans mem)))⟩,
      (p186.join (p190.join p193))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s193,E190⟩ : ∃ t, t = step i190 s190 := ⟨_,rfl⟩
    have p190 := atom ha h190 (op:=i190) rfl (by change 193 ≤ 868;decide) E190 rfl rfl rfl .none rfl
    obtain ⟨T190,F190,k190⟩ := i190Write h190.atPc E190
    obtain ⟨h193,m190⟩ := h190.same T190
    obtain ⟨s199,E193⟩ : ∃ t, t = step i193 s193 := ⟨_,rfl⟩
    have p193 := atom ha h193 (op:=i193) rfl (by change 199 ≤ 868;decide) E193 rfl rfl rfl .none rfl
    have flag193 : Cc.eval .e s193.flags = false := by
      rw [F190,testZero];exact decide_eq_false (by rw [v186];exact notZero (Nat.pos_of_ne_zero (fun eq => ok ((zero40 a hl).mp eq))) (show a.field 40 < cap by rw [← he.layout 40 (by decide) (by decide)];exact SaturatingSub.u64At_lt _ _))
    obtain ⟨T193,k193,_⟩ := jump193 ha h193.atPc h193.guard E193 false flag193
    obtain ⟨h199,m193⟩ := h193.same T193
    exact ⟨s199,⟨h199,
        ((congrArg (fun b => b.get .rdi) k193).trans ((congrArg (fun b => b.get .rdi) k190).trans ((k186 .rdi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rsi) k193).trans ((congrArg (fun b => b.get .rsi) k190).trans ((k186 .rsi (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .r10) k193).trans ((congrArg (fun b => b.get .r10) k190).trans ((k186 .r10 (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r11) k193).trans ((congrArg (fun b => b.get .r11) k190).trans ((k186 .r11 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .rbx) k193).trans ((congrArg (fun b => b.get .rbx) k190).trans ((k186 .rbx (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .rbp) k193).trans ((congrArg (fun b => b.get .rbp) k190).trans ((k186 .rbp (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r12) k193).trans ((congrArg (fun b => b.get .r12) k190).trans ((k186 .r12 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .r13) k193).trans ((congrArg (fun b => b.get .r13) k190).trans ((k186 .r13 (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .r14) k193).trans ((congrArg (fun b => b.get .r14) k190).trans ((k186 .r14 (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .r15) k193).trans ((congrArg (fun b => b.get .r15) k190).trans ((k186 .r15 (by decide)).trans arg9))),
        ((congrArg Mem.read m193).trans ((congrArg Mem.read m190).trans ((congrArg Mem.read m186).trans mem)))⟩,
      (p186.join (p190.join p193))⟩

end Lantern.X86_64.BlockRoom

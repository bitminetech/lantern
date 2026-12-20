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

theorem blockSlotTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).slotTest i n w j s →
    ∃ t, (if messageSlot m a i ≤ height m a j then (backend e m a).setPending i n w j t else (backend e m a).bitTest i n w j t) ∧ (backend e m a).segment s t (ticksSlotTest a i j .x86_64) := by
  intro s144 i n w j hi hj hs
  obtain ⟨h144,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨s148,E144⟩ : ∃ t, t = step i144 s144 := ⟨_,rfl⟩
  have L144 : s144.regs.get .rax + 64 = addr (node a j+64) := by rw [arg7] <;> exact addrPlus _ 64
  have A144 : accessOf i144 s144 = [⟨false,addr (node a j+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i144,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L144
  have p144 := atom ha h144 (op:=i144) rfl (by change 148 ≤ 306;decide) E144 rfl rfl rfl (.read (node a j+64)) A144
  obtain ⟨T144,U144,k144⟩ := i144Write h144.atPc E144
  obtain ⟨h148,m144⟩ := h144.same T144
  have v144 : s148.regs.get .rdi = addr (height m a j) := by rw [U144,L144,h144.read ha he (he.nodeWord hj (by simp)) (rfl)] <;> rfl
  obtain ⟨s151,E148⟩ : ∃ t, t = step i148 s148 := ⟨_,rfl⟩
  have L148 : s148.regs.get .rcx = addr (member a i+0) := by rw [((k144 .rcx (by decide)).trans arg2)] <;> rfl
  have A148 : accessOf i148 s148 = [⟨false,addr (member a i+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i148,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L148
  have p148 := atom ha h148 (op:=i148) rfl (by change 151 ≤ 306;decide) E148 rfl rfl rfl (.read (member a i+0)) A148
  obtain ⟨T148,F148,k148⟩ := i148Write h148.atPc E148
  obtain ⟨h151,m148⟩ := h148.same T148
  have hx : height m a j < cap := SeenSize.u64At_lt ..
  have hy : messageSlot m a i < cap := SeenSize.u64At_lt ..
  by_cases ok : messageSlot m a i ≤ height m a j
  · simp only [ite_eq_left ok]
    obtain ⟨s194,E151⟩ : ∃ t, t = step i151 s151 := ⟨_,rfl⟩
    have p151 := atom ha h151 (op:=i151) rfl (by change 153 ≤ 306;decide) E151 rfl rfl rfl .none rfl
    have flag151 : Cc.eval .ae s151.flags = true := by
      rw [F148,v144,L148,h148.read ha he (he.memberWord (k:=0) (by omega) (by simp)) (rfl)];change (!Cc.eval .b (Flags.sub .q (addr (height m a j)) (addr (messageSlot m a i)) _)) = _; rw [below _ _ hx hy];simp;omega
    obtain ⟨T151,k151,_⟩ := jump151 ha h151.atPc h151.guard E151 true flag151
    obtain ⟨h194,m151⟩ := h151.same T151
    exact ⟨s194,⟨h194,
        ((congrArg (fun b => b.get .rsi) k151).trans ((congrArg (fun b => b.get .rsi) k148).trans ((k144 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k151).trans ((congrArg (fun b => b.get .rdx) k148).trans ((k144 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k151).trans ((congrArg (fun b => b.get .rcx) k148).trans ((k144 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k151).trans ((congrArg (fun b => b.get .r8) k148).trans ((k144 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k151).trans ((congrArg (fun b => b.get .r9) k148).trans ((k144 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k151).trans ((congrArg (fun b => b.get .r10) k148).trans ((k144 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k151).trans ((congrArg (fun b => b.get .r11) k148).trans ((k144 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rax) k151).trans ((congrArg (fun b => b.get .rax) k148).trans ((k144 .rax (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbx) k151).trans ((congrArg (fun b => b.get .rbx) k148).trans ((k144 .rbx (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .rbp) k151).trans ((congrArg (fun b => b.get .rbp) k148).trans ((k144 .rbp (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r12) k151).trans ((congrArg (fun b => b.get .r12) k148).trans ((k144 .r12 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r13) k151).trans ((congrArg (fun b => b.get .r13) k148).trans ((k144 .r13 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r14) k151).trans ((congrArg (fun b => b.get .r14) k148).trans ((k144 .r14 (by decide)).trans arg12))),
        ((congrArg (fun b => b.get .r15) k151).trans ((congrArg (fun b => b.get .r15) k148).trans ((k144 .r15 (by decide)).trans arg13))),
        ((congrArg Mem.read m151).trans ((congrArg Mem.read m148).trans ((congrArg Mem.read m144).trans mem)))⟩,
      (p144.join (p148.join p151))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s153,E151⟩ : ∃ t, t = step i151 s151 := ⟨_,rfl⟩
    have p151 := atom ha h151 (op:=i151) rfl (by change 153 ≤ 306;decide) E151 rfl rfl rfl .none rfl
    have flag151 : Cc.eval .ae s151.flags = false := by
      rw [F148,v144,L148,h148.read ha he (he.memberWord (k:=0) (by omega) (by simp)) (rfl)];change (!Cc.eval .b (Flags.sub .q (addr (height m a j)) (addr (messageSlot m a i)) _)) = _; rw [below _ _ hx hy];simp;omega
    obtain ⟨T151,k151,_⟩ := jump151 ha h151.atPc h151.guard E151 false flag151
    obtain ⟨h153,m151⟩ := h151.same T151
    exact ⟨s153,⟨h153,
        ((congrArg (fun b => b.get .rsi) k151).trans ((congrArg (fun b => b.get .rsi) k148).trans ((k144 .rsi (by decide)).trans arg0))),
        ((congrArg (fun b => b.get .rdx) k151).trans ((congrArg (fun b => b.get .rdx) k148).trans ((k144 .rdx (by decide)).trans arg1))),
        ((congrArg (fun b => b.get .rcx) k151).trans ((congrArg (fun b => b.get .rcx) k148).trans ((k144 .rcx (by decide)).trans arg2))),
        ((congrArg (fun b => b.get .r8) k151).trans ((congrArg (fun b => b.get .r8) k148).trans ((k144 .r8 (by decide)).trans arg3))),
        ((congrArg (fun b => b.get .r9) k151).trans ((congrArg (fun b => b.get .r9) k148).trans ((k144 .r9 (by decide)).trans arg4))),
        ((congrArg (fun b => b.get .r10) k151).trans ((congrArg (fun b => b.get .r10) k148).trans ((k144 .r10 (by decide)).trans arg5))),
        ((congrArg (fun b => b.get .r11) k151).trans ((congrArg (fun b => b.get .r11) k148).trans ((k144 .r11 (by decide)).trans arg6))),
        ((congrArg (fun b => b.get .rax) k151).trans ((congrArg (fun b => b.get .rax) k148).trans ((k144 .rax (by decide)).trans arg7))),
        ((congrArg (fun b => b.get .rbx) k151).trans ((congrArg (fun b => b.get .rbx) k148).trans ((k144 .rbx (by decide)).trans arg8))),
        ((congrArg (fun b => b.get .rbp) k151).trans ((congrArg (fun b => b.get .rbp) k148).trans ((k144 .rbp (by decide)).trans arg9))),
        ((congrArg (fun b => b.get .r12) k151).trans ((congrArg (fun b => b.get .r12) k148).trans ((k144 .r12 (by decide)).trans arg10))),
        ((congrArg (fun b => b.get .r13) k151).trans ((congrArg (fun b => b.get .r13) k148).trans ((k144 .r13 (by decide)).trans arg11))),
        ((congrArg (fun b => b.get .r14) k151).trans ((congrArg (fun b => b.get .r14) k148).trans ((k144 .r14 (by decide)).trans arg12))),
        ((congrArg (fun b => b.get .r15) k151).trans ((congrArg (fun b => b.get .r15) k148).trans ((k144 .r15 (by decide)).trans arg13))),
        ((congrArg Mem.read m151).trans ((congrArg Mem.read m148).trans ((congrArg Mem.read m144).trans mem)))⟩,
      (p144.join (p148.join p151))⟩

end Lantern.X86_64.AttestationScore

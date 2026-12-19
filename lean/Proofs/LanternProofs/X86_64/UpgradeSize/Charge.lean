import LanternProofs.X86_64.UpgradeSize.Inspect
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

theorem addQueued (ha : admitted e m a) {s i n pos} (hp : pos < cap) (hs : charge e m a pos i n s) :
    ∃ t, (if pos+a.width < cap then (backend e m a).advanceAt (pos+a.width) i n t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (if a.other = 0 then addB .x86_64 else addD .x86_64) := by
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  by_cases hz : a.other = 0
  · simp only [Args.width,ite_eq_left hz]
    rw [ite_eq_left hz] at cur
    let s228 := s
    have h228 := cur
    obtain ⟨s232,E228⟩ : ∃ t, t = step i164 s228 := ⟨_,rfl⟩
    have p228 := atom ha h228 (op:=i164) rfl (by change 232 ≤ 259;decide) E228 rfl rfl rfl .none rfl
    obtain ⟨T228,U228,F228,k228⟩ := i164Write h228.atPc E228
    obtain ⟨h232,m228⟩ := h228.same T228
    have v228 : s232.regs.get .r8 = addr (pos+96) := by rw [U228,arg1,show (96 : Val) = addr 96 from rfl,addrPlus] <;> rfl
    by_cases ok : pos+96 < cap
    · simp only [ite_eq_left ok]
      obtain ⟨s234,E232⟩ : ∃ t, t = step i165 s232 := ⟨_,rfl⟩
      have p232 := atom ha h232 (op:=i165) rfl (by change 234 ≤ 259;decide) E232 rfl rfl rfl .none rfl
      have flag232 : Cc.eval .b s232.flags = false := by
        rw [F228,carry,arg1,show (96 : Val) = addr 96 from rfl,addrNat hp,addrNat (show 96 < cap by decide)];exact decide_eq_false (Nat.not_le.mpr ok)
      obtain ⟨T232,k232,_⟩ := jump165 ha h232.atPc h232.guard E232 false flag232
      obtain ⟨h234,m232⟩ := h232.same T232
      exact ⟨s234,⟨by rw [ite_eq_left hz];exact h234,
          ((congrArg (fun b => b.get .rdx) k232).trans ((k228 .rdx (by decide)).trans arg0)),
          ((congrArg (fun b => b.get .r8) k232).trans v228),
          ((congrArg (fun b => b.get .rsi) k232).trans ((k228 .rsi (by decide)).trans arg2)),
          ((congrArg (fun b => b.get .r10) k232).trans ((k228 .r10 (by decide)).trans arg3)),
          (fun ne => False.elim (ne hz)),
          (fun ne => False.elim (ne hz)),
          ((congrArg (fun b => b.get .rbx) k232).trans ((k228 .rbx (by decide)).trans arg6)),
          ((congrArg (fun b => b.get .rbp) k232).trans ((k228 .rbp (by decide)).trans arg7)),
          ((congrArg (fun b => b.get .r12) k232).trans ((k228 .r12 (by decide)).trans arg8)),
          ((congrArg (fun b => b.get .r13) k232).trans ((k228 .r13 (by decide)).trans arg9)),
          ((congrArg (fun b => b.get .r14) k232).trans ((k228 .r14 (by decide)).trans arg10)),
          ((congrArg (fun b => b.get .r15) k232).trans ((k228 .r15 (by decide)).trans arg11)),
          ((congrArg Mem.read m232).trans ((congrArg Mem.read m228).trans mem))⟩,
        (p228.join p232)⟩
    · simp only [ite_eq_right ok]
      obtain ⟨s253,E232⟩ : ∃ t, t = step i165 s232 := ⟨_,rfl⟩
      have p232 := atom ha h232 (op:=i165) rfl (by change 234 ≤ 259;decide) E232 rfl rfl rfl .none rfl
      have flag232 : Cc.eval .b s232.flags = true := by
        rw [F228,carry,arg1,show (96 : Val) = addr 96 from rfl,addrNat hp,addrNat (show 96 < cap by decide)];exact decide_eq_true (Nat.le_of_not_gt ok)
      obtain ⟨T232,k232,_⟩ := jump165 ha h232.atPc h232.guard E232 true flag232
      obtain ⟨h253,m232⟩ := h232.same T232
      exact ⟨s253,⟨h253,
          ((congrArg (fun b => b.get .rbx) k232).trans ((k228 .rbx (by decide)).trans arg6)),
          ((congrArg (fun b => b.get .rbp) k232).trans ((k228 .rbp (by decide)).trans arg7)),
          ((congrArg (fun b => b.get .r12) k232).trans ((k228 .r12 (by decide)).trans arg8)),
          ((congrArg (fun b => b.get .r13) k232).trans ((k228 .r13 (by decide)).trans arg9)),
          ((congrArg (fun b => b.get .r14) k232).trans ((k228 .r14 (by decide)).trans arg10)),
          ((congrArg (fun b => b.get .r15) k232).trans ((k228 .r15 (by decide)).trans arg11)),
          ((congrArg Mem.read m232).trans ((congrArg Mem.read m228).trans mem))⟩,
        (p228.join p232)⟩
  · simp only [Args.width,ite_eq_right hz]
    rw [ite_eq_right hz] at cur
    let s191 := s
    have h191 := cur
    obtain ⟨s198,E191⟩ : ∃ t, t = step i154 s191 := ⟨_,rfl⟩
    have p191 := atom ha h191 (op:=i154) rfl (by change 198 ≤ 259;decide) E191 rfl rfl rfl .none rfl
    obtain ⟨T191,U191,F191,k191⟩ := i154Write h191.atPc E191
    obtain ⟨h198,m191⟩ := h191.same T191
    have v191 : s198.regs.get .r8 = addr (pos+192) := by rw [U191,arg1,show (192 : Val) = addr 192 from rfl,addrPlus] <;> rfl
    by_cases ok : pos+192 < cap
    · simp only [ite_eq_left ok]
      obtain ⟨s200,E198⟩ : ∃ t, t = step i155 s198 := ⟨_,rfl⟩
      have p198 := atom ha h198 (op:=i155) rfl (by change 200 ≤ 259;decide) E198 rfl rfl rfl .none rfl
      have flag198 : Cc.eval .b s198.flags = false := by
        rw [F191,carry,arg1,show (192 : Val) = addr 192 from rfl,addrNat hp,addrNat (show 192 < cap by decide)];exact decide_eq_false (Nat.not_le.mpr ok)
      obtain ⟨T198,k198,_⟩ := jump155 ha h198.atPc h198.guard E198 false flag198
      obtain ⟨h200,m198⟩ := h198.same T198
      exact ⟨s200,⟨by rw [ite_eq_right hz];exact h200,
          ((congrArg (fun b => b.get .rdx) k198).trans ((k191 .rdx (by decide)).trans arg0)),
          ((congrArg (fun b => b.get .r8) k198).trans v191),
          ((congrArg (fun b => b.get .rsi) k198).trans ((k191 .rsi (by decide)).trans arg2)),
          ((congrArg (fun b => b.get .r10) k198).trans ((k191 .r10 (by decide)).trans arg3)),
          (fun _ => ((congrArg (fun b => b.get .rdi) k198).trans ((k191 .rdi (by decide)).trans (arg4 hz)))),
          (fun _ => ((congrArg (fun b => b.get .r11) k198).trans ((k191 .r11 (by decide)).trans (arg5 hz)))),
          ((congrArg (fun b => b.get .rbx) k198).trans ((k191 .rbx (by decide)).trans arg6)),
          ((congrArg (fun b => b.get .rbp) k198).trans ((k191 .rbp (by decide)).trans arg7)),
          ((congrArg (fun b => b.get .r12) k198).trans ((k191 .r12 (by decide)).trans arg8)),
          ((congrArg (fun b => b.get .r13) k198).trans ((k191 .r13 (by decide)).trans arg9)),
          ((congrArg (fun b => b.get .r14) k198).trans ((k191 .r14 (by decide)).trans arg10)),
          ((congrArg (fun b => b.get .r15) k198).trans ((k191 .r15 (by decide)).trans arg11)),
          ((congrArg Mem.read m198).trans ((congrArg Mem.read m191).trans mem))⟩,
        (p191.join p198)⟩
    · simp only [ite_eq_right ok]
      obtain ⟨s253,E198⟩ : ∃ t, t = step i155 s198 := ⟨_,rfl⟩
      have p198 := atom ha h198 (op:=i155) rfl (by change 200 ≤ 259;decide) E198 rfl rfl rfl .none rfl
      have flag198 : Cc.eval .b s198.flags = true := by
        rw [F191,carry,arg1,show (192 : Val) = addr 192 from rfl,addrNat hp,addrNat (show 192 < cap by decide)];exact decide_eq_true (Nat.le_of_not_gt ok)
      obtain ⟨T198,k198,_⟩ := jump155 ha h198.atPc h198.guard E198 true flag198
      obtain ⟨h253,m198⟩ := h198.same T198
      exact ⟨s253,⟨h253,
          ((congrArg (fun b => b.get .rbx) k198).trans ((k191 .rbx (by decide)).trans arg6)),
          ((congrArg (fun b => b.get .rbp) k198).trans ((k191 .rbp (by decide)).trans arg7)),
          ((congrArg (fun b => b.get .r12) k198).trans ((k191 .r12 (by decide)).trans arg8)),
          ((congrArg (fun b => b.get .r13) k198).trans ((k191 .r13 (by decide)).trans arg9)),
          ((congrArg (fun b => b.get .r14) k198).trans ((k191 .r14 (by decide)).trans arg10)),
          ((congrArg (fun b => b.get .r15) k198).trans ((k191 .r15 (by decide)).trans arg11)),
          ((congrArg Mem.read m198).trans ((congrArg Mem.read m191).trans mem))⟩,
        (p191.join p198)⟩

end Lantern.X86_64.UpgradeSize

import LanternProofs.ARM64.ProposerReward.Save

namespace Lantern.Proofs.ARM64.ProposerReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetProposerReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

def savedArgs (e : Env) (a : Args) := [row e a 8 [⟨true,addr (frameBase e a+16),8⟩]]

def value (e : Env) (a : Args) (k : Nat) : BitVec 64 :=
  match k with
  | 0 => e.state.readReg64 (.gpr 29#5)
  | 1 => e.state.readReg64 (.gpr 30#5)
  | _ => addr a.out

def saved (e : Env) (a : Args) (m : Arm64.Memory) (n : Nat := 3) :=
  ∀ k, k < n → m.read64 (addr (frameBase e a + 8*k)) = value e a k

theorem saved.add {e m a mem n} (ha : Admit e m a) (old : saved e a mem n) (lt : n < 3) :
    saved e a (mem.write64 (addr (frameBase e a+8*n)) (value e a n)) (n+1) := by
  intro k hk
  have fits := slotFits ha (k:=8*n) (by omega)
  by_cases eq : k = n
  · subst k;exact readStored _ _ _ fits
  rw [readBeforeWrite _ _ fits (slotFits ha (k:=8*k) (by omega)) (.inl (by omega))]
  exact old k (by omega)

theorem save {e m a} (ha : Admit e m a) :
    ∃ f, Prefix e e.state f (saveTrace e a ++ savedArgs e a) ∧ f.pc = wrapperPC e 12 ∧
      f.sp = addr (frameBase e a) ∧ f.status = .Running ∧ FrameMemory e m f.mem ∧
      saved e a f.mem ∧
      (∀ j : BitVec 5, j ≠ 29#5 → f.readReg64 (.gpr j) = e.state.readReg64 (.gpr j)) ∧
      floatingState f = floatingState e.state := by
  obtain ⟨s,_,pref,_,pc,sp,run,hm,fp,regs,fl,rfl⟩ := setFrameReg ha
  have initial : saved e a s.mem 2 := by
    intro k hk
    have x := fp k hk
    match k with
    | 0 | 1 => exact x
    | _+2 => omega
  let b := frameBase e a

  let f := (s.setMem (s.mem.write64 (addr (b+16)) (addr a.out))).advancePC
  have ha3 : s.sp + 16#64 = addr (b+16) := by rw [sp];exact frameAddress _ _ _
  have x3 : s.readReg64 (.gpr 3#5) = addr a.out := (regs 3#5 (by decide)).trans (ha.entry.argRegs 3 (by simp [argsList,GetBaseReward.argsList]))
  have eq' : e.prog.evalInst i2 s = f := by
    unfold i2
    rw [ValidatorReward.evalStoreSp _ _ _ _ (frameSpAligned ha sp) (ha3 ▸ slotCanWrite ha hm (k:=16) (by decide)),ha3,x3]
    rfl
  have second := flatOne ha.matching hm.loaded run pc (by decide) (by decide) (dec2) rfl rfl eq'

  have log : [e.mkEvent i2 s] = savedArgs e a := by
    rw [ha.matching.mkEvent]
    change ([⟨s.pc,s.sp,[⟨true,s.sp+16#64,8⟩],none⟩] : List Event) = _
    rw [ha3,pc,sp]
    rfl
  refine ⟨f,?_,?_,sp,run,hm.store ha (k:=16) (by decide) _,?_,regs,fl⟩
  · rw [←log];exact pref.append second
  · change s.pc + 4#64 = _;rw [pc,advancePc]
  · exact initial.add ha (by decide)

end Lantern.Proofs.ARM64.ProposerReward

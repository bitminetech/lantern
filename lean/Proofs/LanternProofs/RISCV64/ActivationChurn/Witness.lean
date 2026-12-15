import LanternProofs.RISCV64.ActivationChurn.Memory

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.ActivationChurn

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


private theorem innerPerm (k : Kind) (p : Addr) (lo : 0x80000000 ≤ p.toNat)
    (hi : p.toNat < 0x800bfa00) : (child k (env k) (site k) (sail k) (cpu k)).canRead p 1 = true ∧ ¬stack (child k (env k) (site k) (sail k) (cpu k)) p ∧
      ¬image (child k (env k) (site k) (sail k) (cpu k)) p ∧ ¬(child k (env k) (site k) (sail k) (cpu k)).canWrite p 1 = true := by
  change cr p 1 = true ∧ ¬(0x90000000 - 176 ≤ p.toNat ∧ p.toNat < 0x90000000) ∧
    ¬Within 0x800bfa00 74 p ∧ ¬cw p 1 = true
  refine ⟨decide_eq_true (by unfold RAMWindow; omega),by omega,by unfold Within; omega,?_⟩
  intro h
  have : 0x81000000 ≤ p.toNat := (show RAMWindow p 1 ∧ 0x81000000 ≤ p.toNat from of_decide_eq_true h).2
  omega

private theorem codePerm (k : Kind) (p : Addr) (lo : 0x80000000 ≤ p.toNat)
    (hi : p.toNat < 0x800bfe00) : (env k).canRead p 1 = true ∧ ¬stack (env k) p ∧
      ¬image (env k) p ∧ ¬(env k).canWrite p 1 = true := by
  change cr p 1 = true ∧ ¬(0x90000000 - 224 ≤ p.toNat ∧ p.toNat < 0x90000000) ∧
    ¬Within 0x800bfe00 (length k) p ∧ ¬cw p 1 = true
  refine ⟨decide_eq_true (by unfold RAMWindow; omega),by omega,by unfold Within; omega,?_⟩
  intro h
  have : 0x81000000 ≤ p.toNat := (show RAMWindow p 1 ∧ 0x81000000 ≤ p.toNat from of_decide_eq_true h).2
  omega

private theorem placement (k : Kind) (c : CPU) :
    (mkEnv k c).placed = (RAMWindow (mkEnv k c).base (extent k) ∧ (mkEnv k c).base.toNat % 4 = 0 ∧
      Loaded k (mkEnv k c) (site k) c) := rfl

private theorem innerPlacement (k : Kind) (u : SailMachine) (c : CPU) :
    let d := child k (env k) (site k) u c
    d.placed = (RAMWindow d.base 76 ∧ d.base.toNat % 4 = 0 ∧ Lantern.Proofs.RISCV64.BalanceChurn.Loaded k d Lantern.Proofs.RISCV64.BalanceChurn.site c) := by
  intro d
  rfl

private theorem innerLayout (k : Kind) : Lantern.Proofs.RISCV64.BalanceChurn.Layout k (child k (env k) (site k) (sail k) (cpu k)) sample Lantern.Proofs.RISCV64.BalanceChurn.site := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,fun _ hp => of_decide_eq_true hp,rfl,
    ?_,rfl,by decide,by decide,nestedActive k,?_,by decide,by decide,rfl,rfl,by decide,by decide,?_,
    nestedEpoch k,by decide,by decide,?_,nestedSlot k,?_,by decide,by decide,?_,?_⟩
  · exact innerPlacement k (sail k) (cpu k)
  · change ((0x800bfa00 : Addr) + 12#64 + (Lantern.Proofs.RISCV64.BalanceChurn.site.hi.signExtend 64 <<< 12)) + Lantern.Proofs.RISCV64.BalanceChurn.site.lo.signExtend 64 = Lantern.Proofs.RISCV64.BalanceChurn.site.callee
    decide
  · intro p hp
    change Within 0x800bf6e0 228 p at hp
    unfold Within at hp
    exact innerPerm k p (by omega) (by omega)
  · intro p hp
    change Within 0x800bf4b0 24 p at hp
    unfold Within at hp
    obtain ⟨r,s,i,w⟩ := innerPerm k p (by omega) (by omega)
    exact ⟨r,s,by change ¬Within 0x800bf6e0 228 p; unfold Within; omega,w,i⟩
  · intro p hp
    change Within 0x800bf2f0 12 p at hp
    unfold Within at hp
    obtain ⟨r,s,i,w⟩ := innerPerm k p (by omega) (by omega)
    exact ⟨r,s,by change ¬Within 0x800bf6e0 228 p; unfold Within; omega,
      by change ¬Within 0x800bf4b0 24 p; unfold Within; omega,w,i⟩
  · intro p hp
    change ¬(0x90000000 - 176 ≤ p.toNat ∧ p.toNat < 0x90000000)
    simp only [Lantern.Reference.BalanceChurn.argumentByte,Lantern.Reference.GetTotalActiveBalance.argumentByte,sample,Lantern.Proofs.RISCV64.BalanceChurn.sample,Within,Lantern.Reference.BalanceChurn.configBytes] at hp
    omega
  · intro p hp
    change Within 0x81000000 0x3948 p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro p hp
    change Within 0x82000000 32 p at hp
    unfold Within at hp
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow; omega),decide_eq_true (by unfold RAMWindow; omega)⟩


private theorem wLayout (k : Kind) : Layout k (env k) sample (site k) := by
  refine ⟨rfl,rfl,rfl,rfl,placement k (cpu k),rfl,fun _ hp => of_decide_eq_true hp,rfl,
    ?_,rfl,?_,?_,nestedOwn k,?_,innerLayout k,?_,?_,by decide,by decide,?_,?_⟩
  · change ((0x800bfe00 : Addr) + BitVec.ofNat 64 (body k) + ((site k).hi.signExtend 64 <<< 12)) +
      (site k).lo.signExtend 64 = (site k).target
    cases k <;> decide
  · change RAMWindow 0x800bfa00 76; decide
  · change (0x800bfa00 : Nat) % 4 = 0; decide
  · intro p hp
    change Within 0x800bfa00 76 p at hp
    unfold Within at hp
    exact codePerm k p (by omega) (by omega)
  · intro p hp
    change Within 0x800bf6e0 228 p ∨ Within 0x800bf4b0 24 p ∨ Within 0x800bf2f0 12 p at hp
    unfold Within at hp
    obtain ⟨_,st,im,_⟩ := codePerm k p (by omega) (by omega)
    exact ⟨st,im⟩
  · intro p hp
    change ¬(0x90000000 - 224 ≤ p.toNat ∧ p.toNat < 0x90000000)
    simp only [argumentByte,Lantern.Reference.BalanceChurn.argumentByte,Lantern.Reference.GetTotalActiveBalance.argumentByte,sample,Lantern.Proofs.RISCV64.BalanceChurn.sample,Within,Lantern.Reference.BalanceChurn.configBytes] at hp
    omega
  · intro p hp
    change Within 0x81000000 0x3948 p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro p hp
    change Within 0x82000000 32 p at hp
    unfold Within at hp
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow; omega),decide_eq_true (by unfold RAMWindow; omega)⟩

theorem nonVacuity (k : Kind) : ∃ e m a, (spec k).entry m a ∧ (machine k).admissible e m a := by
  have size : extent k ≤ 52 ∧ length k ≤ 50 := by cases k <;> decide
  refine ⟨env k,(cells k).data,sample,entry k,?_,site k,wLayout k⟩
  refine {
    board := scalarStateInit_board (cpu k).pc (cpu k).reg (cells k).ram
    view := view k
    placed := by
      rw [(wLayout k).placed]
      exact ⟨by change RAMWindow 0x800bfe00 (extent k); cases k <;> decide,by change (0x800bfe00 : Nat) % 4 = 0;decide,ownBytes k⟩
    imageRead := ?_
    memory := fun _ => rfl
    pc := rfl
    argCount := by decide
    argRegs := ?_
    argFit := ?_
    spAligned := by change (0x90000000 : Nat) % 16 = 0; decide
    stackBound := rfl
    stackRAM := by change 0x80000000 + 224 ≤ 0x90000000 ∧ 0x90000000 ≤ 0x100000000; decide
    raEven := by change (0x80001000 : Nat) % 2 = 0;decide
    stackApart := ?_
    dataApart := ?_
    stackPerm := ?_
    readPerm := ?_
    writePerm := ?_ }
  · intro p hp
    change Within 0x800bfe00 (extent k) p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro i hi
    change i < 4 at hi
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => omega
  · intro x hx
    simp only [argsList,Lantern.Reference.BalanceChurn.argsList,sample,Lantern.Proofs.RISCV64.BalanceChurn.sample,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · intro p hp
    change 0x90000000 - 224 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    refine ⟨?_,fun h => ?_,?_⟩
    · change ¬Within 0x800bfe00 (length k) p; unfold Within; omega
    · have := readRange k p h; omega
    · change ¬Within 0x83000000 8 p; unfold Within; omega
  · intro p hp
    change Within 0x83000000 8 p at hp
    change ¬Within 0x800bfe00 (length k) p
    unfold Within at hp ⊢
    omega
  · intro p hp
    change 0x90000000 - 224 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow; omega),decide_eq_true (by unfold RAMWindow; omega)⟩
  · intro p hp
    have := readRange k p hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro p hp
    change Within 0x83000000 8 p at hp
    unfold Within at hp
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow; omega),decide_eq_true (by unfold RAMWindow; omega)⟩

end Lantern.Proofs.RISCV64.ActivationChurn

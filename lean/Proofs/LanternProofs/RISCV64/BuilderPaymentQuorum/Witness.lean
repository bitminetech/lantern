import LanternProofs.RISCV64.BuilderPaymentQuorum.Memory

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BuilderPaymentQuorum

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

open Lantern.Reference.BuilderPaymentQuorum

variable {k : Preset} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


private theorem codePerm (k : Preset) (p : Addr) (lo : 0x80000000 ≤ p.toNat)
    (hi : p.toNat < 0x800bfa00) : (env k).canRead p 1 = true ∧ ¬stack (env k) p ∧
      ¬image (env k) p ∧ ¬(env k).canWrite p 1 = true := by
  change cr p 1 = true ∧ ¬(0x90000000 - 240 ≤ p.toNat ∧ p.toNat < 0x90000000) ∧
    ¬Within 0x800bfa00 124 p ∧ ¬cw p 1 = true
  refine ⟨decide_eq_true (by unfold RAMWindow; omega),by omega,by unfold Within; omega,?_⟩
  intro h
  have : 0x81000000 ≤ p.toNat := (show RAMWindow p 1 ∧ 0x81000000 ≤ p.toNat from of_decide_eq_true h).2
  omega

private theorem placement (k : Preset) (c : CPU) :
    (mkEnv k c).placed = (RAMWindow (mkEnv k c).base 126 ∧ (mkEnv k c).base.toNat % 4 = 0 ∧
      Loaded k (mkEnv k c) site c) := rfl

private theorem wLayout (k : Preset) (hk : k = .minimal) : Layout k (env k) sample site := by
  refine ⟨hk,rfl,rfl,rfl,rfl,rfl,?_,rfl,fun _ hp => of_decide_eq_true hp,rfl,
    ?_,rfl,by decide,by decide,activeBytes k,?_,by decide,by decide,rfl,rfl,by decide,by decide,?_,
    epochBytes k,by decide,by decide,?_,slotBytes k,?_,by decide,by decide,?_,?_⟩
  · exact placement k (cpu k)
  · change ((0x800bfa00 : Addr) + 28#64 + (site.hi.signExtend 64 <<< 12)) + site.lo.signExtend 64 = site.callee
    decide
  · intro p hp
    change Within 0x800bf6e0 228 p at hp
    unfold Within at hp
    exact codePerm k p (by omega) (by omega)
  · intro p hp
    change Within 0x800bf4b0 24 p at hp
    unfold Within at hp
    obtain ⟨r,s,i,w⟩ := codePerm k p (by omega) (by omega)
    exact ⟨r,s,by change ¬Within 0x800bf6e0 228 p; unfold Within; omega,w,i⟩
  · intro p hp
    change Within 0x800bf2f0 12 p at hp
    unfold Within at hp
    obtain ⟨r,s,i,w⟩ := codePerm k p (by omega) (by omega)
    exact ⟨r,s,by change ¬Within 0x800bf6e0 228 p; unfold Within; omega,
      by change ¬Within 0x800bf4b0 24 p; unfold Within; omega,w,i⟩
  · intro p hp
    change ¬(0x90000000 - 240 ≤ p.toNat ∧ p.toNat < 0x90000000)
    simp only [argumentByte,Lantern.Reference.GetTotalActiveBalance.argumentByte,sample,Within] at hp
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

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let k := Preset.minimal
  refine ⟨env k,(cells k).data,sample,entry k,?_,site,wLayout k rfl⟩
  refine {
    board := scalarStateInit_board (cpu k).pc (cpu k).reg (cells k).ram
    view := view k
    placed := by
      rw [(wLayout k rfl).placed]
      exact ⟨by change RAMWindow 0x800bfa00 126; decide,by change (0x800bfa00 : Nat) % 4 = 0;decide,ownBytes k⟩
    imageRead := ?_
    memory := fun _ => rfl
    pc := rfl
    argCount := by decide
    argRegs := ?_
    argFit := ?_
    spAligned := by change (0x90000000 : Nat) % 16 = 0; decide
    stackBound := rfl
    stackRAM := by change 0x80000000 + 240 ≤ 0x90000000 ∧ 0x90000000 ≤ 0x100000000; decide
    raEven := by change (0x80001000 : Nat) % 2 = 0;decide
    stackApart := ?_
    dataApart := ?_
    stackPerm := ?_
    readPerm := ?_
    writePerm := ?_ }
  · intro p hp
    change Within 0x800bfa00 126 p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro i hi
    change i < 3 at hi
    match i with
    | 0 | 1 | 2 => rfl
    | _ + 3 => omega
  · intro x hx
    simp only [argsList,sample,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · intro p hp
    change 0x90000000 - 240 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    refine ⟨?_,fun h => ?_,?_⟩
    · change ¬Within 0x800bfa00 124 p; unfold Within; omega
    · have := readRange k p h; omega
    · change ¬Within 0x83000000 8 p; unfold Within; omega
  · intro p hp
    change Within 0x83000000 8 p at hp
    change ¬Within 0x800bfa00 124 p
    unfold Within at hp ⊢
    omega
  · intro p hp
    change 0x90000000 - 240 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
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

end Lantern.Proofs.RISCV64.BuilderPaymentQuorum

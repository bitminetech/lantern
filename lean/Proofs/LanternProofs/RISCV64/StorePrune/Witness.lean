import LanternProofs.RISCV64.BalanceChurn.Sample
import LanternProofs.RISCV64.StorePrune.Public

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem


set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
set_option linter.unusedSimpArgs false

def cells : Lantern.Proofs.RISCV64.BalanceChurn.Image :=
  BalanceChurn.blank
    |>.byte 0x81000000 240
    |>.byte 0x81000001 10
    |>.byte 0x81000108 176
    |>.byte 0x81000109 8
    |>.byte 0x81000110 1
    |>.byte 0x81000118 240
    |>.byte 0x81000119 10
    |>.byte 0x81000900 255
    |>.byte 0x81000901 255
    |>.byte 0x81000902 255
    |>.byte 0x81000903 255
    |>.byte 0x81000904 255
    |>.byte 0x81000905 255
    |>.byte 0x81000906 255
    |>.byte 0x81000907 255
    |>.byte 0x82000000 32
    |>.byte 0x82000002 16
    |>.place 0x800bf880 452 (linkedByte .mainnet)

def sample : Args := ⟨.mainnet,0x81000000,0x82000000,2800,1048608,1,2800,0⟩

def cpu : CPU :=
  { pc := 0x800bf880
    regs := fun r =>
      if r = 1#5 then 0x80001000
      else if r = 2#5 then 0x90000000
      else if r = 10#5 then addr sample.store
      else if r = 11#5 then addr sample.scratch
      else 0#64
    mem := cells.data }

def sail : SailMachine :=
  scalarStateInit cpu.pc cpu.reg cells.ram

theorem view : StateAgrees ramWindowPred sail cpu :=
  ⟨scalarStateInit_regsAgree cpu cells.ram,
   fun p hp => cells.agrees p (of_decide_eq_true hp)⟩


def demo : Setup := ⟨0x800bf880,.mainnet,cpu,sail⟩

private abbrev env := demo.env

theorem sampleEntry : Entry cells.data sample := by
  refine ⟨by unfold Fits;decide, by unfold Fits;decide, rfl,rfl,by unfold Apart;decide,
    by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide,?_,?_⟩
  · intro i hi
    have : i = 0 := by change i < 1 at hi;omega
    subst i
    exact Or.inl rfl
  · intro i hi
    have : i = 0 := by change i < 1 at hi;omega
    subst i
    exact Or.inr (by decide)

theorem bounds (p : Addr) (hp : Readable sample p ∨ Writable sample p) :
    0x81000000 ≤ p.toNat ∧ p.toNat < 0x84000000 := by
  simp only [sample,Readable,Writable,Changed,base,fixed,StoreSize.fixedBytes,stride,
    StoreSize.stride_mainnet,Within,table,boundary,required,Nat.not_lt_zero,false_and,exists_false,or_false] at hp
  omega

theorem ownBytes (i : Nat) (hi : i < 452) :
    cells.data (0x800bf880 + addr i) = linkedByte .mainnet i := by
  have sum : (0x800bf880 + addr i).toNat = 0x800bf880 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change (0x800bf880 + i) % 2^64 = 0x800bf880 + i
    omega
  simp only [cells,BalanceChurn.Image.place,sum,ite_eq_left (by omega :
    0x800bf880 ≤ 0x800bf880 + i ∧ 0x800bf880 + i < 0x800bf880+452),Nat.add_sub_cancel_left]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨demo,cells.data,sample,sampleEntry,rfl,?_,?_,?_⟩
  swap
  · intro p hp
    change Within 0x82000000 1048608 p at hp
    change ¬(0x90000000 - 96 ≤ p.toNat ∧ p.toNat < 0x90000000)
    unfold Within at hp;omega
  swap
  · intro p hp
    change Within 0x81000000 2800 p at hp
    change ¬Within 0x800bf880 452 p
    unfold Within at *;omega
  refine {
    board := scalarStateInit_board cpu.pc cpu.reg cells.ram
    view := view
    placed := by change RAMWindow 0x800bf880 452;decide
    imageRead := ?_
    memory := fun _ => rfl
    pc := rfl
    argCount := by decide
    argRegs := ?_
    argFit := ?_
    spAligned := by change (0x90000000 : Nat) % 16 = 0; decide
    stackBound := rfl
    stackRAM := by change 0x80000000 + 96 ≤ 0x90000000 ∧ 0x90000000 ≤ 0x100000000; decide
    raEven := by change (0x80001000 : Nat) % 2 = 0;decide
    stackApart := ?_
    dataApart := ?_
    stackPerm := ?_
    readPerm := ?_
    writePerm := ?_ }
  · rw [show env.imageRead = Placed .mainnet ramWindowPred env.base env.cpu.mem from rfl]
    refine ⟨by change RAMWindow 0x800bf880 452;decide,by change (0x800bf880 : Nat) % 4 = 0;decide,?_,?_⟩
    · change ∀ i < 452, env.cpu.mem (env.base + addr i) = linkedByte .mainnet i
      exact ownBytes
    intro p hp
    change Within 0x800bf880 452 p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro i hi
    change i < 2 at hi
    match i with
    | 0 | 1 => rfl
    | _ + 2 => omega
  · intro x hx
    simp only [argsList,sample,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · intro p hp
    change 0x90000000 - 96 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    refine ⟨?_,fun h => ?_,fun h => ?_⟩
    · change ¬Within 0x800bf880 452 p
      unfold Within;omega
    · have := bounds p (.inl h);omega
    · have := bounds p (.inr h);omega
  · intro p hp
    have := bounds p (.inr hp)
    change ¬Within 0x800bf880 452 p
    unfold Within;omega
  · intro p hp
    change 0x90000000 - 96 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    constructor <;> exact decide_eq_true (by unfold RAMWindow;omega)
  · intro p hp
    have := bounds p (.inl hp)
    exact decide_eq_true (by unfold RAMWindow;omega)
  · intro p hp
    have := bounds p (.inr hp)
    constructor <;> exact decide_eq_true (by unfold RAMWindow;omega)

end Lantern.Proofs.RISCV64.StorePrune

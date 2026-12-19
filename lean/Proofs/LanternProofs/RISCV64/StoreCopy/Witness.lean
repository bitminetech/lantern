import LanternProofs.RISCV64.BalanceChurn.Sample
import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.Equal

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


def cells : Lantern.Proofs.RISCV64.BalanceChurn.Image :=
  Lantern.Proofs.RISCV64.BalanceChurn.blank.byte 0x81000000 176 |>.byte 0x81000001 8 |>.byte 0x81000108 176 |>.byte 0x81000109 8 |>.byte 0x81000118 176 |>.byte 0x81000119 8 |>.byte 0x82000800 176 |>.byte 0x82000801 8
    |>.place 0x800bf880 416 (linkedByte .mainnet)

def sample : Args := ⟨.mainnet,0x81000000,0x82000000,0x82000800,2224,2224,0,0,0,0,2224,2224⟩

def cpu : CPU :=
  { pc := 0x800bf880
    regs := fun r =>
      if r = 1#5 then 0x80001000
      else if r = 2#5 then 0x90000000
      else if r = 10#5 then addr sample.store
      else if r = 11#5 then addr sample.room
      else if r = 12#5 then addr sample.out
      else 0#64
    mem := cells.data }

def sail : SailMachine :=
  scalarStateInit cpu.pc cpu.reg cells.ram

def cr (p : Addr) (n : Nat) := decide (RAMWindow p n)
def cw (p : Addr) (n : Nat) := decide (RAMWindow p n ∧ 0x81000000 ≤ p.toNat)

theorem view : StateAgrees cr sail cpu :=
  ⟨scalarStateInit_regsAgree cpu cells.ram,
   fun p hp => cells.agrees p (of_decide_eq_true hp)⟩


def env : Env :=
  { sail := sail
    cpu := cpu
    base := 0x800bf880
    textBytes := 416
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees cr sail cpu
    board := ScalarBoard sail
    placed := RAMWindow 0x800bf880 416
    imageRead := Placed .mainnet ramWindowPred 0x800bf880 cpu.mem
    canRead := cr
    canWrite := cw
    execRun := Walk }

theorem sampleEntry : Entry cells.data sample := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide | unfold Fits; decide | unfold Apart; decide


theorem bounds (p : Addr) (hp : Readable sample p ∨ Writable sample p) :
    0x81000000 ≤ p.toNat ∧ p.toNat < 0x84000000 := by
  simp only [sample,Readable,Writable,live,StoreSize.fixedBytes,StoreSize.validatorStride,Lantern.Reference.StoreCopy.start,allocated,Nat.zero_mul,Within] at hp
  omega

theorem ownBytes (i : Nat) (hi : i < 416) :
    cells.data (0x800bf880 + addr i) = linkedByte .mainnet i := by
  have sum : (0x800bf880 + addr i).toNat = 0x800bf880 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change (0x800bf880 + i) % 2^64 = 0x800bf880 + i
    omega
  simp only [cells,BalanceChurn.Image.place,sum,ite_eq_left (by omega :
    0x800bf880 ≤ 0x800bf880 + i ∧ 0x800bf880 + i < 0x800bf880+416),Nat.add_sub_cancel_left]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨env,cells.data,sample,sampleEntry,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  refine {
    board := scalarStateInit_board cpu.pc cpu.reg cells.ram
    view := view
    placed := by change RAMWindow 0x800bf880 416;decide
    imageRead := ?_
    memory := fun _ => rfl
    pc := rfl
    argCount := by decide
    argRegs := ?_
    argFit := ?_
    spAligned := by change (0x90000000 : Nat) % 16 = 0; decide
    stackBound := rfl
    stackRAM := by change 0x80000000 + 0 ≤ 0x90000000 ∧ 0x90000000 ≤ 0x100000000; decide
    raEven := by change (0x80001000 : Nat) % 2 = 0;decide
    stackApart := ?_
    dataApart := ?_
    stackPerm := ?_
    readPerm := ?_
    writePerm := ?_ }
  · rw [show env.imageRead = Placed .mainnet ramWindowPred env.base env.cpu.mem from rfl]
    refine ⟨by change RAMWindow 0x800bf880 416;decide,by change (0x800bf880 : Nat) % 4 = 0;decide,?_,?_⟩
    · change ∀ i < 416, env.cpu.mem (env.base + addr i) = linkedByte .mainnet i
      exact ownBytes
    intro p hp
    change Within 0x800bf880 416 p at hp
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
    change 0x90000000 - 0 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    omega
  · intro p hp
    have := bounds p (.inr hp)
    change ¬Within 0x800bf880 416 p
    unfold Within;omega
  · intro p hp
    change 0x90000000 - 0 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    omega
  · intro p hp
    have := bounds p (.inl hp)
    exact decide_eq_true (by unfold RAMWindow;omega)
  · intro p hp
    have := bounds p (.inr hp)
    change cr p 1 = true ∧ cw p 1 = true
    exact ⟨decide_eq_true (by unfold RAMWindow;omega),decide_eq_true (by unfold RAMWindow;omega)⟩





end Lantern.Proofs.RISCV64.StoreCopy

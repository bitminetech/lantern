import LanternProofs.RISCV64.BalanceChurn.Sample
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Equal

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


def cells : Lantern.Proofs.RISCV64.BalanceChurn.Image :=
  Lantern.Proofs.RISCV64.BalanceChurn.blank.byte 0x81000000 64 |>.byte 0x81000001 220 |>.byte 0x81000002 47 |>.byte 0x8129c4f8 64 |>.byte 0x8129c4f9 215 |>.byte 0x8129c4fa 47 |>.byte 0x8129d710 64 |>.byte 0x8129d711 215 |>.byte 0x8129d712 47 |>.byte 0x8129d720 64 |>.byte 0x8129d721 220 |>.byte 0x8129d722 47 |>.byte 0x82000802 16
    |>.place 0x800bf880 328 (linkedByte .mainnet)

def sample : Args := ⟨.mainnet,0x81000000,0x81ffdd40,0x82000000,0x82000800,0x81ffd800,
  3136576,1048576,3135296,0,3135296,0,0,0,0,
  fun _ => ⟨⟨Vector.replicate 48 0⟩,0,Vector.replicate 20 0,0,0,0⟩,
  ⟨Vector.ofFn (fun i => byteAt cells.data (0x81ffdd40 + i.val)),
    ⟨Vector.ofFn (fun i => byteAt cells.data (0x81ffdd40+20 + i.val))⟩⟩,
  fun _ => ⟨Vector.replicate 20 0,0,0⟩,
  fun i => ⟨0,⟨Vector.replicate 20 0,
    UInt64.ofNat (u64At cells.data (0x81000000+0x29c910+56 * i+8+24)),
    UInt64.ofNat (u64At cells.data (0x81000000+0x29c910+56 * i+8+32))⟩,0⟩⟩

def cpu : CPU :=
  { pc := 0x800bf880
    regs := fun r =>
      if r = 1#5 then 0x80001000
      else if r = 2#5 then 0x90000000
      else if r = 10#5 then addr sample.state
      else if r = 11#5 then addr sample.request
      else if r = 12#5 then addr sample.config
      else if r = 13#5 then addr sample.scratch
      else if r = 14#5 then addr sample.out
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
    textBytes := 328
    entryOffset := 0
    bound := 0
    calleeName := fun _ => ""
    view := StateAgrees cr sail cpu
    board := ScalarBoard sail
    placed := RAMWindow 0x800bf880 328
    imageRead := Placed .mainnet ramWindowPred 0x800bf880 cpu.mem
    canRead := cr
    canWrite := cw
    execRun := Walk }

theorem sampleEntry : Entry cells.data sample := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_35 =>
    intro i hi
    simp only [sample,Vector.getElem_ofFn]
  case refine_36 =>
    intro i hi
    simp only [sample,Vector.getElem_ofFn]
  case refine_41 =>
    intro pay i hi
    cases pay
    · exact (Nat.not_lt_zero i hi).elim
    · constructor <;> exact (UInt64.toNat_ofNat_of_lt' (GetTotalActiveBalance.u64At_lt _ _)).symm
  all_goals first | decide | unfold Fits; decide | unfold Apart; decide | intro j hj; exact (Nat.not_lt_zero j hj).elim


theorem bounds (p : Addr) (hp : Readable sample p ∨ Writable sample p) :
    0x81000000 ≤ p.toNat ∧ p.toNat < 0x84000000 := by
  simp only [sample,Readable,Writable,Within] at hp
  omega

theorem ownBytes (i : Nat) (hi : i < 328) :
    cells.data (0x800bf880 + addr i) = linkedByte .mainnet i := by
  have sum : (0x800bf880 + addr i).toNat = 0x800bf880 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
    change (0x800bf880 + i) % 2^64 = 0x800bf880 + i
    omega
  simp only [cells,BalanceChurn.Image.place,sum,ite_eq_left (by omega :
    0x800bf880 ≤ 0x800bf880 + i ∧ 0x800bf880 + i < 0x800bf880+328),Nat.add_sub_cancel_left]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨env,cells.data,sample,sampleEntry,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  refine {
    board := scalarStateInit_board cpu.pc cpu.reg cells.ram
    view := view
    placed := by change RAMWindow 0x800bf880 328;decide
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
    refine ⟨by change RAMWindow 0x800bf880 328;decide,by change (0x800bf880 : Nat) % 4 = 0;decide,?_,?_⟩
    · change ∀ i < 328, env.cpu.mem (env.base + addr i) = linkedByte .mainnet i
      exact ownBytes
    intro p hp
    change Within 0x800bf880 328 p at hp
    unfold Within at hp
    exact decide_eq_true (by unfold RAMWindow; omega)
  · intro i hi
    change i < 5 at hi
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | _ + 5 => omega
  · intro x hx
    simp only [argsList,sample,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · intro p hp
    change 0x90000000 - 0 ≤ p.toNat ∧ p.toNat < 0x90000000 at hp
    omega
  · intro p hp
    have := bounds p (.inr hp)
    change ¬Within 0x800bf880 328 p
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





end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

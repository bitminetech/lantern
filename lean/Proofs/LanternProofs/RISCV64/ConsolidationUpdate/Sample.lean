import LanternProofs.RISCV64.BalanceChurn.Sample
import LanternProofs.RISCV64.GloasConsolidation.Memory
import LanternProofs.RISCV64.ConsolidationUpdate.Equal

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

def sample : Args :=
  { preset := .minimal, state := 0x81000000, config := 0x81800000, scratch := 0x82000000,
    out := 0x83000000, fork := .gloas, stateBytes := 0x3948, scratchBytes := 32,
    amount := 0x84000000, verdict := 0x85000000 }
def site : Site := ⟨0x800bfa00,0,0,Lantern.Proofs.RISCV64.BalanceChurn.site⟩
def cells : Lantern.Proofs.RISCV64.GloasConsolidation.Image :=
  (Lantern.Proofs.RISCV64.GloasConsolidation.cells .minimal).place 0x800bf910 236 (linkedByte (mode sample))

def cpu : CPU :=
  { pc := 0x800bf910
    regs := fun r =>
      if r = 1#5 then 0x80001000
      else if r = 2#5 then 0x90000000
      else if r = 10#5 then addr sample.state
      else if r = 11#5 then addr sample.amount
      else if r = 12#5 then addr sample.config
      else if r = 13#5 then addr sample.scratch
      else if r = 14#5 then addr sample.out
      else if r = 15#5 then addr sample.verdict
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
    base := 0x800bf910
    textBytes := 306
    entryOffset := 0
    bound := 288
    calleeName := fun p =>
      if p = site.target then (Lantern.Reference.GloasConsolidation.spec .minimal).name
      else if p = Lantern.Proofs.RISCV64.GloasConsolidation.site.callee then "lantern_get_total_active_balance"
      else if p = Lantern.Proofs.RISCV64.GloasConsolidation.site.epoch then "lantern_get_current_epoch"
      else if p = Lantern.Proofs.RISCV64.GloasConsolidation.site.slot then "lantern_compute_epoch_at_slot"
      else ""
    view := StateAgrees cr sail cpu
    board := ScalarBoard sail
    placed := RAMWindow 0x800bf910 306
    imageRead := Placed (mode sample) ramWindowPred 0x800bf910 cpu.mem
    canRead := cr
    canWrite := cw
    execRun := Walk 0x800bf910 }

theorem count :
    GetTotalActiveBalance.validatorsCount cells.data sample.toBalance = 0 := by
  decide

theorem entry : Lantern.Reference.GetConsolidationChurnLimit.GloasEntry cells.data sample.toLimit := by
  refine ⟨?_,?_,by unfold Fits; decide,by decide,by unfold Apart; decide,
    by unfold Apart; decide,?_⟩
  · rfl
  · have off : GetTotalActiveBalance.validatorsPartOffset cells.data sample.toBalance = 0x3948 := by
      decide
    have sc : GetTotalActiveBalance.scratchSize cells.data sample.toBalance = 32 := by
      decide
    unfold GetTotalActiveBalance.entry GetTotalActiveBalance.layout
    rw [count,off,sc]
    refine ⟨by decide,by unfold Fits; decide,by decide,by decide,by unfold Fits; decide,
      ⟨by decide,?_,?_⟩,by decide,by unfold Fits; decide,by unfold Apart; decide,by unfold Apart; decide,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide,
      ?_,by unfold Fits; decide,by decide,Nat.zero_le _,?_,?_,?_,rfl,
      by unfold Apart; decide,by unfold Apart; decide,by unfold Apart; decide⟩
    all_goals first | decide | unfold Fits; decide
  · decide


theorem sampleEntry : Entry .consolidation cells.data sample := by
  refine ⟨entry,Or.inr (Or.inr rfl),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide | unfold Fits; decide | unfold Apart; decide

theorem memAt (p : Addr) :
    env.cpu.mem p =
    if 0x800bf910 ≤ p.toNat ∧ p.toNat < 0x800bf910 + 236 then
      linkedByte (mode sample) (p.toNat - 0x800bf910)
    else (Lantern.Proofs.RISCV64.GloasConsolidation.env .minimal).cpu.mem p := rfl

theorem belowSample (p : Addr) (hp : p.toNat < 0x800bf910) :
    env.cpu.mem p = (Lantern.Proofs.RISCV64.GloasConsolidation.env .minimal).cpu.mem p := by
  rw [memAt,ite_eq_right (by omega)]
theorem ownBytes (i : Nat) (hi : i < 236) :
    env.cpu.mem (env.base + BitVec.ofNat 64 i) = linkedByte (mode sample) i := by
  have hadd : (env.base + BitVec.ofNat 64 i).toNat = 0x800bf910 + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show env.base.toNat = 0x800bf910 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [memAt,hadd,ite_eq_left (by omega),Nat.add_sub_cancel_left]


theorem nestedOwn (i : Nat) (hi : i < 64) :
    env.cpu.mem (site.target + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.GloasConsolidation.linkedByte .minimal Lantern.Proofs.RISCV64.GloasConsolidation.site.hi Lantern.Proofs.RISCV64.GloasConsolidation.site.lo i := by
  rw [memAt,ite_eq_right (by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,show site.target.toNat = 0x800bfa00 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega)]
  rw [show site.target = (Lantern.Proofs.RISCV64.GloasConsolidation.env .minimal).base from rfl,Lantern.Proofs.RISCV64.GloasConsolidation.ownBytes .minimal i hi]

theorem nestedActive (i : Nat) (hi : i < 226) :
    env.cpu.mem (Lantern.Proofs.RISCV64.GloasConsolidation.site.callee + BitVec.ofNat 64 i) = _root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte .minimal Lantern.Proofs.RISCV64.GloasConsolidation.site.hi1 Lantern.Proofs.RISCV64.GloasConsolidation.site.lo1 i := by
  rw [belowSample]
  · exact Lantern.Proofs.RISCV64.GloasConsolidation.activeBytes .minimal i hi
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,show Lantern.Proofs.RISCV64.GloasConsolidation.site.callee.toNat = 0x800bf6e0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem nestedEpoch (i : Nat) (hi : i < 22) :
    env.cpu.mem (Lantern.Proofs.RISCV64.GloasConsolidation.site.epoch + BitVec.ofNat 64 i) = Lantern.Proofs.RISCV64.GloasConsolidation.epochByte Lantern.Proofs.RISCV64.GloasConsolidation.site i := by
  rw [belowSample]
  · exact Lantern.Proofs.RISCV64.GloasConsolidation.epochBytes .minimal i hi
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,show Lantern.Proofs.RISCV64.GloasConsolidation.site.epoch.toNat = 0x800bf4b0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem nestedSlot (i : Nat) (hi : i < 10) :
    env.cpu.mem (Lantern.Proofs.RISCV64.GloasConsolidation.site.slot + BitVec.ofNat 64 i) = (Lantern.Proofs.RISCV64.GloasConsolidation.slotCode Lantern.Proofs.RISCV64.GloasConsolidation.site)[i]!.toBitVec := by
  rw [belowSample]
  · exact Lantern.Proofs.RISCV64.GloasConsolidation.slotBytes .minimal i hi
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat,show Lantern.Proofs.RISCV64.GloasConsolidation.site.slot.toNat = 0x800bf2f0 from rfl,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega


end Lantern.Proofs.RISCV64.ConsolidationUpdate

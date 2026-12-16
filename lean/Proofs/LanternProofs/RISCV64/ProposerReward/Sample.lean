import LanternProofs.RISCV64.ProposerReward.Control

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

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

open Lantern.Reference.GetProposerReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

open _root_.Lantern.Proofs.RISCV64.ValidatorReward (slotCode epochByte)

open _root_.Lantern.Proofs.RISCV64.BaseReward (Image blank)

def sample : Args :=
  { preset := .minimal, state := 0x81000000, scratch := 0x82000000,
    out := 0x83000000, fork := .phase0, stateBytes := 0x39c8, scratchBytes := 40, index := 0x82200000 }

def site : Site :=
  ⟨⟨⟨0x800bf6e0,0x800bf000,0xfffff#20,0x5ea#12,0x800bf4b0,0x800bf2f0,.minimal,0#20,0xcd8#12,0#20,0xdb0#12,0#20,0xe38#12⟩,
    0x800c0000,true,0#20,0xcd2#12,0xfffff#20,0x5e4#12⟩,0x800bfa00,0#20,0xdf8#12⟩

def data : Image :=
  blank.byte 0x81000000 0xc8 |>.byte 0x81000001 0x39
    |>.byte 0x81001128 0x48 |>.byte 0x81001129 0x39
    |>.byte 0x81001138 0xc8 |>.byte 0x81001139 0x39
    |>.byte 0x82000000 40 |>.byte 0x81001130 1 |>.byte 0x81003998 1

def cells : Image :=
  data.place 0x800bf000 50 _root_.Lantern.Proofs.RISCV64.lantern_integer_squareroot.linkedByte
    |>.place 0x800bf2f0 10 (fun i => (slotCode site.base)[i]!.toBitVec)
    |>.place 0x800bf4b0 22 (epochByte site.base)
    |>.place 0x800bf6e0 226 (_root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte .minimal site.base.hi1 site.base.lo1)
    |>.place 0x800bfa00 108 site.base.byte
    |>.place 0x800bfc00 40 site.byte

def cpu : CPU :=
  { pc := 0x800bfc00
    regs := fun r =>
      if r = 1#5 then 0x80001000
      else if r = 2#5 then 0x90000000
      else if r = 10#5 then addr sample.state
      else if r = 11#5 then addr sample.index
      else if r = 12#5 then addr sample.scratch
      else if r = 13#5 then addr sample.out
      else 0#64
    mem := cells.data }

def sail : SailMachine :=
  scalarStateInit cpu.pc cpu.reg cells.ram

def cr (p : Addr) (n : Nat) := decide (RAMWindow p n)
def cw (p : Addr) (n : Nat) := decide (RAMWindow p n ∧ 0x81000000 ≤ p.toNat)

theorem view : StateAgrees cr sail cpu :=
  ⟨scalarStateInit_regsAgree cpu cells.ram,
   fun p hp => cells.agrees p (of_decide_eq_true hp)⟩

end Lantern.Proofs.RISCV64.ProposerReward

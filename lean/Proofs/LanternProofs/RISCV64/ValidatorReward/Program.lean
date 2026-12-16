import LanternReference.ValidatorRewardCall
import LanternModels.RISCV64.lantern_get_base_rewardImage
import LanternProofs.RISCV64.BaseReward.Witness

namespace Lantern.Proofs.RISCV64.ValidatorReward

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

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def bytes : Bool → Preset → ByteArray
  | true, .mainnet => lantern_get_base_reward.bytes0
  | false, .mainnet => lantern_get_base_reward.bytes1
  | true, .minimal => lantern_get_base_reward.bytes2
  | false, .minimal => lantern_get_base_reward.bytes3

def len (k : Bool) (p : Preset) := (if k then 112 else 100) - if p = .minimal then 4 else 0

def branch (k : Bool) (p : Preset) : BitVec 16 :=
  if k then (if p = .mainnet then 0xe931 else 0xe921)
  else (if p = .mainnet then 0xe521 else 0xe131)

def linkedByte (k : Bool) (p : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (rh : BitVec 20) (rl : BitVec 12) (i : Nat) : BitVec 8 :=
  if 14 ≤ i ∧ i < 18 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.auipcWord hi).extractLsb' (8 * (i - 14)) 8
  else if 18 ≤ i ∧ i < 22 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.jalrWord lo).extractLsb' (8 * (i - 18)) 8
  else if 22 ≤ i ∧ i < 24 then (branch k p).extractLsb' (8 * (i - 22)) 8
  else if k ∧ 28 ≤ i ∧ i < 32 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.auipcWord rh).extractLsb' (8 * (i - 28)) 8
  else if k ∧ 32 ≤ i ∧ i < 36 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.jalrWord rl).extractLsb' (8 * (i - 32)) 8
  else if h : i < (bytes k p).size then (bytes k p)[i].toBitVec else 0#8

end Lantern.Proofs.RISCV64.ValidatorReward

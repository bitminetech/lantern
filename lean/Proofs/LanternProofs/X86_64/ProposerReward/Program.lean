import LanternReference.ProposerRewardCall
import LanternModels.X86_64.lantern_get_proposer_rewardImage
import LanternProofs.X86_64.ValidatorReward.Witness

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

abbrev bytes := lantern_get_proposer_reward.bytes0

def linkedBytes (disp : Val) : ByteArray :=
  bytes.extract 0 14 ++ BaseReward.dispBytes disp ++ bytes.extract 18 52

theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 52 := by
  have sz : (BaseReward.dispBytes disp).size = 4 := rfl
  simp only [linkedBytes,ByteArray.size_append,sz]
  decide +kernel

abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 24),4⟩
abbrev i4 : Instr := ⟨.mov .q (.mem {base := some .rsp}) (.reg .rcx),4⟩
abbrev i8 : Instr := ⟨.lea .q .rcx {base := some .rsp,disp := 8},5⟩
abbrev i13 := BaseReward.i13
abbrev i18 := BaseReward.i18
abbrev i21 : Instr := ⟨.jcc .ne 24,2⟩
abbrev i23 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp,disp := 8}),5⟩
abbrev i28 : Instr := ⟨.mov .d (.reg .rcx) (.imm 8),5⟩
abbrev i33 := BaseReward.i48
abbrev i35 := ValidatorReward.divide
abbrev i38 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}),4⟩
abbrev i42 := BaseReward.i59
abbrev i45 := BaseReward.i62
abbrev i47 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 24),4⟩
abbrev i51 := BaseReward.i68

def instrAt (disp : Val) : Nat → Option Instr
  | 0 => some i0
  | 4 => some i4
  | 8 => some i8
  | 13 => some (i13 disp)
  | 18 => some i18
  | 21 => some i21
  | 23 => some i23
  | 28 => some i28
  | 33 => some i33
  | 35 => some i35
  | 38 => some i38
  | 42 => some i42
  | 45 => some i45
  | 47 => some i47
  | 51 => some i51
  | _ => none

theorem instrAt_lt {disp n i} (h : instrAt disp n = some i) : n < 52 := by
  unfold instrAt at h
  split at h <;> first | omega | contradiction

end Lantern.Proofs.X86_64.ProposerReward

import LanternReference.ValidatorRewardCall
import LanternModels.X86_64.lantern_get_base_rewardImage
import LanternProofs.X86_64.BaseReward.Witness

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def bytes : Bool → Preset → ByteArray
  | true, .mainnet => lantern_get_base_reward.bytes0
  | false, .mainnet => lantern_get_base_reward.bytes1
  | true, .minimal => lantern_get_base_reward.bytes2
  | false, .minimal => lantern_get_base_reward.bytes3

def len (k : Bool) := if k then 112 else 100

def linkedBytes (k : Bool) (p : Preset) (disp root : Val) : ByteArray :=
  let b := bytes k p
  b.extract 0 27 ++ BaseReward.dispBytes disp ++
    (if k then b.extract 31 47 ++ BaseReward.dispBytes root ++ b.extract 51 112
     else b.extract 31 100)

theorem linkedBytes_size (k : Bool) (p : Preset) (disp root : Val) :
    (linkedBytes k p disp root).size = len k := by
  have sz (d : Val) : (BaseReward.dispBytes d).size = 4 := rfl
  cases k <;> cases p <;> simp only [linkedBytes,ByteArray.size_append,sz,ite_true,Bool.false_eq_true,ite_false] <;> decide +kernel

abbrev i0 (k : Bool) : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm (if k then 56 else 40)),4⟩
abbrev i4 : Instr := ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi),4⟩
abbrev i8 : Instr := ⟨.mov .q (.mem {base := some .rsp,disp := 8}) (.reg .rsi),5⟩
abbrev i13 : Instr := ⟨.mov .q (.mem {base := some .rsp,disp := 16}) (.reg .rcx),5⟩
abbrev i18 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rdx),3⟩
abbrev i21 : Instr := ⟨.lea .q .rdx {base := some .rsp,disp := 24},5⟩
abbrev i26 := BaseReward.i13
abbrev i31 := BaseReward.i18
abbrev i34 (k : Bool) : Instr := ⟨.jcc .ne (if k then 71 else 59),2⟩

abbrev i36 : Instr := ⟨.lea .q .rdi {base := some .rsp, disp := 24},5⟩
abbrev i41 : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 32},5⟩
abbrev i46 := BaseReward.i33

abbrev getState : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}),4⟩
abbrev getIndex : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp,disp := 8}),5⟩
abbrev readIndex : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}),3⟩
abbrev partOffset (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi,disp := addr (GetTotalActiveBalance.validatorsOffset p)}),7⟩
abbrev getPart : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi),3⟩
abbrev scale : Instr := ⟨.shift .shl .q (.reg .rsi) (.imm8 7),4⟩
abbrev balance : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {base := some .rcx,index := some .rsi,scale := .s1,disp := 80}),5⟩
abbrev factor : Instr := ⟨.imulr .q .rax (.reg .rax) (some 64),4⟩
abbrev divideRoot : Instr := ⟨.muldiv .div .q (.mem {base := some .rsp,disp := 32}),5⟩
abbrev quarter : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 2),4⟩
abbrev increment : Instr := ⟨.mov .q (.reg .rcx) (.imm 1000000000),7⟩
abbrev divide : Instr := ⟨.muldiv .div .q (.reg .rcx),3⟩
abbrev multiply : Instr := ⟨.imulr .q .rax (.mem {base := some .rsp,disp := 24}) none,6⟩
abbrev destination : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp,disp := 16}),5⟩
abbrev restore (k : Bool) : Instr := ⟨.bin .add .q (.reg .rsp) (.imm (if k then 56 else 40)),4⟩

def instrAt (k : Bool) (p : Preset) (disp root : Val) (pc : Nat) : Option Instr :=
  match pc with
  | 0 => some (i0 k)
  | 4 => some i4
  | 8 => some i8
  | 13 => some i13
  | 18 => some i18
  | 21 => some i21
  | 26 => some (i26 disp)
  | 31 => some i31
  | 34 => some (i34 k)
  | n => if k then
    match n with
    | 36 => some i36
    | 41 => some i41
    | 46 => some (i46 root)
    | 51 => some getState
    | 55 => some getIndex
    | 60 => some readIndex
    | 63 => some (partOffset p)
    | 70 => some getPart
    | 73 => some scale
    | 77 => some balance
    | 82 => some factor
    | 86 => some BaseReward.i48
    | 88 => some divideRoot
    | 93 => some quarter
    | 97 => some destination
    | 102 => some BaseReward.i59
    | 105 => some BaseReward.i62
    | 107 => some (restore k)
    | 111 => some BaseReward.i68
    | _ => none
    else match n with
    | 36 => some getState
    | 40 => some getIndex
    | 45 => some readIndex
    | 48 => some (partOffset p)
    | 55 => some getPart
    | 58 => some scale
    | 62 => some balance
    | 67 => some increment
    | 74 => some BaseReward.i48
    | 76 => some divide
    | 79 => some multiply
    | 85 => some destination
    | 90 => some BaseReward.i59
    | 93 => some BaseReward.i62
    | 95 => some (restore k)
    | 99 => some BaseReward.i68
    | _ => none

theorem instrAt_lt {k p disp root n i} (h : instrAt k p disp root n = some i) : n < len k := by
  unfold instrAt at h
  cases k <;> simp only [len,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
    split at h <;> first | omega | (split at h <;> first | omega | contradiction)

end Lantern.Proofs.X86_64.ValidatorReward

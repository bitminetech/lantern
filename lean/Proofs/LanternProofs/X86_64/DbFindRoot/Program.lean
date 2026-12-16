import LanternProofs.X86_64.DbFind
import LanternReference.DbFindRoot
import LanternModels.X86_64.lantern_db_find_rootImage
import LanternProofs.X86_64.ValidatorReward.Witness

namespace Lantern.Proofs.X86_64.DbFindRoot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.DbFindRoot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

abbrev bytes := lantern_db_find_root.bytes0

def linkedBytes (disp : Val) : ByteArray :=
  bytes.extract 0 14 ++ BaseReward.dispBytes disp ++ bytes.extract 18 55

theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 55 := by
  have sz : (BaseReward.dispBytes disp).size = 4 := rfl
  simp only [linkedBytes,ByteArray.size_append,sz]
  decide +kernel

abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 24),4⟩
abbrev i4 : Instr := ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi),4⟩
abbrev i8 : Instr := ⟨.mov .q (.mem {base := some .rsp,disp := 8}) (.reg .rdx),5⟩
abbrev i13 := BaseReward.i13
abbrev i18 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp,disp := 8}),5⟩
abbrev i23 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}),3⟩
abbrev i26 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (-1)),4⟩
abbrev i30 : Instr := ⟨.jcc .e 8,2⟩
abbrev i32 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}),4⟩
abbrev i36 : Instr := ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx,disp := 8}),4⟩
abbrev i40 := i18
abbrev i45 : Instr := ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax),3⟩
abbrev i48 := BaseReward.i62
abbrev i50 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 24),4⟩
abbrev i54 := BaseReward.i68

def instrAt (disp : Val) : Nat → Option Instr
  | 0 => some i0
  | 4 => some i4
  | 8 => some i8
  | 13 => some (i13 disp)
  | 18 => some i18
  | 23 => some i23
  | 26 => some i26
  | 30 => some i30
  | 32 => some i32
  | 36 => some i36
  | 40 => some i40
  | 45 => some i45
  | 48 => some i48
  | 50 => some i50
  | 54 => some i54
  | _ => none

theorem instrAt_lt {disp n i} (h : instrAt disp n = some i) : n < 55 := by
  unfold instrAt at h
  split at h <;> first | omega | contradiction

end Lantern.Proofs.X86_64.DbFindRoot

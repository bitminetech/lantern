import LanternProofs.X86_64.NodeServing
import LanternReference.NodeEntryServing
import LanternModels.X86_64.lantern_node_entry_servingImage
import LanternProofs.X86_64.ValidatorReward.Witness

namespace Lantern.Proofs.X86_64.NodeEntryServing

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.NodeEntryServing
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

abbrev bytes := lantern_node_entry_serving.bytes0

def linkedBytes (disp : Val) : ByteArray :=
  bytes.extract 0 28 ++ BaseReward.dispBytes disp ++ bytes.extract 32 67 ++ BaseReward.dispBytes (disp - 39#64) ++ bytes.extract 71 76

theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 76 := by
  have sz : (BaseReward.dispBytes disp).size = 4 := rfl
  have sz2 : (BaseReward.dispBytes (disp - 39#64)).size = 4 := rfl
  simp only [sz2,linkedBytes,ByteArray.size_append,sz]
  decide +kernel

abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm (40)),4⟩
abbrev i4 : Instr := ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi),4⟩
abbrev i8 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi),5⟩
abbrev i13 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx),5⟩
abbrev i18 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx),5⟩
abbrev i23 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm (72)),4⟩
abbrev i27 (disp : Val) : Instr := ⟨.call (.rel disp),5⟩
abbrev i32 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}),5⟩
abbrev i37 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rcx}),3⟩
abbrev i40 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩
abbrev i43 : Instr := ⟨.jcc .ne 26,2⟩
abbrev i45 : Instr := ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}),4⟩
abbrev i49 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}),5⟩
abbrev i54 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}),5⟩
abbrev i59 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm (216)),7⟩
abbrev i66 (disp : Val) : Instr := ⟨.call (.rel (disp - 39#64)),5⟩
abbrev i71 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm (40)),4⟩
abbrev i75 : Instr := ⟨.ret,1⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0 => some i0
  | 4 => some i4
  | 8 => some i8
  | 13 => some i13
  | 18 => some i18
  | 23 => some i23
  | 27 => some (i27 disp)
  | 32 => some i32
  | 37 => some i37
  | 40 => some i40
  | 43 => some i43
  | 45 => some i45
  | 49 => some i49
  | 54 => some i54
  | 59 => some i59
  | 66 => some (i66 disp)
  | 71 => some i71
  | 75 => some i75
  | _ => none

theorem instrAt_lt {disp n i} (h : instrAt disp n = some i) : n < 76 := by
  unfold instrAt at h
  split at h <;> first | omega | contradiction

end Lantern.Proofs.X86_64.NodeEntryServing

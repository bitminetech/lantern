import LanternProofs.ARM64.RootLookup
import LanternReference.SeenAddBlock
import LanternModels.ARM64.lantern_seen_add_blockImage
import LanternProofs.ARM64.ValidatorReward.Witness

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def linkedArr (b c : BitVec 64) :=
  lantern_seen_add_block.words0.set! 18 (blWord (callImm (b+72#64) c))

def linkedWords (b c : BitVec 64) := (linkedArr b c).toList

theorem callerLinkedArr_size (b c : BitVec 64) : (linkedArr b c).size = 52 := rfl

theorem caller_fetchAt {e : Contract.Env} {c : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c))
    (j : Fin (52)) (mem : Arm64.Memory)
    (hloadM : (Arm64.Program.ofWords e.base (linkedWords e.base c)).CodeLoaded mem)
    (inst : Arm64.Instr)
    (hdec : Arm64.decode ((linkedArr e.base c)[j.val]'(by rw [callerLinkedArr_size]; exact j.isLt)) = some inst) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * j.val)) = some inst := by
  have hlt : j.val < (linkedArr e.base c).size := by rw [callerLinkedArr_size]; exact j.isLt
  rw [hProg, ← hdec]
  exact fetch_word_at e.base (linkedArr e.base c) mem hloadM ⟨j.val, hlt⟩


abbrev i0 : Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-112#64))
abbrev i1 : Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0 false
abbrev i2 : Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 2#5) 0)
abbrev i3 : Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 3#5) 0)
abbrev i4 : Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16)
abbrev i5 : Instr := .stp .W64 (.gpr 2#5) (.gpr 3#5) (.Offset .sp 32)
abbrev i6 : Instr := .ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 0#5) 40)
abbrev i7 : Instr := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 9#5) .LSL 0
abbrev i8 : Instr := .moveWide .W64 .MOVZ (.gpr 11#5) 48 0
abbrev i9 : Instr := .addSubImm .W64 .ADD (.gpr 2#5) .sp 48 false
abbrev i10 : Instr := .stp .W64 (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 2#5) 32)
abbrev i11 : Instr := .str .X64 (.gpr 0#5) (.Offset (.gpr 2#5) 56)
abbrev i12 : Instr := .ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 1#5) 0)
abbrev i13 : Instr := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 2#5) 0)
abbrev i14 : Instr := .ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 1#5) 16)
abbrev i15 : Instr := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset (.gpr 2#5) 16)
abbrev i16 : Instr := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 2#5) .LSL 0
abbrev i17 : Instr := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 48 false
abbrev i19 : Instr := .ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.Offset .sp 96)
abbrev i20 : Instr := .moveWide .W64 .MOVZ (.gpr 11#5) 48 0
abbrev i21 : Instr := .addSubImm .W64 .ADDS .xzr (.gpr 9#5) 1 false
abbrev i22 : Instr := .dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 9#5) (.gpr 11#5) (.gpr 10#5)
abbrev i23 : Instr := .condSelect .W64 .CSEL (.gpr 0#5) .xzr (.gpr 0#5) .EQ
abbrev i24 : Instr := .cbz .W64 true (.gpr 0#5) 80
abbrev i25 : Instr := .ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16)
abbrev i26 : Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 40)
abbrev i27 : Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 0#5) 48)
abbrev i28 : Instr := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 9#5) .LSL 0
abbrev i29 : Instr := .ldr .W64 .X64 false (.gpr 11#5) (.Offset (.gpr 0#5) 96)
abbrev i30 : Instr := .ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 0#5) 40)
abbrev i31 : Instr := .addSubShift .W64 .SUB (.gpr 11#5) (.gpr 11#5) (.gpr 12#5) .LSL 0
abbrev i32 : Instr := .moveWide .W64 .MOVZ (.gpr 12#5) 48 0
abbrev i33 : Instr := .dataProc2 .W64 .UDIV (.gpr 11#5) (.gpr 11#5) (.gpr 12#5)
abbrev i34 : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 10#5) (.gpr 11#5) .LSL 0
abbrev i35 : Instr := .bCond .CS 56
abbrev i36 : Instr := .dataProc3 .W64 .MADD (.gpr 9#5) (.gpr 10#5) (.gpr 12#5) (.gpr 9#5)
abbrev i37 : Instr := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 1 false
abbrev i38 : Instr := .str .X64 (.gpr 10#5) (.Offset (.gpr 0#5) 48)
abbrev i39 : Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 1#5) 0)
abbrev i40 : Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 0)
abbrev i41 : Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 1#5) 16)
abbrev i42 : Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 16)
abbrev i43 : Instr := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 9#5) .LSL 0
abbrev i44 : Instr := .ldp .W64 false (.gpr 2#5) (.gpr 3#5) (.Offset .sp 32)
abbrev i45 : Instr := .stp .W64 (.gpr 2#5) (.gpr 3#5) (.Offset (.gpr 0#5) 32)
abbrev i46 : Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0 0
abbrev i47 : Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 112#64)
abbrev i48 : Instr := .ret (.gpr 30#5)
abbrev i49 : Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 1 0
abbrev i50 : Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 112#64)
abbrev i51 : Instr := .ret (.gpr 30#5)

theorem dec0 (b c : BitVec 64) :
    decode ((linkedArr b c)[0]'(by rw [callerLinkedArr_size];decide)) = some i0 :=
  (show decode lantern_seen_add_block.words0[0] = some i0 from by decide)

theorem dec1 (b c : BitVec 64) :
    decode ((linkedArr b c)[1]'(by rw [callerLinkedArr_size];decide)) = some i1 :=
  (show decode lantern_seen_add_block.words0[1] = some i1 from by decide)

theorem dec2 (b c : BitVec 64) :
    decode ((linkedArr b c)[2]'(by rw [callerLinkedArr_size];decide)) = some i2 :=
  (show decode lantern_seen_add_block.words0[2] = some i2 from by decide)

theorem dec3 (b c : BitVec 64) :
    decode ((linkedArr b c)[3]'(by rw [callerLinkedArr_size];decide)) = some i3 :=
  (show decode lantern_seen_add_block.words0[3] = some i3 from by decide)

theorem dec4 (b c : BitVec 64) :
    decode ((linkedArr b c)[4]'(by rw [callerLinkedArr_size];decide)) = some i4 :=
  (show decode lantern_seen_add_block.words0[4] = some i4 from by decide)

theorem dec5 (b c : BitVec 64) :
    decode ((linkedArr b c)[5]'(by rw [callerLinkedArr_size];decide)) = some i5 :=
  (show decode lantern_seen_add_block.words0[5] = some i5 from by decide)

theorem dec6 (b c : BitVec 64) :
    decode ((linkedArr b c)[6]'(by rw [callerLinkedArr_size];decide)) = some i6 :=
  (show decode lantern_seen_add_block.words0[6] = some i6 from by decide)

theorem dec7 (b c : BitVec 64) :
    decode ((linkedArr b c)[7]'(by rw [callerLinkedArr_size];decide)) = some i7 :=
  (show decode lantern_seen_add_block.words0[7] = some i7 from by decide)

theorem dec8 (b c : BitVec 64) :
    decode ((linkedArr b c)[8]'(by rw [callerLinkedArr_size];decide)) = some i8 :=
  (show decode lantern_seen_add_block.words0[8] = some i8 from by decide)

theorem dec9 (b c : BitVec 64) :
    decode ((linkedArr b c)[9]'(by rw [callerLinkedArr_size];decide)) = some i9 :=
  (show decode lantern_seen_add_block.words0[9] = some i9 from by decide)

theorem dec10 (b c : BitVec 64) :
    decode ((linkedArr b c)[10]'(by rw [callerLinkedArr_size];decide)) = some i10 :=
  (show decode lantern_seen_add_block.words0[10] = some i10 from by decide)

theorem dec11 (b c : BitVec 64) :
    decode ((linkedArr b c)[11]'(by rw [callerLinkedArr_size];decide)) = some i11 :=
  (show decode lantern_seen_add_block.words0[11] = some i11 from by decide)

theorem dec12 (b c : BitVec 64) :
    decode ((linkedArr b c)[12]'(by rw [callerLinkedArr_size];decide)) = some i12 :=
  (show decode lantern_seen_add_block.words0[12] = some i12 from by decide)

theorem dec13 (b c : BitVec 64) :
    decode ((linkedArr b c)[13]'(by rw [callerLinkedArr_size];decide)) = some i13 :=
  (show decode lantern_seen_add_block.words0[13] = some i13 from by decide)

theorem dec14 (b c : BitVec 64) :
    decode ((linkedArr b c)[14]'(by rw [callerLinkedArr_size];decide)) = some i14 :=
  (show decode lantern_seen_add_block.words0[14] = some i14 from by decide)

theorem dec15 (b c : BitVec 64) :
    decode ((linkedArr b c)[15]'(by rw [callerLinkedArr_size];decide)) = some i15 :=
  (show decode lantern_seen_add_block.words0[15] = some i15 from by decide)

theorem dec16 (b c : BitVec 64) :
    decode ((linkedArr b c)[16]'(by rw [callerLinkedArr_size];decide)) = some i16 :=
  (show decode lantern_seen_add_block.words0[16] = some i16 from by decide)

theorem dec17 (b c : BitVec 64) :
    decode ((linkedArr b c)[17]'(by rw [callerLinkedArr_size];decide)) = some i17 :=
  (show decode lantern_seen_add_block.words0[17] = some i17 from by decide)

theorem dec18 (b c : BitVec 64) :
    decode ((linkedArr b c)[18]'(by rw [callerLinkedArr_size];decide)) = some (.bl ((callImm (b+72#64) c).signExtend 64 <<< 2)) :=
  BaseReward.decode_blWord (callImm (b+72#64) c)

theorem dec19 (b c : BitVec 64) :
    decode ((linkedArr b c)[19]'(by rw [callerLinkedArr_size];decide)) = some i19 :=
  (show decode lantern_seen_add_block.words0[19] = some i19 from by decide)

theorem dec20 (b c : BitVec 64) :
    decode ((linkedArr b c)[20]'(by rw [callerLinkedArr_size];decide)) = some i20 :=
  (show decode lantern_seen_add_block.words0[20] = some i20 from by decide)

theorem dec21 (b c : BitVec 64) :
    decode ((linkedArr b c)[21]'(by rw [callerLinkedArr_size];decide)) = some i21 :=
  (show decode lantern_seen_add_block.words0[21] = some i21 from by decide)

theorem dec22 (b c : BitVec 64) :
    decode ((linkedArr b c)[22]'(by rw [callerLinkedArr_size];decide)) = some i22 :=
  (show decode lantern_seen_add_block.words0[22] = some i22 from by decide)

theorem dec23 (b c : BitVec 64) :
    decode ((linkedArr b c)[23]'(by rw [callerLinkedArr_size];decide)) = some i23 :=
  (show decode lantern_seen_add_block.words0[23] = some i23 from by decide)

theorem dec24 (b c : BitVec 64) :
    decode ((linkedArr b c)[24]'(by rw [callerLinkedArr_size];decide)) = some i24 :=
  (show decode lantern_seen_add_block.words0[24] = some i24 from by decide)

theorem dec25 (b c : BitVec 64) :
    decode ((linkedArr b c)[25]'(by rw [callerLinkedArr_size];decide)) = some i25 :=
  (show decode lantern_seen_add_block.words0[25] = some i25 from by decide)

theorem dec26 (b c : BitVec 64) :
    decode ((linkedArr b c)[26]'(by rw [callerLinkedArr_size];decide)) = some i26 :=
  (show decode lantern_seen_add_block.words0[26] = some i26 from by decide)

theorem dec27 (b c : BitVec 64) :
    decode ((linkedArr b c)[27]'(by rw [callerLinkedArr_size];decide)) = some i27 :=
  (show decode lantern_seen_add_block.words0[27] = some i27 from by decide)

theorem dec28 (b c : BitVec 64) :
    decode ((linkedArr b c)[28]'(by rw [callerLinkedArr_size];decide)) = some i28 :=
  (show decode lantern_seen_add_block.words0[28] = some i28 from by decide)

theorem dec29 (b c : BitVec 64) :
    decode ((linkedArr b c)[29]'(by rw [callerLinkedArr_size];decide)) = some i29 :=
  (show decode lantern_seen_add_block.words0[29] = some i29 from by decide)

theorem dec30 (b c : BitVec 64) :
    decode ((linkedArr b c)[30]'(by rw [callerLinkedArr_size];decide)) = some i30 :=
  (show decode lantern_seen_add_block.words0[30] = some i30 from by decide)

theorem dec31 (b c : BitVec 64) :
    decode ((linkedArr b c)[31]'(by rw [callerLinkedArr_size];decide)) = some i31 :=
  (show decode lantern_seen_add_block.words0[31] = some i31 from by decide)

theorem dec32 (b c : BitVec 64) :
    decode ((linkedArr b c)[32]'(by rw [callerLinkedArr_size];decide)) = some i32 :=
  (show decode lantern_seen_add_block.words0[32] = some i32 from by decide)

theorem dec33 (b c : BitVec 64) :
    decode ((linkedArr b c)[33]'(by rw [callerLinkedArr_size];decide)) = some i33 :=
  (show decode lantern_seen_add_block.words0[33] = some i33 from by decide)

theorem dec34 (b c : BitVec 64) :
    decode ((linkedArr b c)[34]'(by rw [callerLinkedArr_size];decide)) = some i34 :=
  (show decode lantern_seen_add_block.words0[34] = some i34 from by decide)

theorem dec35 (b c : BitVec 64) :
    decode ((linkedArr b c)[35]'(by rw [callerLinkedArr_size];decide)) = some i35 :=
  (show decode lantern_seen_add_block.words0[35] = some i35 from by decide)

theorem dec36 (b c : BitVec 64) :
    decode ((linkedArr b c)[36]'(by rw [callerLinkedArr_size];decide)) = some i36 :=
  (show decode lantern_seen_add_block.words0[36] = some i36 from by decide)

theorem dec37 (b c : BitVec 64) :
    decode ((linkedArr b c)[37]'(by rw [callerLinkedArr_size];decide)) = some i37 :=
  (show decode lantern_seen_add_block.words0[37] = some i37 from by decide)

theorem dec38 (b c : BitVec 64) :
    decode ((linkedArr b c)[38]'(by rw [callerLinkedArr_size];decide)) = some i38 :=
  (show decode lantern_seen_add_block.words0[38] = some i38 from by decide)

theorem dec39 (b c : BitVec 64) :
    decode ((linkedArr b c)[39]'(by rw [callerLinkedArr_size];decide)) = some i39 :=
  (show decode lantern_seen_add_block.words0[39] = some i39 from by decide)

theorem dec40 (b c : BitVec 64) :
    decode ((linkedArr b c)[40]'(by rw [callerLinkedArr_size];decide)) = some i40 :=
  (show decode lantern_seen_add_block.words0[40] = some i40 from by decide)

theorem dec41 (b c : BitVec 64) :
    decode ((linkedArr b c)[41]'(by rw [callerLinkedArr_size];decide)) = some i41 :=
  (show decode lantern_seen_add_block.words0[41] = some i41 from by decide)

theorem dec42 (b c : BitVec 64) :
    decode ((linkedArr b c)[42]'(by rw [callerLinkedArr_size];decide)) = some i42 :=
  (show decode lantern_seen_add_block.words0[42] = some i42 from by decide)

theorem dec43 (b c : BitVec 64) :
    decode ((linkedArr b c)[43]'(by rw [callerLinkedArr_size];decide)) = some i43 :=
  (show decode lantern_seen_add_block.words0[43] = some i43 from by decide)

theorem dec44 (b c : BitVec 64) :
    decode ((linkedArr b c)[44]'(by rw [callerLinkedArr_size];decide)) = some i44 :=
  (show decode lantern_seen_add_block.words0[44] = some i44 from by decide)

theorem dec45 (b c : BitVec 64) :
    decode ((linkedArr b c)[45]'(by rw [callerLinkedArr_size];decide)) = some i45 :=
  (show decode lantern_seen_add_block.words0[45] = some i45 from by decide)

theorem dec46 (b c : BitVec 64) :
    decode ((linkedArr b c)[46]'(by rw [callerLinkedArr_size];decide)) = some i46 :=
  (show decode lantern_seen_add_block.words0[46] = some i46 from by decide)

theorem dec47 (b c : BitVec 64) :
    decode ((linkedArr b c)[47]'(by rw [callerLinkedArr_size];decide)) = some i47 :=
  (show decode lantern_seen_add_block.words0[47] = some i47 from by decide)

theorem dec48 (b c : BitVec 64) :
    decode ((linkedArr b c)[48]'(by rw [callerLinkedArr_size];decide)) = some i48 :=
  (show decode lantern_seen_add_block.words0[48] = some i48 from by decide)

theorem dec49 (b c : BitVec 64) :
    decode ((linkedArr b c)[49]'(by rw [callerLinkedArr_size];decide)) = some i49 :=
  (show decode lantern_seen_add_block.words0[49] = some i49 from by decide)

theorem dec50 (b c : BitVec 64) :
    decode ((linkedArr b c)[50]'(by rw [callerLinkedArr_size];decide)) = some i50 :=
  (show decode lantern_seen_add_block.words0[50] = some i50 from by decide)

theorem dec51 (b c : BitVec 64) :
    decode ((linkedArr b c)[51]'(by rw [callerLinkedArr_size];decide)) = some i51 :=
  (show decode lantern_seen_add_block.words0[51] = some i51 from by decide)

end Lantern.Proofs.ARM64.SeenAddBlock

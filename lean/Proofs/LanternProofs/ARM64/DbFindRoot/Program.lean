import LanternProofs.ARM64.DbFind
import LanternReference.DbFindRoot
import LanternModels.ARM64.lantern_db_find_rootImage
import LanternProofs.ARM64.ValidatorReward.Witness

namespace Lantern.Proofs.ARM64.DbFindRoot

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFindRoot Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def linkedArr (b c : BitVec 64) :=
  lantern_db_find_root.words0.set! 4 (blWord (callImm (b+16#64) c))

def linkedWords (b c : BitVec 64) := (linkedArr b c).toList

theorem callerLinkedArr_size (b c : BitVec 64) : (linkedArr b c).size = 14 := rfl

theorem caller_fetchAt {e : Contract.Env} {c : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c))
    (j : Fin (14)) (mem : Arm64.Memory)
    (hloadM : (Arm64.Program.ofWords e.base (linkedWords e.base c)).CodeLoaded mem)
    (inst : Arm64.Instr)
    (hdec : Arm64.decode ((linkedArr e.base c)[j.val]'(by rw [callerLinkedArr_size]; exact j.isLt)) = some inst) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * j.val)) = some inst := by
  have hlt : j.val < (linkedArr e.base c).size := by rw [callerLinkedArr_size]; exact j.isLt
  rw [hProg, ← hdec]
  exact fetch_word_at e.base (linkedArr e.base c) mem hloadM ⟨j.val, hlt⟩


abbrev i0 : Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))
abbrev i1 := BaseReward.i1
abbrev i2 : Instr := .logicalShift .W64 .ORR (.gpr 6#5) .xzr (.gpr 0#5) .LSL 0
abbrev i3 : Instr := .logicalShift .W64 .ORR (.gpr 7#5) .xzr (.gpr 2#5) .LSL 0
abbrev i5 : Instr := .ldr .W64 .X64 false (.gpr 0#5) (.Offset (.gpr 7#5) 0)
abbrev i6 : Instr := .addSubImm .W64 .ADDS .xzr (.gpr 0#5) 1 false
abbrev i7 : Instr := .bCond .EQ 12
abbrev i8 : Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 6#5) 8)
abbrev i9 : Instr := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 9#5) .LSL 0
abbrev i10 : Instr := .str .X64 (.gpr 0#5) (.Offset (.gpr 7#5) 0)
abbrev i11 : Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0 0
abbrev i12 : Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64)
abbrev i13 := BaseReward.i18

theorem dec0 (b c : BitVec 64) :
    decode ((linkedArr b c)[0]'(by rw [callerLinkedArr_size];decide)) = some i0 :=
  (show decode lantern_db_find_root.words0[0] = some i0 from by decide)

theorem dec1 (b c : BitVec 64) :
    decode ((linkedArr b c)[1]'(by rw [callerLinkedArr_size];decide)) = some i1 :=
  (show decode lantern_db_find_root.words0[1] = some i1 from by decide)

theorem dec2 (b c : BitVec 64) :
    decode ((linkedArr b c)[2]'(by rw [callerLinkedArr_size];decide)) = some i2 :=
  (show decode lantern_db_find_root.words0[2] = some i2 from by decide)

theorem dec3 (b c : BitVec 64) :
    decode ((linkedArr b c)[3]'(by rw [callerLinkedArr_size];decide)) = some i3 :=
  (show decode lantern_db_find_root.words0[3] = some i3 from by decide)

theorem dec4 (b c : BitVec 64) :
    decode ((linkedArr b c)[4]'(by rw [callerLinkedArr_size];decide)) = some (.bl ((callImm (b+16#64) c).signExtend 64 <<< 2)) :=
  BaseReward.decode_blWord (callImm (b+16#64) c)

theorem dec5 (b c : BitVec 64) :
    decode ((linkedArr b c)[5]'(by rw [callerLinkedArr_size];decide)) = some i5 :=
  (show decode lantern_db_find_root.words0[5] = some i5 from by decide)

theorem dec6 (b c : BitVec 64) :
    decode ((linkedArr b c)[6]'(by rw [callerLinkedArr_size];decide)) = some i6 :=
  (show decode lantern_db_find_root.words0[6] = some i6 from by decide)

theorem dec7 (b c : BitVec 64) :
    decode ((linkedArr b c)[7]'(by rw [callerLinkedArr_size];decide)) = some i7 :=
  (show decode lantern_db_find_root.words0[7] = some i7 from by decide)

theorem dec8 (b c : BitVec 64) :
    decode ((linkedArr b c)[8]'(by rw [callerLinkedArr_size];decide)) = some i8 :=
  (show decode lantern_db_find_root.words0[8] = some i8 from by decide)

theorem dec9 (b c : BitVec 64) :
    decode ((linkedArr b c)[9]'(by rw [callerLinkedArr_size];decide)) = some i9 :=
  (show decode lantern_db_find_root.words0[9] = some i9 from by decide)

theorem dec10 (b c : BitVec 64) :
    decode ((linkedArr b c)[10]'(by rw [callerLinkedArr_size];decide)) = some i10 :=
  (show decode lantern_db_find_root.words0[10] = some i10 from by decide)

theorem dec11 (b c : BitVec 64) :
    decode ((linkedArr b c)[11]'(by rw [callerLinkedArr_size];decide)) = some i11 :=
  (show decode lantern_db_find_root.words0[11] = some i11 from by decide)

theorem dec12 (b c : BitVec 64) :
    decode ((linkedArr b c)[12]'(by rw [callerLinkedArr_size];decide)) = some i12 :=
  (show decode lantern_db_find_root.words0[12] = some i12 from by decide)

theorem dec13 (b c : BitVec 64) :
    decode ((linkedArr b c)[13]'(by rw [callerLinkedArr_size];decide)) = some i13 :=
  (show decode lantern_db_find_root.words0[13] = some i13 from by decide)

end Lantern.Proofs.ARM64.DbFindRoot

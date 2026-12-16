import LanternProofs.ARM64.NodeServing
import LanternReference.NodeEntryServing
import LanternModels.ARM64.lantern_node_entry_servingImage
import LanternProofs.ARM64.ValidatorReward.Witness

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def linkedArr (b c : BitVec 64) :=
  (lantern_node_entry_serving.words0.set! 7 (blWord (callImm (b+28#64) c))).set! 15 (blWord (callImm (b+60#64) c))

def linkedWords (b c : BitVec 64) := (linkedArr b c).toList

theorem callerLinkedArr_size (b c : BitVec 64) : (linkedArr b c).size = 18 := rfl

theorem caller_fetchAt {e : Contract.Env} {c : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords e.base c))
    (j : Fin (18)) (mem : Arm64.Memory)
    (hloadM : (Arm64.Program.ofWords e.base (linkedWords e.base c)).CodeLoaded mem)
    (inst : Arm64.Instr)
    (hdec : Arm64.decode ((linkedArr e.base c)[j.val]'(by rw [callerLinkedArr_size]; exact j.isLt)) = some inst) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * j.val)) = some inst := by
  have hlt : j.val < (linkedArr e.base c).size := by rw [callerLinkedArr_size]; exact j.isLt
  rw [hProg, ← hdec]
  exact fetch_word_at e.base (linkedArr e.base c) mem hloadM ⟨j.val, hlt⟩


abbrev i0 : Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-48#64))
abbrev i1 : Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0 false
abbrev i2 : Instr := .str .X64 (.gpr 0#5) (.Offset .sp 16)
abbrev i3 : Instr := .str .X64 (.gpr 1#5) (.Offset .sp 24)
abbrev i4 : Instr := .str .X64 (.gpr 2#5) (.Offset .sp 32)
abbrev i5 : Instr := .str .X64 (.gpr 3#5) (.Offset .sp 40)
abbrev i6 : Instr := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 72 false
abbrev i8 : Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset .sp 40)
abbrev i9 : Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 3#5) 0)
abbrev i10 : Instr := .cbz .W64 true (.gpr 9#5) 24
abbrev i11 : Instr := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 16)
abbrev i12 : Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 24)
abbrev i13 : Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset .sp 32)
abbrev i14 : Instr := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 216 false
abbrev i16 : Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 48#64)
abbrev i17 : Instr := .ret (.gpr 30#5)

theorem dec0 (b c : BitVec 64) :
    decode ((linkedArr b c)[0]'(by rw [callerLinkedArr_size];decide)) = some i0 :=
  (show decode lantern_node_entry_serving.words0[0] = some i0 from by decide)

theorem dec1 (b c : BitVec 64) :
    decode ((linkedArr b c)[1]'(by rw [callerLinkedArr_size];decide)) = some i1 :=
  (show decode lantern_node_entry_serving.words0[1] = some i1 from by decide)

theorem dec2 (b c : BitVec 64) :
    decode ((linkedArr b c)[2]'(by rw [callerLinkedArr_size];decide)) = some i2 :=
  (show decode lantern_node_entry_serving.words0[2] = some i2 from by decide)

theorem dec3 (b c : BitVec 64) :
    decode ((linkedArr b c)[3]'(by rw [callerLinkedArr_size];decide)) = some i3 :=
  (show decode lantern_node_entry_serving.words0[3] = some i3 from by decide)

theorem dec4 (b c : BitVec 64) :
    decode ((linkedArr b c)[4]'(by rw [callerLinkedArr_size];decide)) = some i4 :=
  (show decode lantern_node_entry_serving.words0[4] = some i4 from by decide)

theorem dec5 (b c : BitVec 64) :
    decode ((linkedArr b c)[5]'(by rw [callerLinkedArr_size];decide)) = some i5 :=
  (show decode lantern_node_entry_serving.words0[5] = some i5 from by decide)

theorem dec6 (b c : BitVec 64) :
    decode ((linkedArr b c)[6]'(by rw [callerLinkedArr_size];decide)) = some i6 :=
  (show decode lantern_node_entry_serving.words0[6] = some i6 from by decide)

theorem dec7 (b c : BitVec 64) :
    decode ((linkedArr b c)[7]'(by rw [callerLinkedArr_size];decide)) = some (.bl ((callImm (b+28#64) c).signExtend 64 <<< 2)) :=
  BaseReward.decode_blWord (callImm (b+28#64) c)

theorem dec8 (b c : BitVec 64) :
    decode ((linkedArr b c)[8]'(by rw [callerLinkedArr_size];decide)) = some i8 :=
  (show decode lantern_node_entry_serving.words0[8] = some i8 from by decide)

theorem dec9 (b c : BitVec 64) :
    decode ((linkedArr b c)[9]'(by rw [callerLinkedArr_size];decide)) = some i9 :=
  (show decode lantern_node_entry_serving.words0[9] = some i9 from by decide)

theorem dec10 (b c : BitVec 64) :
    decode ((linkedArr b c)[10]'(by rw [callerLinkedArr_size];decide)) = some i10 :=
  (show decode lantern_node_entry_serving.words0[10] = some i10 from by decide)

theorem dec11 (b c : BitVec 64) :
    decode ((linkedArr b c)[11]'(by rw [callerLinkedArr_size];decide)) = some i11 :=
  (show decode lantern_node_entry_serving.words0[11] = some i11 from by decide)

theorem dec12 (b c : BitVec 64) :
    decode ((linkedArr b c)[12]'(by rw [callerLinkedArr_size];decide)) = some i12 :=
  (show decode lantern_node_entry_serving.words0[12] = some i12 from by decide)

theorem dec13 (b c : BitVec 64) :
    decode ((linkedArr b c)[13]'(by rw [callerLinkedArr_size];decide)) = some i13 :=
  (show decode lantern_node_entry_serving.words0[13] = some i13 from by decide)

theorem dec14 (b c : BitVec 64) :
    decode ((linkedArr b c)[14]'(by rw [callerLinkedArr_size];decide)) = some i14 :=
  (show decode lantern_node_entry_serving.words0[14] = some i14 from by decide)

theorem dec15 (b c : BitVec 64) :
    decode ((linkedArr b c)[15]'(by rw [callerLinkedArr_size];decide)) = some (.bl ((callImm (b+60#64) c).signExtend 64 <<< 2)) :=
  BaseReward.decode_blWord (callImm (b+60#64) c)

theorem dec16 (b c : BitVec 64) :
    decode ((linkedArr b c)[16]'(by rw [callerLinkedArr_size];decide)) = some i16 :=
  (show decode lantern_node_entry_serving.words0[16] = some i16 from by decide)

theorem dec17 (b c : BitVec 64) :
    decode ((linkedArr b c)[17]'(by rw [callerLinkedArr_size];decide)) = some i17 :=
  (show decode lantern_node_entry_serving.words0[17] = some i17 from by decide)

end Lantern.Proofs.ARM64.NodeEntryServing

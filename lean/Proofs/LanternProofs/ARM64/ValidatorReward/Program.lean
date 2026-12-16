import LanternReference.ValidatorRewardCall
import LanternModels.ARM64.lantern_get_base_rewardImage
import LanternProofs.ARM64.BaseReward.Witness

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

open BaseReward (decode_blWord)

def words : Bool → Preset → Array (BitVec 32)
  | true, .mainnet => lantern_get_base_reward.words0
  | false, .mainnet => lantern_get_base_reward.words1
  | true, .minimal => lantern_get_base_reward.words2
  | false, .minimal => lantern_get_base_reward.words3

def count (k : Bool) (p : Preset) := (if k then 32 else 29) - if p = .minimal then 4 else 0

def linkedArr (k : Bool) (p : Preset) (b c r : BitVec 64) :=
  let x := (words k p).set! 6 (blWord (callImm (b+24#64) c))
  if k then x.set! 10 (blWord (callImm (b+40#64) r)) else x

def linkedWords (k : Bool) (p : Preset) (b c r : BitVec 64) := (linkedArr k p b c r).toList

theorem callerLinkedArr_size (k : Bool) (p : Preset) (b c r : BitVec 64) :
    (linkedArr k p b c r).size = count k p := by cases k <;> cases p <;> rfl

theorem caller_fetchAt {e : Contract.Env} {k p} {c r : BitVec 64}
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords k p e.base c r))
    (j : Fin (count k p)) (mem : Arm64.Memory)
    (hloadM : (Arm64.Program.ofWords e.base (linkedWords k p e.base c r)).CodeLoaded mem)
    (inst : Arm64.Instr)
    (hdec : Arm64.decode ((linkedArr k p e.base c r)[j.val]'(by rw [callerLinkedArr_size]; exact j.isLt)) = some inst) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * j.val)) = some inst := by
  have hlt : j.val < (linkedArr k p e.base c r).size := by rw [callerLinkedArr_size]; exact j.isLt
  rw [hProg, ← hdec]
  exact fetch_word_at e.base (linkedArr k p e.base c r) mem hloadM ⟨j.val, hlt⟩

def depth (k : Bool) : BitVec 64 := if k then 64 else 48

abbrev i0 (k : Bool) : Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-(depth k)))
abbrev i1 := BaseReward.i1
abbrev i2 : Instr := .stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp 16#64)
abbrev i3 : Instr := .str .X64 (.gpr 3#5) (.Offset .sp 32#64)
abbrev i4 : Instr := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 2#5) .LSL 0
abbrev i5 : Instr := .addSubImm .W64 .ADD (.gpr 2#5) .sp 40#12 false
abbrev i7 (k : Bool) (p : Preset) : Instr := .cbz .W64 true (.gpr 0#5) (addr (4 * (count k p - 9)))
abbrev i8 : Instr := .addSubImm .W64 .ADD (.gpr 0#5) .sp 40#12 false
abbrev i9 : Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 48#12 false

theorem dec0 (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[0]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (i0 k) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[0] = some (i0 false) from by decide)
  · exact (show decode lantern_get_base_reward.words3[0] = some (i0 false) from by decide)
  · exact (show decode lantern_get_base_reward.words0[0] = some (i0 true) from by decide)
  · exact (show decode lantern_get_base_reward.words2[0] = some (i0 true) from by decide)

theorem dec1 (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[1]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (i1) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[1] = some (i1) from by decide)
  · exact (show decode lantern_get_base_reward.words3[1] = some (i1) from by decide)
  · exact (show decode lantern_get_base_reward.words0[1] = some (i1) from by decide)
  · exact (show decode lantern_get_base_reward.words2[1] = some (i1) from by decide)

theorem dec2 (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[2]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (i2) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[2] = some (i2) from by decide)
  · exact (show decode lantern_get_base_reward.words3[2] = some (i2) from by decide)
  · exact (show decode lantern_get_base_reward.words0[2] = some (i2) from by decide)
  · exact (show decode lantern_get_base_reward.words2[2] = some (i2) from by decide)

theorem dec3 (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[3]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (i3) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[3] = some (i3) from by decide)
  · exact (show decode lantern_get_base_reward.words3[3] = some (i3) from by decide)
  · exact (show decode lantern_get_base_reward.words0[3] = some (i3) from by decide)
  · exact (show decode lantern_get_base_reward.words2[3] = some (i3) from by decide)

theorem dec4 (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[4]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (i4) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[4] = some (i4) from by decide)
  · exact (show decode lantern_get_base_reward.words3[4] = some (i4) from by decide)
  · exact (show decode lantern_get_base_reward.words0[4] = some (i4) from by decide)
  · exact (show decode lantern_get_base_reward.words2[4] = some (i4) from by decide)

theorem dec5 (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[5]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (i5) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[5] = some (i5) from by decide)
  · exact (show decode lantern_get_base_reward.words3[5] = some (i5) from by decide)
  · exact (show decode lantern_get_base_reward.words0[5] = some (i5) from by decide)
  · exact (show decode lantern_get_base_reward.words2[5] = some (i5) from by decide)

theorem dec6 (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[6]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (.bl ((callImm (b+24#64) c).signExtend 64 <<< 2)) := by
  cases k <;> cases p
  · exact decode_blWord (callImm (b+24#64) c)
  · exact decode_blWord (callImm (b+24#64) c)
  · exact decode_blWord (callImm (b+24#64) c)
  · exact decode_blWord (callImm (b+24#64) c)

theorem dec7 (k : Bool) (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr k p b c r)[7]'(by rw [callerLinkedArr_size];cases k <;> cases p <;> decide)) =
      some (i7 k p) := by
  cases k <;> cases p
  · exact (show decode lantern_get_base_reward.words1[7] = some (i7 false .mainnet) from by decide)
  · exact (show decode lantern_get_base_reward.words3[7] = some (i7 false .minimal) from by decide)
  · exact (show decode lantern_get_base_reward.words0[7] = some (i7 true .mainnet) from by decide)
  · exact (show decode lantern_get_base_reward.words2[7] = some (i7 true .minimal) from by decide)

theorem dec8 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr true p b c r)[8]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (i8) := by
  cases p
  · exact (show decode lantern_get_base_reward.words0[8] = some (i8) from by decide)
  · exact (show decode lantern_get_base_reward.words2[8] = some (i8) from by decide)

theorem dec9 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr true p b c r)[9]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (i9) := by
  cases p
  · exact (show decode lantern_get_base_reward.words0[9] = some (i9) from by decide)
  · exact (show decode lantern_get_base_reward.words2[9] = some (i9) from by decide)

theorem dec10 (p : Preset) (b c r : BitVec 64) :
    decode ((linkedArr true p b c r)[10]'(by rw [callerLinkedArr_size];cases p <;> decide)) =
      some (.bl ((callImm (b+40#64) r).signExtend 64 <<< 2)) := by
  cases p
  · exact decode_blWord (callImm (b+40#64) r)
  · exact decode_blWord (callImm (b+40#64) r)

end Lantern.Proofs.ARM64.ValidatorReward

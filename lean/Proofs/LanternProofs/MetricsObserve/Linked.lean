import LanternReference.MetricsObserve

/-! The address calculations used by the three linked images. The artifact
binder supplies the actual instruction operands and table bytes. -/

namespace Lantern.Proofs.MetricsObserve.Linked

open Lantern.Reference Lantern.Reference.MetricsObserve

def x86Address (next : Address) (displacement : BitVec 32) : Address :=
  next + displacement.signExtend 64

def armAddress (pc : Address) (adrp add : BitVec 32) : Address :=
  let page := (pc >>> 12) <<< 12
  let pages := (adrp.extractLsb' 5 19) ++ (adrp.extractLsb' 29 2)
  let disp := pages.signExtend 64 <<< 12
  page + disp + (add.extractLsb' 10 12).zeroExtend 64

def rvAddress (pc : Address) (auipc addi : BitVec 32) : Address :=
  let high := ((auipc.extractLsb' 12 20) ++ (0 : BitVec 12)).signExtend 64
  let low := (addi.extractLsb' 20 12).signExtend 64
  pc + high + low

def armCall (pc : Address) (bl : BitVec 32) : Address :=
  pc + ((bl.extractLsb' 0 26).signExtend 64 <<< 2)

def rvCall (pc : Address) (auipc jalr : BitVec 32) : Address :=
  (rvAddress pc auipc jalr >>> 1) <<< 1

theorem rvAddress_bias (pc bias : Address) (auipc addi : BitVec 32) :
    rvAddress (pc + bias) auipc addi = rvAddress pc auipc addi + bias := by
  unfold rvAddress
  bv_omega

def tableMemory (data : ByteArray) : Memory := fun p => data[p.toNat]!.toBitVec

/-- The finite entry index lets the kernel check a receipt for the complete
concrete linked tables without using native evaluation. -/
def BindsBoundSet (data : ByteArray) (b : BoundSet) : Prop :=
  let m := tableMemory data
  let d := 16 * b.selector
  u32At m d = b.count ∧ u32At m (d + 4) = 0 ∧ u32At m (d + 8) = b.first ∧
    ∀ i : Fin b.count, u64At m (descriptorBytes + 16 * (b.first + i.val)) = b.limits[i.val]'(by exact i.isLt)

instance (data : ByteArray) (b : BoundSet) : Decidable (BindsBoundSet data b) := by
  unfold BindsBoundSet
  dsimp only
  infer_instance

def BindsTables (data : ByteArray) : Prop :=
  data.size = descriptorBytes + limitsBytes ∧ BindsBoundSet data .default ∧
    BindsBoundSet data .kzg ∧ BindsBoundSet data .delay ∧ BindsBoundSet data .work

instance (data : ByteArray) : Decidable (BindsTables data) := by
  unfold BindsTables
  infer_instance

end Lantern.Proofs.MetricsObserve.Linked

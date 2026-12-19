import LanternProofs.ARM64.UpgradeSize.Byte

namespace Lantern.ARM64.UpgradeSize

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.UpgradeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

def charge (e : Env) (m : Lantern.Reference.Memory) (a : Args) (pos i n : Nat) (s : State) : Prop :=
    Ready e m a (if a.other = 0 then 63 else 53) s ∧
    get s 2 = addr a.size ∧
    get s 4 = addr pos ∧
    get s 7 = addr (a.item i) ∧
    get s 6 = addr n ∧
    (a.other ≠ 0 → get s 5 = addr (a.pay i)) ∧
    (a.other ≠ 0 → get s 8 = addr a.threshold) ∧
    s.mem.read8 = m

def inspected (e : Env) (m : Lantern.Reference.Memory) (a : Args) (pos i n : Nat) (s : State) :=
  if a.queued i then charge e m a pos i n s else (backend e m a).advanceAt pos i n s

theorem boundedCount (he : Entry m a) {i n : Nat} (h : i+(n+1) = a.count) :
    n+1 < cap := by
  have ne : a.field ≠ 0 := by intro eq;have := he.source.empty eq;omega
  have q : a.count < cap := he.source.length ne ▸ SaturatingSub.u64At_lt m _
  omega

theorem actBound (he : Entry m a) {i : Nat} (hz : a.other ≠ 0) (lt : i < a.count) :
    (a.record i).activation < cap :=
  he.source.activation hz i lt ▸ SaturatingSub.u64At_lt m _

theorem amountBound (he : Entry m a) {i : Nat} (hz : a.other ≠ 0) (lt : i < a.count) :
    (a.record i).balance < cap :=
  he.source.balance hz i lt ▸ SaturatingSub.u64At_lt m _

theorem thresholdBound (a : Args) : a.threshold < cap := by
  unfold Args.threshold
  split
  · exact UInt64.toNat_lt _
  · decide

theorem activeEq (x : Nat) (lt : x < cap) :
    addr x = 18446744073709551615 ↔ x = 18446744073709551615 := by
  constructor
  · intro h;have := addrNat lt;rw [h] at this;exact this.symm
  · intro h;rw [h];rfl

theorem byteNe (x v : BitVec 8) :
    x.zeroExtend 64 ≠ v.zeroExtend 64 ↔ x ≠ v := by
  constructor
  · intro h e;exact h (congrArg _ e)
  · intro h eq;apply h
    have := congrArg (fun s : BitVec 64 => s.setWidth 8) eq
    simpa [BitVec.zeroExtend] using this

theorem subNeWord (x y : BitVec 64) : x-y ≠ 0 ↔ x ≠ y := by bv_omega

end Lantern.ARM64.UpgradeSize

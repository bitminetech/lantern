import LanternProofs.ARM64.lantern_node_size.Products

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

structure CountedSite (f : Field) (start stride : Nat) : Prop where
  read : instrs[start]! = load 10 (addr f.offset)
  imm : instrs[start + 1]! = movZ 11 (BitVec.ofNat 16 stride)
  mulHigh : instrs[start + 2]! = multiplyHigh 13 10 11
  mulGuard : instrs[start + 3]! = zeroBranch true 13 (addr (failureOffset - 4 * (start + 3)))
  mulLow : instrs[start + 4]! = multiply 10 10 11
  sum : instrs[start + 5]! = adds 12 12 10 0
  sumGuard : instrs[start + 6]! = .bCond .CS (addr (failureOffset - 4 * (start + 6)))
  strideFit : stride < 2^16
  bound : start + 6 < 134

def countPath (start : Nat) : List Nat := [4 * start, 4 * (start + 1)]
def mulPath (start : Nat) : List Nat := productPrefix (start + 2)
def endPath (start : Nat) : List Nat := [4 * (start + 4)] ++ sumPrefix (start + 5)

theorem counted {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : entry m a) {start stride : Nat} {f : Field} {path : List Nat}
    (chunk : CountedSite f start stride) (p : Point e a (4 * start) path)
    (total : Nat) (ht : total < 2^64) (hreg : value p.state 12 = addr total) :
    let count := n (decodeRoom m a.room) f
    let shortPath := (path ++ countPath start) ++ mulPath start
    let full := shortPath ++ endPath start
    if count * stride < 2^64 then
      if total + count * stride < 2^64 then
        ∃ q : Point e a (4 * (start + 6) + 4) full, value q.state 12 = addr (total + count * stride)
      else Nonempty (Point e a failureOffset full)
    else Nonempty (Point e a failureOffset shortPath) := by
  let count := n (decodeRoom m a.room) f
  have hc : count < 2^64 := (decodeRoom m a.room f).toNat_lt
  have hb := chunk.bound
  have hs : stride < 2^64 := by have := chunk.strideFit; omega
  let q := loadAt he ha (i := ⟨start, by omega⟩) p 10 f (by decide) chunk.read
  let w := (BitVec.ofNat 16 stride).zeroExtend 64
  have hw : w = addr stride := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (BitVec.ofNat 16 stride)).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt chunk.strideFit, addr_exact hs]
  let r0 := assign ha (i := ⟨start + 1, by omega⟩) q 11 w (by decide) chunk.imm rfl rfl rfl
    (moveStep e.prog q.state 11 (BitVec.ofNat 16 stride))
  let r : Point e a (4 * (start + 2)) (path ++ countPath start) :=
    ⟨r0.state, by simpa only [countPath, List.append_assoc, List.singleton_append] using r0.seg,
      r0.frame, r0.atPC⟩
  have hr10 : value r.state 10 = addr count := by
    change value (put q.state 11 w).advancePC 10 = _
    rw [value_advancePC, value_put_ne _ _ _ (by decide : 11 < 32) (by decide : 10 < 32)
      (by decide : 10 ≠ 11)]
    change value (put p.state 10 (addr count)).advancePC 10 = _
    rw [value_advancePC, value_put_same _ _ (by decide : 10 < 31)]
  have hr11 : value r.state 11 = addr stride := by
    change value (put q.state 11 w).advancePC 11 = _
    rw [value_advancePC, value_put_same _ _ (by decide : 11 < 31), hw]
  have hr12 : value r.state 12 = addr total := by
    change value (put q.state 11 w).advancePC 12 = _
    rw [value_advancePC, value_put_ne _ _ _ (by decide : 11 < 32) (by decide : 12 < 32)
      (by decide : 12 ≠ 11)]
    change value (put p.state 10 (addr count)).advancePC 12 = _
    rw [value_advancePC, value_put_ne _ _ _ (by decide : 10 < 32) (by decide : 12 < 32)
      (by decide : 12 ≠ 10)]
    exact hreg
  have checkMul := checkedMul ha (i := start + 2) r 10 11 10 count stride (by omega)
    (by change 4 * (start + 2 + 1) ≤ 536; omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc hs hr10 hr11 chunk.mulHigh chunk.mulGuard chunk.mulLow
  dsimp only
  split
  · rename_i passMul
    rw [ite_eq_left passMul] at checkMul
    obtain ⟨s, amount, totalSame⟩ := checkMul
    have checkAdd := checkedAdd ha (i := start + 5) s 10 total (count * stride) (by omega)
      (by change 4 * (start + 5 + 1) ≤ 536; omega) ht passMul
      ((totalSame (by decide)).trans hr12) amount chunk.sum chunk.sumGuard
    have traceEq :
        (((path ++ countPath start) ++ productPrefix (start + 2)) ++ [4 * (start + 4)]) ++ sumPrefix (start + 5) =
          ((path ++ countPath start) ++ mulPath start) ++ endPath start := List.append_assoc _ _ _
    rw [traceEq] at checkAdd
    exact checkAdd
  · rename_i bad
    rwa [ite_eq_right bad] at checkMul

theorem blocksSite : CountedSite .blocks 20 248 := by constructor <;> decide
theorem checkpointsSite : CountedSite .checkpoints 27 48 := by constructor <;> decide
theorem powBlocksSite : CountedSite .powBlocks 34 96 := by constructor <;> decide
theorem peersSite : CountedSite .peers 41 240 := by constructor <;> decide
theorem messagesSite : CountedSite .messages 48 96 := by constructor <;> decide
theorem blobsSite : CountedSite .blobs 55 72 := by constructor <;> decide
theorem apiStreamsSite : CountedSite .apiStreams 62 720 := by constructor <;> decide
theorem poolSite : CountedSite .pool 69 96 := by constructor <;> decide
theorem proposersSite : CountedSite .proposers 76 136 := by constructor <;> decide
theorem eth1BlocksSite : CountedSite .eth1Blocks 83 88 := by constructor <;> decide
theorem eth1DepositsSite : CountedSite .eth1Deposits 90 280 := by constructor <;> decide
theorem dbSlotsSite : CountedSite .dbSlots 119 104 := by constructor <;> decide

end Lantern.Proofs.ARM64.lantern_node_size

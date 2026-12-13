import LanternProofs.ARM64.lantern_node_size.Counted

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure WidthSite (raw : Field) (start : Nat) : Prop where
  read : instrs[start]! = load 9 (addr raw.offset)
  shift : instrs[start + 1]! = lsr 10 9 32
  guard : instrs[start + 2]! = zeroBranch true 10 (addr (failureOffset - 4 * (start + 2)))
  fits : start + 2 < 134

def widthPath (start : Nat) : List Nat := [4 * start, 4 * (start + 1), 4 * (start + 2)]

theorem checkedWidth {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : entry m a) {start : Nat} {raw : Field} {path : List Nat}
    (chunk : WidthSite raw start) (p : Point e a (4 * start) path) :
    let room := n (decodeRoom m a.room) raw
    if room < rawBytesLimit then
      ∃ q : Point e a (4 * (start + 2) + 4) (path ++ widthPath start),
        value q.state 9 = addr room ∧ value q.state 12 = value p.state 12
    else Nonempty (Point e a failureOffset (path ++ widthPath start)) := by
  let room := n (decodeRoom m a.room) raw
  have hw : room < 2^64 := (decodeRoom m a.room raw).toNat_lt
  have hb := chunk.fits
  let q := loadAt he ha (i := ⟨start, by omega⟩) p 9 raw (by decide) chunk.read
  let out := value q.state 9 >>> (32 : Nat)
  let s := assign ha (i := ⟨start + 1, by omega⟩) q 10 out (by decide) chunk.shift rfl rfl rfl
    (lsrStep e.prog q.state 10 9 32 (by decide))
  have hsource : value q.state 9 = addr room := by
    change value (put p.state 9 (addr room)).advancePC 9 = _
    rw [value_advancePC, value_put_same _ _ (by decide : 9 < 31)]
  have hshift : value s.state 10 = addr room >>> (32 : Nat) := by
    change value (put q.state 10 out).advancePC 10 = _
    rw [value_advancePC, value_put_same _ _ (by decide : 10 < 31)]
    exact congrArg (fun x : BitVec 64 => x >>> (32 : Nat)) hsource
  have hz : value s.state 10 = 0#64 ↔ room < rawBytesLimit := hshift ▸ widthCheck hw
  have hd : 4 * (start + 2) ≤ failureOffset := by change 4 * (start + 2) ≤ 536; omega
  dsimp only
  split
  · rename_i good
    have pass : ((value s.state 10 == 0#64) != true) = false := by
      rw [hz.mpr good]
      rfl
    let r := checkZero ha (i := ⟨start + 2, by omega⟩) s 10 true false hd pass chunk.guard
    refine ⟨⟨r.state, ?_, r.frame, r.atPC⟩, ?_, ?_⟩
    · simpa only [widthPath, List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using r.seg
    · change value ((put q.state 10 out).advancePC.setPC _) 9 = _
      simp only [value_setPC, value_advancePC,
        value_put_ne _ _ _ (by decide : 10 < 32) (by decide : 9 < 32) (by decide : 9 ≠ 10)]
      exact hsource
    · change value ((put q.state 10 out).advancePC.setPC _) 12 = _
      simp only [value_setPC, value_advancePC,
        value_put_ne _ _ _ (by decide : 10 < 32) (by decide : 12 < 32) (by decide : 12 ≠ 10)]
      change value (put p.state 9 (addr room)).advancePC 12 = _
      simp only [value_advancePC,
        value_put_ne _ _ _ (by decide : 9 < 32) (by decide : 12 < 32) (by decide : 12 ≠ 9)]
  · rename_i bad
    have fail : ((value s.state 10 == 0#64) != true) = true := by
      have nz : value s.state 10 ≠ 0#64 := fun h => bad (hz.mp h)
      simp [nz]
    let r := checkZero ha (i := ⟨start + 2, by omega⟩) s 10 true true hd fail chunk.guard
    refine ⟨⟨r.state, ?_, r.frame, r.atPC⟩⟩
    simpa only [widthPath, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using r.seg

theorem requestSite : WidthSite .requestBytes 0 := by constructor <;> decide
theorem responseSite : WidthSite .responseBytes 9 := by constructor <;> decide

structure VariableSite (count : Field) (start extra dst : Nat) : Prop where
  add : instrs[start]! = .addSubImm .W64 .ADD (r 9) (r 9) (BitVec.ofNat 12 extra) false
  mask : instrs[start + 1]! = mask 9 9
  read : instrs[start + 2]! = load 10 (addr count.offset)
  upper : instrs[start + 3]! = multiplyHigh 13 10 9
  check : instrs[start + 4]! = zeroBranch true 13 (addr (failureOffset - 4 * (start + 4)))
  lower : instrs[start + 5]! = multiply dst 10 9
  extraFits : 7 ≤ extra ∧ extra ≤ 95
  dest : dst = 12 ∨ dst = 10
  fits : start + 5 < 134

def variablePrefix (start : Nat) : List Nat :=
  [4 * start, 4 * (start + 1), 4 * (start + 2)] ++ productPrefix (start + 3)

theorem checkedVariable {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : entry m a) {start extra dst : Nat} {count : Field} {path : List Nat}
    (chunk : VariableSite count start extra dst) (p : Point e a (4 * start) path)
    (raw : Nat) (hw : raw < rawBytesLimit) (hv : value p.state 9 = addr raw) :
    let amount := n (decodeRoom m a.room) count * roundUp8 (raw + (extra - 7))
    if amount < 2^64 then
      ∃ q : Point e a (4 * (start + 5) + 4) ((path ++ variablePrefix start) ++ [4 * (start + 5)]),
        value q.state dst = addr amount ∧ (dst ≠ 12 → value q.state 12 = value p.state 12)
    else Nonempty (Point e a failureOffset (path ++ variablePrefix start)) := by
  let src := n (decodeRoom m a.room) count
  have hs : src < 2^64 := (decodeRoom m a.room count).toNat_lt
  let width := roundUp8 (raw + (extra - 7))
  have hb := chunk.fits
  obtain ⟨e0,e1⟩ := chunk.extraFits
  have wide : raw + (extra - 7) + 7 < 2^64 := by change raw < 2^32 at hw; omega
  have hwfit : width < 2^64 := (rounded_fits _).2 wide
  have hdst : 2 ≤ dst ∧ dst < 18 := by rcases chunk.dest with rfl | rfl <;> decide
  let x := value p.state 9 + (BitVec.ofNat 12 extra).zeroExtend 64
  let q := assign ha (i := ⟨start, by omega⟩) p 9 x (by decide) chunk.add rfl rfl rfl
    (addImmStep e.prog p.state 9 9 (BitVec.ofNat 12 extra))
  let y := value q.state 9 &&& -8#64
  let v := assign ha (i := ⟨start + 1, by omega⟩) q 9 y (by decide) chunk.mask rfl rfl rfl
    (maskStep e.prog q.state 9 9)
  let z := loadAt he ha (i := ⟨start + 2, by omega⟩) v 10 count (by decide) chunk.read
  have hab : (BitVec.ofNat 12 extra).zeroExtend 64 = addr extra := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (BitVec.ofNat 12 extra)).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide : 12 ≤ 64), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), addr_exact (by omega)]
  have hq : value q.state 9 = addr (raw + (extra - 7) + 7) := by
    change value (put p.state 9 x).advancePC 9 = _
    rw [value_advancePC, value_put_same _ _ (by decide : 9 < 31)]
    dsimp only [x]
    rw [hv, hab, addrAdd,
      show raw + extra = raw + (extra - 7) + 7 by omega]
  have hz9 : value z.state 9 = addr width := by
    change value (put v.state 10 (addr src)).advancePC 9 = _
    rw [value_advancePC, value_put_ne _ _ _ (by decide : 10 < 32) (by decide : 9 < 32)
      (by decide : 9 ≠ 10)]
    change value (put q.state 9 y).advancePC 9 = _
    rw [value_advancePC, value_put_same _ _ (by decide : 9 < 31)]
    change value q.state 9 &&& -8#64 = _
    rw [hq]
    exact alignMask _ wide
  have hz10 : value z.state 10 = addr src := by
    change value (put v.state 10 (addr src)).advancePC 10 = _
    rw [value_advancePC, value_put_same _ _ (by decide : 10 < 31)]
  have hz12 : value z.state 12 = value p.state 12 := by
    change value (put v.state 10 (addr src)).advancePC 12 = _
    rw [value_advancePC, value_put_ne _ _ _ (by decide : 10 < 32) (by decide : 12 < 32)
      (by decide : 12 ≠ 10)]
    change value ((put (put p.state 9 x).advancePC 9 y).advancePC) 12 = _
    simp only [value_advancePC, value_put_ne _ _ _ (by decide : 9 < 32) (by decide : 12 < 32)
      (by decide : 12 ≠ 9)]
  have go := checkedMul ha (i := start + 3) z 10 9 dst src width (by omega)
    (by change 4 * (start + 3 + 1) ≤ 536; omega) (by decide) (by decide) hdst
    (by decide) (by decide) hs hwfit hz10 hz9 chunk.upper chunk.check chunk.lower
  have pathEq :
      (((path ++ [4 * start]) ++ [4 * (start + 1)]) ++ [4 * (start + 2)]) ++ productPrefix (start + 3) =
      path ++ variablePrefix start := by
    simp only [variablePrefix, List.append_assoc, List.cons_append, List.nil_append]
  rw [pathEq] at go
  dsimp only
  split
  · rename_i ok
    rw [ite_eq_left ok] at go
    obtain ⟨a, h, k⟩ := go
    exact ⟨a, h, fun hd => (k hd).trans hz12⟩
  · rename_i bad
    rwa [ite_eq_right bad] at go

theorem streamsSite : VariableSite .streams 3 95 12 := by constructor <;> decide
theorem responsesSite : VariableSite .responses 12 39 10 := by constructor <;> decide

end Lantern.Proofs.ARM64.lantern_node_size

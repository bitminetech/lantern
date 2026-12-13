import LanternProofs.ARM64.lantern_node_size.Advance

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def productPrefix (start : Nat) : List Nat :=
  [4 * start, 4 * (start + 1)]

def sumPrefix (start : Nat) : List Nat :=
  [4 * start, 4 * (start + 1)]

theorem checkedAdd {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {path : List Nat} (p : Point e a (4 * i) path)
    (src total amount : Nat) (hi : i + 1 < 136) (hdest : 4 * (i + 1) ≤ failureOffset)
    (ht : total < 2 ^ 64) (hw : amount < 2 ^ 64)
    (hsubtotal : value p.state 12 = addr total) (hterm : value p.state src = addr amount)
    (hadd : instrs[i]! = adds 12 12 src 0)
    (hguard : instrs[i + 1]! = .bCond .CS (addr (failureOffset - 4 * (i + 1)))) :
    if total + amount < 2 ^ 64 then
      ∃ q : Point e a (4 * (i + 1) + 4) (path ++ sumPrefix i), value q.state 12 = addr (total + amount)
    else Nonempty (Point e a failureOffset (path ++ sumPrefix i)) := by
  let q := addAt ha (i := ⟨i, by omega⟩) p src hadd
  have hvalue : value q.state 12 = addr (total + amount) := by
    change value (addState p.state src) 12 = _
    simp only [addState, value_advancePC, value_setPState, value_put_same _ _ (by decide : 12 < 31)]
    rw [hsubtotal, hterm, addrAdd]
  have carry : q.state.pstate.c = decide (2 ^ 64 ≤ total + amount) := by
    change (AddWithCarry64 (value p.state 12) (value p.state src) false).2.c = _
    rw [hsubtotal, hterm]
    rw [addWithCarry64_false_c, addr_exact ht, addr_exact hw]
  split
  · rename_i fit
    have pass := carry.trans (decide_eq_false (Nat.not_le_of_gt fit))
    let z := checkCarry ha (i := ⟨i + 1, hi⟩) q false hdest pass hguard
    refine ⟨⟨z.state, ?_, z.frame, z.atPC⟩, ?_⟩
    · simpa only [sumPrefix, List.append_assoc, List.singleton_append] using z.seg
    · exact (value_setPC _ _ _).trans hvalue
  · rename_i wide
    have fail := carry.trans (decide_eq_true (Nat.le_of_not_gt wide))
    let z := checkCarry ha (i := ⟨i + 1, hi⟩) q true hdest fail hguard
    refine ⟨⟨z.state, ?_, z.frame, z.atPC⟩⟩
    simpa only [sumPrefix, List.append_assoc, List.singleton_append] using z.seg

theorem checkedMul {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {path : List Nat} (p : Point e a (4 * i) path)
    (left right dst count stride : Nat) (hi : i + 2 < 136) (hdest : 4 * (i + 1) ≤ failureOffset)
    (hl : left < 32) (hr : right < 32) (hd : 2 ≤ dst ∧ dst < 18)
    (hnl : left ≠ 13) (hnr : right ≠ 13)
    (hc : count < 2 ^ 64) (hs : stride < 2 ^ 64)
    (hcount : value p.state left = addr count) (hstride : value p.state right = addr stride)
    (hhigh : instrs[i]! = multiplyHigh 13 left right)
    (hguard : instrs[i + 1]! = zeroBranch true 13 (addr (failureOffset - 4 * (i + 1))))
    (hlow : instrs[i + 2]! = multiply dst left right) :
    if count * stride < 2 ^ 64 then
      ∃ q : Point e a (4 * (i + 2) + 4) (path ++ productPrefix i ++ [4 * (i + 2)]),
        value q.state dst = addr (count * stride) ∧
          (dst ≠ 12 → value q.state 12 = value p.state 12)
    else Nonempty (Point e a failureOffset (path ++ productPrefix i)) := by
  let upper := ((((value p.state left).zeroExtend 128 * (value p.state right).zeroExtend 128)
    >>> 64).truncate 64)
  let u := (put p.state 13 upper).advancePC
  let q := assign ha (i := ⟨i, by omega⟩) p 13 upper (by decide) hhigh rfl rfl rfl
    (highStep e.prog p.state 13 left right)
  have hval : value q.state 13 = upper := by
    change value u 13 = _
    simpa only [u, value_advancePC] using (value_put_same p.state 13 (by decide) upper)
  have zero : value q.state 13 = 0#64 ↔ count * stride < 2 ^ 64 := by
    rw [hval]
    unfold upper
    rw [hcount, hstride]
    exact highProduct hc hs
  split
  · rename_i fit
    have pass : ((value q.state 13 == 0#64) != true) = false := by rw [zero.mpr fit]; rfl
    let r := checkZero ha (i := ⟨i + 1, by omega⟩) q 13 true false hdest pass hguard
    let v := u.setPC (u.pc + 4)
    have rstate : r.state = v := rfl
    let low := value v left * value v right
    let z := assign ha (i := ⟨i + 2, hi⟩) r dst low hd hlow rfl rfl rfl
      (lowStep e.prog v dst left right)
    have vl : value v left = addr count := by
      simp only [v, u, value_setPC, value_advancePC, value_put_ne _ _ _ (by decide : 13 < 32) hl hnl]
      exact hcount
    have vr : value v right = addr stride := by
      simp only [v, u, value_setPC, value_advancePC, value_put_ne _ _ _ (by decide : 13 < 32) hr hnr]
      exact hstride
    refine ⟨⟨z.state, ?_, z.frame, z.atPC⟩, ?_, ?_⟩
    · simpa only [productPrefix, List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using z.seg
    · change value (put v dst low).advancePC dst = _
      simp only [value_advancePC, value_put_same _ _ (by omega : dst < 31), low, vl, vr,
        ← BitVec.ofNat_mul]
    · intro hn
      change value (put v dst low).advancePC 12 = _
      simp only [value_advancePC,
        value_put_ne _ _ _ (by omega : dst < 32) (by decide : 12 < 32) (Ne.symm hn),
        v, u, value_setPC, value_put_ne _ _ _ (by decide : 13 < 32) (by decide : 12 < 32)
          (by decide : 12 ≠ 13)]
  · rename_i wide
    have fail : ((value q.state 13 == 0#64) != true) = true := by
      have nz : value q.state 13 ≠ 0#64 := fun h => wide (zero.mp h)
      simp [nz]
    let r := checkZero ha (i := ⟨i + 1, by omega⟩) q 13 true true hdest fail hguard
    refine ⟨⟨r.state, ?_, r.frame, r.atPC⟩⟩
    simpa only [productPrefix, List.append_assoc, List.singleton_append] using r.seg

end Lantern.Proofs.ARM64.lantern_node_size

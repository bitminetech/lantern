import LanternProofs.RISCV64.lantern_node_size.Guards

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

structure WordSite (off : Nat) (i : instruction) : Prop where
  fit : off + 4 ≤ 542
  even : off % 2 = 0
  word : isRVC (half off) = false
  decode : ∀ m, ScalarBoard m → Dec32 m off i

structure HalfSite (off : Nat) (i : instruction) : Prop where
  fit : off + 2 ≤ 542
  even : off % 2 = 0
  half : isRVC (lantern_node_size.half off) = true
  fetch : off + 4 ≤ 544
  decode : ∀ m, ScalarBoard m → Dec16 m off i

theorem actWord {e : Env} {a : Args} {off : Nat} {path : List Event}
    (p : Point e off path) {i : instruction} (whereAt : WordSite off i)
    (dest : Reg) (word : Addr)
    (step : cpuStep p.cursor.s i = cpuPut (cpuAdvance p.cursor.s 4) dest word)
    (r : Retired e.canRead p.cursor.m p.cursor.s 4 i)
    (nonret : isRetIns i = false)
    (check : accesses p.cursor.s i = (atOffset e a off).accesses)
    (hdst : dest = 5 ∨ dest = 6 ∨ dest = 7 ∨ dest = 28 ∨ dest = 10) :
    ∃ q : Point e (off + 4) (path ++ [atOffset e a off]),
      q.cursor.s = cpuPut (cpuAdvance p.cursor.s 4) dest word :=
  placeWord p i dest word whereAt.fit whereAt.even whereAt.word
    (whereAt.decode _ p.cursor.board) step r nonret check hdst

theorem actHalf {e : Env} {a : Args} {off : Nat} {path : List Event}
    (p : Point e off path) {i : instruction} (whereAt : HalfSite off i)
    (dest : Reg) (word : Addr)
    (step : cpuStep p.cursor.s i = cpuPut (cpuAdvance p.cursor.s 2) dest word)
    (r : Retired e.canRead p.cursor.m p.cursor.s 2 i)
    (nonret : isRetIns i = false)
    (check : accesses p.cursor.s i = (atOffset e a off).accesses)
    (hdst : dest = 5 ∨ dest = 6 ∨ dest = 7 ∨ dest = 28 ∨ dest = 10) :
    ∃ q : Point e (off + 2) (path ++ [atOffset e a off]),
      q.cursor.s = cpuPut (cpuAdvance p.cursor.s 2) dest word :=
  placeHalf p i dest word whereAt.fit whereAt.even (Or.inl whereAt.fetch) whereAt.half
    (whereAt.decode _ p.cursor.board) step r nonret check hdst

structure ProductSite (begin : Nat) (rd : Reg) (delta : Nat) : Prop where
  upper : WordSite begin (multiply 7 5 6 mulhuOp)
  guard : WordSite (begin + 4) (br 7 0 (BitVec.ofNat 13 delta) .BNE)
  lower : WordSite (begin + 8) (multiply rd 5 6 mulOp)
  target : begin + 4 + delta = 538
  deltaWord : (BitVec.ofNat 13 delta).signExtend 64 = addr delta
  writeReg : rd = 5 ∨ rd = 28

def productGuard (e : Env) (a : Args) (off : Nat) : List Event :=
  [atOffset e a off, atOffset e a (off + 4)]

theorem checkedMul {e : Env} {a : Args} {begin delta : Nat} {rd : Reg} {path : List Event}
    (p : Point e begin path) (chunk : ProductSite begin rd delta)
    (count stride : Nat) (hn : count < 2^64) (hs : stride < 2^64)
    (hcount : p.cursor.s.reg 5 = addr count) (hstride : p.cursor.s.reg 6 = addr stride)
    (pureUpper : (atOffset e a begin).accesses = [])
    (pureGuard : (atOffset e a (begin + 4)).accesses = [])
    (pureLower : (atOffset e a (begin + 8)).accesses = []) :
    if count * stride < 2^64 then
      ∃ q : Point e (begin + 12) ((path ++ productGuard e a begin) ++ [atOffset e a (begin + 8)]),
        q.cursor.s.reg rd = addr (count * stride) ∧
        (rd ≠ 28 → q.cursor.s.reg 28 = p.cursor.s.reg 28) ∧ q.cursor.s.reg 10 = p.cursor.s.reg 10
    else Nonempty (Point e 538 (path ++ productGuard e a begin)) := by
  let hi := mult_to_bits_half (l := 64) .Unsigned .Unsigned (p.cursor.s.reg 5) (p.cursor.s.reg 6) .High
  have r := retireMultiply _ _ p.cursor.agree p.cursor.board 7 5 6 mulhuOp
  obtain ⟨u, uh⟩ := actWord p chunk.upper 7 hi rfl r rfl pureUpper.symm (by decide)
  have upper : u.cursor.s.reg 7 = addr (count * stride / 2^64) := by
    rw [uh, putSelf _ _ _ _ (by decide)]
    dsimp only [hi]
    rw [hcount, hstride]
    exact mulhuValue count hs hn
  have zero : u.cursor.s.reg 7 = 0#64 ↔ count * stride < 2^64 :=
    upper ▸ highWordZero count hs hn
  have guard := chunk.guard
  have flag := nonzeroFlag (count * stride < 2^64) zero
  split
  · rename_i fit
    obtain ⟨q, regs⟩ := highBranch u 7 delta false guard.fit guard.even guard.word
      (guard.decode _ u.cursor.board) pureGuard chunk.target chunk.deltaWord
      (flag.trans (decide_eq_false (not_not_intro fit)))
    have h5 : q.cursor.s.reg 5 = addr count := by
      rw [regs, uh, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 7), hcount]
    have h6 : q.cursor.s.reg 6 = addr stride := by
      rw [regs, uh, putOther _ _ _ _ _ (by decide : (6 : Reg) ≠ 7), hstride]
    let word := mult_to_bits_half (l := 64) .Signed .Signed (q.cursor.s.reg 5) (q.cursor.s.reg 6) .Low
    have hword : word = addr (count * stride) := by
      dsimp only [word]
      rw [h5, h6]
      exact mulValue count hs hn
    have hrd : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 28 ∨ rd = 10 := by
      rcases chunk.writeReg with rfl | rfl <;> decide
    have rq := retireMultiply _ _ q.cursor.agree q.cursor.board rd 5 6 mulOp
    obtain ⟨v, vh⟩ := actWord q chunk.lower rd word rfl rq rfl pureLower.symm hrd
    have hpath : ((path ++ [atOffset e a begin]) ++ [atOffset e a (begin + 4)]) ++
        [atOffset e a (begin + 8)] =
        (path ++ productGuard e a begin) ++ [atOffset e a (begin + 8)] := by
      simp only [productGuard, List.append_assoc, List.singleton_append]
    have save (r : Reg) (hr : r ≠ rd) (h7 : r ≠ 7) : v.cursor.s.reg r = p.cursor.s.reg r := by
      rw [vh, putOther _ _ _ _ _ hr, regs, uh, putOther _ _ _ _ _ h7]
    have result : v.cursor.s.reg rd = addr (count * stride) := by
      have nz : rd ≠ 0 := by rcases chunk.writeReg with rfl | rfl <;> decide
      rw [vh, putSelf _ _ _ _ nz, hword]
    have arg : v.cursor.s.reg 10 = p.cursor.s.reg 10 := by
      apply save
      · rcases chunk.writeReg with rfl | rfl <;> decide
      · decide
    have acc (neq : rd ≠ 28) : v.cursor.s.reg 28 = p.cursor.s.reg 28 :=
      save 28 (Ne.symm neq) (by decide)
    exact hpath ▸ ⟨v, result, acc, arg⟩
  · rename_i fail
    obtain ⟨q, _⟩ := highBranch u 7 delta true guard.fit guard.even guard.word
      (guard.decode _ u.cursor.board) pureGuard chunk.target chunk.deltaWord
      (flag.trans (decide_eq_true fail))
    have hpath : (path ++ [atOffset e a begin]) ++ [atOffset e a (begin + 4)] =
        path ++ productGuard e a begin := by
      simp only [productGuard, List.append_assoc, List.singleton_append]
    exact ⟨hpath ▸ q⟩

end Lantern.Proofs.RISCV64.lantern_node_size

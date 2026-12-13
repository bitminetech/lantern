import LanternProofs.RISCV64.lantern_node_size.Widths

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

attribute [local irreducible] NodeSize.decodeRoom

structure BytesSite {e : Env} (a : Args) (field : Field) (start delta : Nat) : Prop where
  read : WordSite start (loadRoom 5 (BitVec.ofNat 12 field.offset))
  input : (atOffset e a start).accesses = [⟨false, addr (a.room + field.offset), 8⟩]
  pad : WordSite (start + 4) (imm 6 5 31 .ADDI)
  padGuard : WordSite (start + 8) (br 6 5 (BitVec.ofNat 13 delta) .BLTU)
  target : start + 8 + delta = 538
  deltaWord : (BitVec.ofNat 13 delta).signExtend 64 = addr delta
  mask : WordSite (start + 12) (imm 6 6 (-8) .ANDI)
  add : WordSite (start + 16) (alu 5 28 6 .ADD)
  sum : SumSite (start + 20) (538 - (start + 20))
  pure : ∀ off ∈ [start + 4, start + 8, start + 12, start + 16, start + 20, start + 24],
    (atOffset e a off).accesses = []

def bytesPrefix (e : Env) (a : Args) (start : Nat) : List Event :=
  events e a [start, start + 4, start + 8]
def bytesMiddle (e : Env) (a : Args) (start : Nat) : List Event :=
  events e a [start + 12, start + 16]

theorem checkedBytes {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {start delta : Nat} {field : Field} {path : List Event}
    (p : Point e start path) (site : BytesSite (e := e) a field start delta)
    (total : Nat) (ht : total < 2^64) (hreg : p.cursor.s.reg 28 = addr total)
    (hin : p.cursor.s.reg 10 = addr a.room) :
    let width := n (decodeRoom m a.room) field
    let short := path ++ bytesPrefix e a start
    let sum := short ++ bytesMiddle e a start
    if width + listFixed + 7 < 2^64 then
      if total + listBytes width < 2^64 then
        ∃ q : Point e (start + 26) (sum ++ sumPath e a (start + 20)),
          q.cursor.s.reg 28 = addr (total + listBytes width) ∧ q.cursor.s.reg 10 = addr a.room
      else Nonempty (Point e 538 (sum ++ [atOffset e a (start + 20)]))
    else Nonempty (Point e 538 short) := by
  let width := n (decodeRoom m a.room) field
  have hw : width < 2^64 := (decodeRoom m a.room field).toNat_lt
  have align : field.offset % 8 = 0 := by cases field <;> decide
  have load := site.read
  obtain ⟨q, read⟩ := loadAt e m a ha he p 5 field.offset (fieldFits field) align load.even load.fit
    load.word (load.decode _ p.cursor.board) site.input (by decide) hin
  let padded := q.cursor.s.reg 5 + addr 31
  obtain ⟨s, pad⟩ := actWord q site.pad 6 padded rfl
    (retireAddi _ _ q.cursor.agree q.cursor.board 6 5 31) rfl (site.pure _ (by simp)).symm (by decide)
  have raw : q.cursor.s.reg 5 = addr width := by
    rw [read, putSelf _ _ _ _ (by decide)]
    exact congrArg addr (decodeField m a.room field).symm
  have h5 : s.cursor.s.reg 5 = addr width := by
    rw [pad, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6), raw]
  have h6 : s.cursor.s.reg 6 = addr (width + 31) := by
    rw [pad, putSelf _ _ _ _ (by decide)]
    dsimp only [padded]
    rw [raw, ← BitVec.ofNat_add]
  have prior (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) : s.cursor.s.reg r = p.cursor.s.reg r := by
    rw [pad, putOther _ _ _ _ _ r6, read, putOther _ _ _ _ _ r5]
  have flag := lowCarry hw (by decide : 31 < 2^64) h5 h6
  let g := site.padGuard
  have shape : ((path ++ [atOffset e a start]) ++ [atOffset e a (start + 4)]) ++
      [atOffset e a (start + 8)] = path ++ bytesPrefix e a start := by
    simp only [bytesPrefix, events, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  dsimp only
  split
  · rename_i fits
    obtain ⟨t, regs⟩ := carryBranch s 6 5 delta false g.fit g.even g.word
      (g.decode _ s.cursor.board) (site.pure _ (by simp)) site.target site.deltaWord
      (flag.trans (decide_eq_false (Nat.not_le_of_gt fits)))
    let bits := t.cursor.s.reg 6 &&& (-8#64)
    obtain ⟨v, msk⟩ := actWord t site.mask 6 bits rfl
      (retireAndi _ _ t.cursor.agree t.cursor.board 6 6 (-8)) rfl (site.pure _ (by simp)).symm (by decide)
    have t6 : t.cursor.s.reg 6 = addr (listFixed + width + 7) := by
      rw [regs, h6]
      exact congrArg addr (by change width + 31 = 24 + width + 7; omega)
    have hfit : listFixed + width + 7 < 2^64 := by
      change 24 + width + 7 < 2^64
      change width + 24 + 7 < 2^64 at fits
      omega
    have v6 : v.cursor.s.reg 6 = addr (listBytes width) := by
      rw [msk, putSelf _ _ _ _ (by decide)]
      dsimp only [bits]
      rw [t6]
      exact alignMask _ hfit
    have v28 : v.cursor.s.reg 28 = addr total := by
      rw [msk, putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 6), regs,
        prior 28 (by decide) (by decide), hreg]
    let value := v.cursor.s.reg 28 + v.cursor.s.reg 6
    obtain ⟨u, added⟩ := actWord v site.add 5 value rfl
      (retireAdd _ _ v.cursor.agree v.cursor.board 5 28 6) rfl (site.pure _ (by simp)).symm (by decide)
    have u5 : u.cursor.s.reg 5 = addr (total + listBytes width) := by
      rw [added, putSelf _ _ _ _ (by decide)]
      dsimp only [value]
      rw [v28, v6, ← BitVec.ofNat_add]
    have u28 : u.cursor.s.reg 28 = addr total := by
      rw [added, putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 5), v28]
    have u10 : u.cursor.s.reg 10 = addr a.room := by
      rw [added, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5), msk,
        putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 6), regs, prior 10 (by decide) (by decide), hin]
    have next := sumThenMove u site.sum total (listBytes width) ht ((rounded_fits _).mpr hfit)
      u5 u28 (site.pure _ (by simp)) (site.pure _ (by simp [Nat.add_assoc]))
    have eq : ((((path ++ [atOffset e a start]) ++ [atOffset e a (start + 4)]) ++
        [atOffset e a (start + 8)]) ++ [atOffset e a (start + 12)]) ++
        [atOffset e a (start + 16)] = (path ++ bytesPrefix e a start) ++ bytesMiddle e a start := by
      rw [shape]
      simp only [bytesMiddle, events, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    let priorPath := ((((path ++ [atOffset e a start]) ++ [atOffset e a (start + 4)]) ++
        [atOffset e a (start + 8)]) ++ [atOffset e a (start + 12)]) ++ [atOffset e a (start + 16)]
    change (if total + listBytes width < 2^64 then
      ∃ q : Point e (start + 26) (priorPath ++ sumPath e a (start + 20)),
        q.cursor.s.reg 28 = addr (total + listBytes width) ∧ q.cursor.s.reg 10 = u.cursor.s.reg 10
      else Nonempty (Point e 538 (priorPath ++ [atOffset e a (start + 20)]))) at next
    dsimp only [priorPath] at next
    rw [eq] at next
    split
    · rename_i good
      rw [ite_eq_left good] at next
      obtain ⟨r, h, arg⟩ := next
      exact ⟨r, h, arg.trans u10⟩
    · rename_i bad
      rwa [ite_eq_right bad] at next
  · rename_i bad
    obtain ⟨t, _⟩ := carryBranch s 6 5 delta true g.fit g.even g.word
      (g.decode _ s.cursor.board) (site.pure _ (by simp)) site.target site.deltaWord
      (flag.trans (decide_eq_true (Nat.le_of_not_gt bad)))
    exact ⟨shape ▸ t⟩

theorem outboundSite (e : Env) (a : Args) : BytesSite (e := e) a .p2pOut 388 142 := by
  refine ⟨⟨by decide, by decide, by decide, decode388⟩, rfl, ⟨by decide, by decide, by decide, decode392⟩,
    ⟨by decide, by decide, by decide, decode396⟩, by decide, by decide, ⟨by decide, by decide, by decide, decode400⟩,
    ⟨by decide, by decide, by decide, decode404⟩,
    ⟨⟨by decide, by decide, by decide, decode408⟩, ⟨by decide, by decide, by decide, by decide, decode412⟩,
      by decide, by decide⟩, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem engineSite (e : Env) (a : Args) : BytesSite (e := e) a .engineBytes 414 116 := by
  refine ⟨⟨by decide, by decide, by decide, decode414⟩, rfl, ⟨by decide, by decide, by decide, decode418⟩,
    ⟨by decide, by decide, by decide, decode422⟩, by decide, by decide, ⟨by decide, by decide, by decide, decode426⟩,
    ⟨by decide, by decide, by decide, decode430⟩,
    ⟨⟨by decide, by decide, by decide, decode434⟩, ⟨by decide, by decide, by decide, by decide, decode438⟩,
      by decide, by decide⟩, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

end Lantern.Proofs.RISCV64.lantern_node_size

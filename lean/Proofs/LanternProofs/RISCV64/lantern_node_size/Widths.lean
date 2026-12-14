import LanternProofs.RISCV64.lantern_node_size.Counted

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

attribute [local irreducible] NodeSize.decodeRoom

structure WidthSite {e : Env} (a : Args) (raw : Field) (start delta : Nat) : Prop where
  load : WordSite start (loadRoom 5 (BitVec.ofNat 12 raw.offset))
  input : (atOffset e a start).accesses = [⟨false, addr (a.room + raw.offset), 8⟩]
  shift : WordSite (start + 4) (shift 6 5 32 .SRLI)
  branch : WordSite (start + 8) (br 6 0 (BitVec.ofNat 13 delta) .BNE)
  target : start + 8 + delta = 538
  deltaWord : (BitVec.ofNat 13 delta).signExtend 64 = addr delta
  shiftEvent : (atOffset e a (start + 4)).accesses = []
  branchEvent : (atOffset e a (start + 8)).accesses = []

def widthPath (e : Env) (a : Args) (start : Nat) : List Event :=
  events e a [start, start + 4, start + 8]

theorem checkedWidth {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {start delta : Nat} {raw : Field} {path : List Event} (p : Point e start path)
    (site : WidthSite (e := e) a raw start delta) (hin : p.cursor.s.reg 10 = addr a.room) :
    let width := n (decodeRoom m a.room) raw
    if width < rawBytesLimit then
      ∃ q : Point e (start + 12) (path ++ widthPath e a start),
        q.cursor.s.reg 5 = addr width ∧ q.cursor.s.reg 28 = p.cursor.s.reg 28 ∧ q.cursor.s.reg 10 = addr a.room
    else Nonempty (Point e 538 (path ++ widthPath e a start)) := by
  let width := n (decodeRoom m a.room) raw
  have hw : width < 2^64 := (decodeRoom m a.room raw).toNat_lt
  have align : raw.offset % 8 = 0 := by cases raw <;> decide
  have load := site.load
  have dec : Dec32 p.cursor.m start (loadRoom 5 (BitVec.ofNat 12 raw.offset)) :=
    load.decode p.cursor.m p.cursor.board
  have result : ∃ q : Point e (start + 4) (path ++ [atOffset e a start]),
      q.cursor.s = cpuPut (cpuAdvance p.cursor.s 4) 5 (addr (u64At m (a.room + raw.offset))) :=
    loadAt e m a ha he p 5 raw.offset (fieldFits raw) align load.even load.fit
      load.word dec site.input (by decide) hin
  obtain ⟨q, read⟩ := result
  have hraw : q.cursor.s.reg 5 = addr width := by
    rw [read, putSelf _ _ _ _ (by decide)]
    exact congrArg addr (decodeField m a.room raw).symm
  let word := q.cursor.s.reg 5 >>> (32 : Nat)
  have rt := retireSrl _ _ q.cursor.agree q.cursor.board 6 5 32
  obtain ⟨s, sh⟩ := actWord q site.shift 6 word rfl rt rfl site.shiftEvent.symm (by decide)
  have high : s.cursor.s.reg 6 = addr width >>> (32 : Nat) := by
    rw [sh, putSelf _ _ _ _ (by decide)]
    exact congrArg (fun x : Addr => x >>> (32 : Nat)) hraw
  have hz : s.cursor.s.reg 6 = 0#64 ↔ width < rawBytesLimit := high ▸ widthCheck hw
  have flag := nonzeroFlag (width < rawBytesLimit) hz
  have b := site.branch
  dsimp only
  split
  · rename_i good
    obtain ⟨u, hu⟩ := highBranch s 6 delta false b.fit b.even b.word
      (b.decode _ s.cursor.board) site.branchEvent site.target site.deltaWord
      (flag.trans (decide_eq_false (not_not_intro good)))
    let pathEq : ((path ++ [atOffset e a start]) ++ [atOffset e a (start + 4)]) ++
        [atOffset e a (start + 8)] = path ++ widthPath e a start := by
      simp only [widthPath, events, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc]
    refine ⟨⟨u.cursor, pathEq ▸ u.walked, u.memory⟩, ?_, ?_, ?_⟩
    · rw [hu, sh, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6), hraw]
    · rw [hu, sh, putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 6), read,
        putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 5)]
    · rw [hu, sh, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 6), read,
        putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5), hin]
  · rename_i bad
    obtain ⟨u, _⟩ := highBranch s 6 delta true b.fit b.even b.word
      (b.decode _ s.cursor.board) site.branchEvent site.target site.deltaWord
      (flag.trans (decide_eq_true bad))
    refine ⟨⟨u.cursor, ?_, u.memory⟩⟩
    simpa only [widthPath, events, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc] using u.walked

theorem requestSite (e : Env) (a : Args) : WidthSite (e := e) a .requestBytes 0 530 :=
  ⟨⟨by decide, by decide, by decide, decode0⟩, rfl, ⟨by decide, by decide, by decide, decode4⟩,
    ⟨by decide, by decide, by decide, decode8⟩, by decide, by decide, rfl, rfl⟩

theorem responseSite (e : Env) (a : Args) : WidthSite (e := e) a .responseBytes 36 494 :=
  ⟨⟨by decide, by decide, by decide, decode36⟩, rfl, ⟨by decide, by decide, by decide, decode40⟩,
    ⟨by decide, by decide, by decide, decode44⟩, by decide, by decide, rfl, rfl⟩

structure VariableSite {e : Env} (a : Args) (count : Field) (start extra : Nat) (dest : Reg) : Prop where
  add : WordSite start (imm 5 5 (BitVec.ofNat 12 extra) .ADDI)
  mask : WordSite (start + 4) (imm 6 5 (-8) .ANDI)
  load : WordSite (start + 8) (loadRoom 5 (BitVec.ofNat 12 count.offset))
  product : ProductSite (start + 12) dest (538 - (start + 16))
  input : (atOffset e a (start + 8)).accesses = [⟨false, addr (a.room + count.offset), 8⟩]
  fits : 7 ≤ extra ∧ extra ≤ 95
  literal : (BitVec.ofNat 12 extra).signExtend 64 = addr extra
  pure : ∀ off ∈ [start, start + 4, start + 12, start + 16, start + 20],
    (atOffset e a off).accesses = []

def variablePath (e : Env) (a : Args) (start : Nat) : List Event :=
  events e a [start, start + 4, start + 8, start + 12, start + 16]

theorem checkedVariable {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {start extra : Nat} {dest : Reg} {count : Field} {path : List Event} (p : Point e start path)
    (site : VariableSite (e := e) a count start extra dest)
    (raw : Nat) (isWidth : raw < rawBytesLimit) (input : p.cursor.s.reg 5 = addr raw)
    (hin : p.cursor.s.reg 10 = addr a.room) :
    let term := n (decodeRoom m a.room) count * roundUp8 (raw + (extra - 7))
    if term < 2^64 then
      ∃ q : Point e (start + 24) ((path ++ variablePath e a start) ++ [atOffset e a (start + 20)]),
        q.cursor.s.reg dest = addr term ∧ (dest ≠ 28 → q.cursor.s.reg 28 = p.cursor.s.reg 28) ∧
          q.cursor.s.reg 10 = addr a.room
    else Nonempty (Point e 538 (path ++ variablePath e a start)) := by
  let stride := roundUp8 (raw + (extra - 7))
  let number := n (decodeRoom m a.room) count
  have hn : number < 2^64 := (decodeRoom m a.room count).toNat_lt
  have hconstants := site.fits
  have hpadded : raw + (extra - 7) + 7 < 2^64 := by change raw < 2^32 at isWidth; omega
  have hstride : stride < 2^64 := (rounded_fits _).mpr hpadded
  let word := p.cursor.s.reg 5 + (BitVec.ofNat 12 extra).signExtend 64
  obtain ⟨v, hword⟩ := actWord p site.add 5 word rfl
    (retireAddi _ _ p.cursor.agree p.cursor.board 5 5 _) rfl (site.pure _ (by simp)).symm (by decide)
  let masked := v.cursor.s.reg 5 &&& (-8#64)
  obtain ⟨w, hmask⟩ := actWord v site.mask 6 masked rfl
    (retireAndi _ _ v.cursor.agree v.cursor.board 6 5 (-8)) rfl (site.pure _ (by simp)).symm (by decide)
  have w6 : w.cursor.s.reg 6 = addr stride := by
    rw [hmask, putSelf _ _ _ _ (by decide)]
    dsimp only [masked]
    rw [hword, putSelf _ _ _ _ (by decide)]
    dsimp only [word]
    rw [input, site.literal, ← BitVec.ofNat_add, show raw + extra = raw + (extra - 7) + 7 by omega]
    exact alignMask _ hpadded
  have w10 : w.cursor.s.reg 10 = addr a.room := by
    rw [hmask, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 6), hword,
      putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5), hin]
  have al : count.offset % 8 = 0 := by cases count <;> decide
  have l := site.load
  obtain ⟨z, load⟩ := loadAt e m a ha he w 5 count.offset (fieldFits count) al l.even l.fit l.word
    (l.decode _ w.cursor.board) site.input (by decide) w10
  have z5 : z.cursor.s.reg 5 = addr number := by
    rw [load, putSelf _ _ _ _ (by decide)]
    exact congrArg addr (decodeField m a.room count).symm
  have z6 : z.cursor.s.reg 6 = addr stride := by
    rw [load, putOther _ _ _ _ _ (by decide : (6 : Reg) ≠ 5), w6]
  have go := checkedMul z site.product number stride hn hstride z5 z6
    (site.pure _ (by simp)) (site.pure _ (by simp [Nat.add_assoc])) (site.pure _ (by simp [Nat.add_assoc]))
  have traceEq : (((path ++ [atOffset e a start]) ++ [atOffset e a (start + 4)]) ++
      [atOffset e a (start + 8)]) ++ productGuard e a (start + 12) = path ++ variablePath e a start := by
    simp only [productGuard, variablePath, events, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, Nat.add_assoc]
  rw [traceEq] at go
  dsimp only
  split
  · rename_i good
    rw [ite_eq_left good] at go
    obtain ⟨q, hq, prev, pArg⟩ := go
    refine ⟨q, hq, ?_, ?_⟩
    · intro nd
      rw [prev nd, load, putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 5), hmask,
        putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 6), hword,
        putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 5)]
    · rw [pArg, load, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5), w10]
  · rename_i bad
    rwa [ite_eq_right bad] at go

theorem streamsSite (e : Env) (a : Args) : VariableSite (e := e) a .streams 12 95 28 := by
  refine ⟨⟨by decide, by decide, by decide, decode12⟩, ⟨by decide, by decide, by decide, decode16⟩,
    ⟨by decide, by decide, by decide, decode20⟩,
    ⟨⟨by decide, by decide, by decide, decode24⟩, ⟨by decide, by decide, by decide, decode28⟩,
      ⟨by decide, by decide, by decide, decode32⟩, by decide, by decide, by decide⟩,
    rfl, by decide, by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem responsesSite (e : Env) (a : Args) : VariableSite (e := e) a .responses 48 39 5 := by
  refine ⟨⟨by decide, by decide, by decide, decode48⟩, ⟨by decide, by decide, by decide, decode52⟩,
    ⟨by decide, by decide, by decide, decode56⟩,
    ⟨⟨by decide, by decide, by decide, decode60⟩, ⟨by decide, by decide, by decide, decode64⟩,
      ⟨by decide, by decide, by decide, decode68⟩, by decide, by decide, by decide⟩,
    rfl, by decide, by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl) <;> rfl

end Lantern.Proofs.RISCV64.lantern_node_size

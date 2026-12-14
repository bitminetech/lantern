import LanternProofs.RISCV64.lantern_node_size.Accumulate

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

structure CountedSite {e : Env} (a : Args) (field : Field) (start stride : Nat) : Prop where
  count : WordSite start (loadRoom 5 (BitVec.ofNat 12 field.offset))
  countEvent : (atOffset e a start).accesses = [⟨false, addr (a.room + field.offset), 8⟩]
  imm : WordSite (start + 4) (imm 6 0 (BitVec.ofNat 12 stride) .ADDI)
  immediate : (BitVec.ofNat 12 stride).signExtend 64 = addr stride
  product : ProductSite (start + 8) 5 (538 - (start + 12))
  add : HalfSite (start + 20) (cAdd 5 28)
  sum : SumSite (start + 22) (538 - (start + 22))
  fits : stride < 2^64
  pure : ∀ off ∈ [start + 4, start + 8, start + 12, start + 16, start + 20, start + 22, start + 26],
    (atOffset e a off).accesses = []

def productPath (e : Env) (a : Args) (start : Nat) : List Event :=
  [atOffset e a start, atOffset e a (start + 4)] ++ productGuard e a (start + 8)

def productSum (e : Env) (a : Args) (start : Nat) : List Event :=
  [atOffset e a (start + 16), atOffset e a (start + 20), atOffset e a (start + 22)]

theorem checkedCount {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : entry m a) {field : Field} {start stride : Nat} {path : List Event}
    (p : Point e start path) (site : CountedSite (e := e) a field start stride)
    (total : Nat) (ht : total < 2^64) (hreg : p.cursor.s.reg 28 = addr total)
    (hin : p.cursor.s.reg 10 = addr a.room) :
    let count := n (decodeRoom m a.room) field
    let mulPath := path ++ productPath e a start
    let short := mulPath ++ productSum e a start
    if count * stride < 2^64 then
      if total + count * stride < 2^64 then
        ∃ q : Point e (start + 28) (short ++ [atOffset e a (start + 26)]),
          q.cursor.s.reg 28 = addr (total + count * stride) ∧ q.cursor.s.reg 10 = addr a.room
      else Nonempty (Point e 538 short)
    else Nonempty (Point e 538 mulPath) := by
  let count := n (decodeRoom m a.room) field
  have hc : count < 2^64 := (decodeRoom m a.room field).toNat_lt
  have al : field.offset % 8 = 0 := by cases field <;> decide
  have c := site.count
  obtain ⟨q, hq⟩ := loadAt e m a ha he p 5 field.offset (fieldFits field) al c.even c.fit c.word
    (c.decode _ p.cursor.board) site.countEvent (by decide) hin
  let k := q.cursor.s.reg 0 + (BitVec.ofNat 12 stride).signExtend 64
  have rt := retireAddi _ _ q.cursor.agree q.cursor.board 6 0 (BitVec.ofNat 12 stride)
  obtain ⟨z, hz⟩ := actWord q site.imm 6 k rfl rt rfl (site.pure _ (by simp)).symm (by decide)
  have h5 : z.cursor.s.reg 5 = addr count := by
    rw [hz, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6), hq, putSelf _ _ _ _ (by decide)]
    exact congrArg addr (decodeField m a.room field).symm
  have h6 : z.cursor.s.reg 6 = addr stride := by
    rw [hz, putSelf _ _ _ _ (by decide)]
    change 0#64 + (BitVec.ofNat 12 stride).signExtend 64 = _
    rw [BitVec.zero_add, site.immediate]
  have fixed (r : Reg) (h5 : r ≠ 5) (h6 : r ≠ 6) : z.cursor.s.reg r = p.cursor.s.reg r := by
    rw [hz, putOther _ _ _ _ _ h6, hq, putOther _ _ _ _ _ h5]
  have go := checkedMul z site.product count stride hc site.fits h5 h6
    (site.pure _ (by simp)) (site.pure _ (by simp)) (site.pure _ (by simp))
  have mulPathEq : ((path ++ [atOffset e a start]) ++ [atOffset e a (start + 4)]) ++
      productGuard e a (start + 8) = path ++ productPath e a start := by
    simp only [productPath, List.append_assoc, List.cons_append, List.nil_append]
  rw [mulPathEq] at go
  dsimp only
  split
  · rename_i hmul
    rw [ite_eq_left hmul] at go
    obtain ⟨u, term, sum, arg⟩ := go
    have hsum := (sum (by decide)).trans ((fixed 28 (by decide) (by decide)).trans hreg)
    have harg := arg.trans ((fixed 10 (by decide) (by decide)).trans hin)
    have rest := checkedAccumulate u site.add site.sum total (count * stride) ht hmul term hsum
      (site.pure _ (by simp)) (site.pure _ (by simp)) (site.pure _ (by simp))
    split
    · rename_i ok
      rw [ite_eq_left ok] at rest
      obtain ⟨v, result, a⟩ := rest
      refine ⟨⟨v.cursor, ?_, v.memory⟩, result, a.trans harg⟩
      simpa only [productSum, sumPath, List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using v.walked
    · rename_i bad
      rw [ite_eq_right bad] at rest
      obtain ⟨v⟩ := rest
      refine ⟨⟨v.cursor, ?_, v.memory⟩⟩
      simpa only [productSum, List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using v.walked
  · rename_i bad
    rwa [ite_eq_right bad] at go

theorem blocksSite (e : Env) (a : Args) : CountedSite (e := e) a .blocks 80 248 := by
  refine ⟨⟨by decide, by decide, by decide, decode80⟩, rfl, ⟨by decide, by decide, by decide, decode84⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode88⟩, ⟨by decide, by decide, by decide, decode92⟩, ⟨by decide, by decide, by decide, decode96⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode100⟩, ⟨⟨by decide, by decide, by decide, decode102⟩, ⟨by decide, by decide, by decide, by decide, decode106⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem checkpointsSite (e : Env) (a : Args) : CountedSite (e := e) a .checkpoints 108 48 := by
  refine ⟨⟨by decide, by decide, by decide, decode108⟩, rfl, ⟨by decide, by decide, by decide, decode112⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode116⟩, ⟨by decide, by decide, by decide, decode120⟩, ⟨by decide, by decide, by decide, decode124⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode128⟩, ⟨⟨by decide, by decide, by decide, decode130⟩, ⟨by decide, by decide, by decide, by decide, decode134⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem powBlocksSite (e : Env) (a : Args) : CountedSite (e := e) a .powBlocks 136 96 := by
  refine ⟨⟨by decide, by decide, by decide, decode136⟩, rfl, ⟨by decide, by decide, by decide, decode140⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode144⟩, ⟨by decide, by decide, by decide, decode148⟩, ⟨by decide, by decide, by decide, decode152⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode156⟩, ⟨⟨by decide, by decide, by decide, decode158⟩, ⟨by decide, by decide, by decide, by decide, decode162⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem peersSite (e : Env) (a : Args) : CountedSite (e := e) a .peers 164 240 := by
  refine ⟨⟨by decide, by decide, by decide, decode164⟩, rfl, ⟨by decide, by decide, by decide, decode168⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode172⟩, ⟨by decide, by decide, by decide, decode176⟩, ⟨by decide, by decide, by decide, decode180⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode184⟩, ⟨⟨by decide, by decide, by decide, decode186⟩, ⟨by decide, by decide, by decide, by decide, decode190⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem messagesSite (e : Env) (a : Args) : CountedSite (e := e) a .messages 192 96 := by
  refine ⟨⟨by decide, by decide, by decide, decode192⟩, rfl, ⟨by decide, by decide, by decide, decode196⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode200⟩, ⟨by decide, by decide, by decide, decode204⟩, ⟨by decide, by decide, by decide, decode208⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode212⟩, ⟨⟨by decide, by decide, by decide, decode214⟩, ⟨by decide, by decide, by decide, by decide, decode218⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem blobsSite (e : Env) (a : Args) : CountedSite (e := e) a .blobs 220 72 := by
  refine ⟨⟨by decide, by decide, by decide, decode220⟩, rfl, ⟨by decide, by decide, by decide, decode224⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode228⟩, ⟨by decide, by decide, by decide, decode232⟩, ⟨by decide, by decide, by decide, decode236⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode240⟩, ⟨⟨by decide, by decide, by decide, decode242⟩, ⟨by decide, by decide, by decide, by decide, decode246⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem apiStreamsSite (e : Env) (a : Args) : CountedSite (e := e) a .apiStreams 248 720 := by
  refine ⟨⟨by decide, by decide, by decide, decode248⟩, rfl, ⟨by decide, by decide, by decide, decode252⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode256⟩, ⟨by decide, by decide, by decide, decode260⟩, ⟨by decide, by decide, by decide, decode264⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode268⟩, ⟨⟨by decide, by decide, by decide, decode270⟩, ⟨by decide, by decide, by decide, by decide, decode274⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem poolSite (e : Env) (a : Args) : CountedSite (e := e) a .pool 276 96 := by
  refine ⟨⟨by decide, by decide, by decide, decode276⟩, rfl, ⟨by decide, by decide, by decide, decode280⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode284⟩, ⟨by decide, by decide, by decide, decode288⟩, ⟨by decide, by decide, by decide, decode292⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode296⟩, ⟨⟨by decide, by decide, by decide, decode298⟩, ⟨by decide, by decide, by decide, by decide, decode302⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem proposersSite (e : Env) (a : Args) : CountedSite (e := e) a .proposers 304 136 := by
  refine ⟨⟨by decide, by decide, by decide, decode304⟩, rfl, ⟨by decide, by decide, by decide, decode308⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode312⟩, ⟨by decide, by decide, by decide, decode316⟩, ⟨by decide, by decide, by decide, decode320⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode324⟩, ⟨⟨by decide, by decide, by decide, decode326⟩, ⟨by decide, by decide, by decide, by decide, decode330⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem eth1BlocksSite (e : Env) (a : Args) : CountedSite (e := e) a .eth1Blocks 332 88 := by
  refine ⟨⟨by decide, by decide, by decide, decode332⟩, rfl, ⟨by decide, by decide, by decide, decode336⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode340⟩, ⟨by decide, by decide, by decide, decode344⟩, ⟨by decide, by decide, by decide, decode348⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode352⟩, ⟨⟨by decide, by decide, by decide, decode354⟩, ⟨by decide, by decide, by decide, by decide, decode358⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem eth1DepositsSite (e : Env) (a : Args) : CountedSite (e := e) a .eth1Deposits 360 280 := by
  refine ⟨⟨by decide, by decide, by decide, decode360⟩, rfl, ⟨by decide, by decide, by decide, decode364⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode368⟩, ⟨by decide, by decide, by decide, decode372⟩, ⟨by decide, by decide, by decide, decode376⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode380⟩, ⟨⟨by decide, by decide, by decide, decode382⟩, ⟨by decide, by decide, by decide, by decide, decode386⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem dbSlotsSite (e : Env) (a : Args) : CountedSite (e := e) a .dbSlots 478 104 := by
  refine ⟨⟨by decide, by decide, by decide, decode478⟩, rfl, ⟨by decide, by decide, by decide, decode482⟩, by decide,
    ⟨⟨by decide, by decide, by decide, decode486⟩, ⟨by decide, by decide, by decide, decode490⟩, ⟨by decide, by decide, by decide, decode494⟩, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, decode498⟩, ⟨⟨by decide, by decide, by decide, decode500⟩, ⟨by decide, by decide, by decide, by decide, decode504⟩, by decide, by decide⟩,
    by decide, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

end Lantern.Proofs.RISCV64.lantern_node_size

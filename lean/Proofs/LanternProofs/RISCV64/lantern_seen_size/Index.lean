import LanternProofs.RISCV64.lantern_seen_size.Begin

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem placeBranch {e : Env} {a : Args} {off dest : Nat} {path : List Event}
    (p : Point e off path) (x y : Reg) (delta : BitVec 13) (op : bop)
    (hoff : off + 4 ≤ 152) (he : off % 2 = 0) (hw : isRVC (half off) = false)
    (hd : Dec32 p.cursor.m off (br x y delta op))
    (ha : (atOffset e a off).accesses = [])
    (step : cpuStep p.cursor.s (br x y delta op) = { p.cursor.s with pc := e.base + addr dest })
    (hr : Retired e.canRead p.cursor.m p.cursor.s 4 (br x y delta op)) :
    ∃ q : Point e dest (path ++ [atOffset e a off]), ∀ r : Reg, q.cursor.s.reg r = p.cursor.s.reg r := by
  obtain ⟨t⟩ := transition32 p.cursor _ (o' := dest) he hoff hw hd hr
    (by rw [step]) (by rw [step]; exact p.cursor.placed)
  refine ⟨p.advance t rfl ha.symm ?_ ?_, fun r => ?_⟩
  · rw [step]
    exact p.walked.regs
  · rw [step]
  · change t.next.s.reg r = _
    rw [t.cpu, step]
    rfl

def setupOffsets : List Nat := [0, 4, 8, 12, 16, 20, 24]
def indexedOffsets (k : Nat) := setupOffsets ++ [28, 32] ++ loopPath (loopCount k)

structure IndexReady (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  p : Point e 42 (events e a (indexedOffsets (roomKeys m a)))
  keys : p.cursor.s.reg 5 = addr (roomKeys m a)
  bits : p.cursor.s.reg 6 = addr (roomBits m a)
  blocks : p.cursor.s.reg 7 = addr (roomBlocks m a)
  headers : p.cursor.s.reg 28 = addr (roomHeaders m a)
  fixed : p.cursor.s.reg 29 = addr 112
  count : p.cursor.s.reg 30 = addr (indexSlots (roomKeys m a))
  input : p.cursor.s.reg 10 = addr a.room

theorem indexed (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) :
    if roomKeys m a < 2 ^ 31 then Nonempty (IndexReady e m a)
    else Nonempty (Point e 148 (events e a setupOffsets)) := by
  obtain ⟨start⟩ := loadRoomPrefix e m a ha he
  let p16 := start.p
  obtain ⟨p20, h20⟩ := placeWord (a := a) p16 (imm 29 0 112 .ADDI) 29
    (addr 112) (by decide) (by decide) (by decide) (decode16 _ p16.cursor.board)
    rfl (retireAddi _ _ p16.cursor.agree p16.cursor.board 29 0 112) rfl rfl (by decide)
  obtain ⟨p24, h24⟩ := placeWord (a := a) p20 (shift 30 5 31 .SRLI) 30
    (p20.cursor.s.reg 5 >>> (31 : Nat)) (by decide) (by decide) (by decide) (decode20 _ p20.cursor.board)
    rfl (retireSrl _ _ p20.cursor.agree p20.cursor.board 30 5 31) rfl rfl (by decide)
  have upper : p24.cursor.s.reg 30 = 0#64 ↔ roomKeys m a < 2 ^ 31 := by
    rw [h24, putSelf _ _ _ _ (by decide), h20, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 29)]
    change p16.cursor.s.reg 5 >>> (31 : Nat) = _ ↔ _
    rw [show p16.cursor.s.reg 5 = _ from start.keys]
    exact highKeyTest (SeenSize.u64At_lt _ _)
  have hz : p24.cursor.s.reg 0 = 0#64 := rfl
  have hr24 := retireBne _ _ p24.cursor.agree p24.cursor.board 30 0 124
    (by decide) (pcEven p24.cursor (by decide) (by decide))
  by_cases hk : roomKeys m a < 2 ^ 31
  · rw [ite_eq_left hk]
    have step : cpuStep p24.cursor.s (br 30 0 124 .BNE) =
        { p24.cursor.s with pc := e.base + addr 28 } := by
      rw [branchPass _ _ _ _ _ (by
        change decide (p24.cursor.s.reg 30 ≠ p24.cursor.s.reg 0) = false
        rw [hz, upper.mpr hk]
        decide)]
      change { p24.cursor.s with pc := (cpuAdvance p24.cursor.s 4).pc } = _
      rw [advanceAt p24.cursor.pc 4]
    obtain ⟨p28, r28⟩ := placeBranch (a := a) p24 30 0 124 .BNE
      (by decide) (by decide) (by decide) (decode24 _ p24.cursor.board) rfl step hr24
    obtain ⟨p32, h32⟩ := placeWord (a := a) p28 (shift 31 5 1 .SLLI) 31
      (p28.cursor.s.reg 5 <<< (1 : Nat)) (by decide) (by decide) (by decide) (decode28 _ p28.cursor.board)
      rfl (retireSll _ _ p28.cursor.agree p28.cursor.board 31 5 1) rfl rfl (by decide)
    obtain ⟨p34, h34⟩ := placeHalf (a := a) p32 (cLi 30 1) 30
      (addr 1) (by decide) (by decide) (by decide) (by decide) (decode32 _ p32.cursor.board)
      rfl (retireCLi _ _ p32.cursor.agree p32.cursor.board 30 1) rfl rfl (by decide)
    have preserve34 (r : Reg) (h29 : r ≠ 29) (h30 : r ≠ 30) (h31 : r ≠ 31) :
        p34.cursor.s.reg r = p16.cursor.s.reg r := by
      rw [h34, putOther _ _ _ _ _ h30, h32, putOther _ _ _ _ _ h31,
        r28, h24, putOther _ _ _ _ _ h30, h20, putOther _ _ _ _ _ h29]
    have t31 : p34.cursor.s.reg 31 = addr (2 * roomKeys m a) := by
      rw [h34, putOther _ _ _ _ _ (by decide : (31 : Reg) ≠ 30), h32, putSelf _ _ _ _ (by decide),
        r28, h24, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 30),
        h20, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 29)]
      change p16.cursor.s.reg 5 <<< (1 : Nat) = _
      rw [show p16.cursor.s.reg 5 = _ from start.keys, shiftLow, Nat.mul_comm]
    have t30 : p34.cursor.s.reg 30 = addr (2 ^ 0) := by
      rw [h34, putSelf _ _ _ _ (by decide)]
    have fixed : p34.cursor.s.reg 29 = addr 112 := by
      rw [h34, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 30),
        h32, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 31),
        r28, h24, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 30),
        h20, putSelf _ _ _ _ (by decide)]
    obtain ⟨hn, hs⟩ := loopCount_spec hk
    obtain ⟨endLoop, walk, sys, mem, slots, regs⟩ :=
      traverseLoop _ hk _ hn hs 0 _ (Nat.zero_add _) p34.cursor t30 t31
    have hev : loopEvents e.base (p34.cursor.s.reg 2) (loopPath (loopCount (roomKeys m a))) =
        events e a (loopPath (loopCount (roomKeys m a))) := by
      rw [p34.walked.regs.sp]
      apply List.map_congr_left
      intro off ho
      have H : off = 34 ∨ off = 38 ∨ off = 40 := by
        rw [loopPath, List.mem_append, List.mem_flatten] at ho
        rcases ho with ⟨row, hr, ho⟩ | ho
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hr
          simpa only [List.mem_cons, List.mem_nil_iff, or_false] using ho
        · exact Or.inl (List.mem_singleton.mp ho)
      rcases H with rfl | rfl | rfl <;> rfl
    have pref : Prefix e endLoop (events e a (indexedOffsets (roomKeys m a))) := by
      refine ⟨?_, p34.walked.sys.trans sys, ?_⟩
      · intro mf sf tail h
        have hw := walk.prepend h
        rw [hev] at hw
        simpa only [indexedOffsets, roomPrefix, setupOffsets, events, List.map_append, List.append_assoc,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append] using p34.walked.walk hw
      · intro r h5 h6 h7 h28 h29 h30 h31 h10
        exact (regs r h30).trans (p34.walked.regs r h5 h6 h7 h28 h29 h30 h31 h10)
    refine ⟨⟨⟨endLoop, pref, mem.trans p34.memory⟩, ?_, ?_, ?_, ?_, ?_, slots, ?_⟩⟩
    · exact (regs 5 (by decide)).trans (preserve34 5 (by decide) (by decide) (by decide) |>.trans start.keys)
    · exact (regs 6 (by decide)).trans (preserve34 6 (by decide) (by decide) (by decide) |>.trans start.bits)
    · exact (regs 7 (by decide)).trans (preserve34 7 (by decide) (by decide) (by decide) |>.trans start.blocks)
    · exact (regs 28 (by decide)).trans (preserve34 28 (by decide) (by decide) (by decide) |>.trans start.headers)
    · exact (regs 29 (by decide)).trans fixed
    · exact (regs 10 (by decide)).trans (preserve34 10 (by decide) (by decide) (by decide) |>.trans start.input)
  · rw [ite_eq_right hk]
    have step : cpuStep p24.cursor.s (br 30 0 124 .BNE) =
        { p24.cursor.s with pc := e.base + addr 148 } := by
      rw [branchTaken _ _ _ _ _ (by
        change decide (p24.cursor.s.reg 30 ≠ p24.cursor.s.reg 0) = true
        rw [hz]
        exact decide_eq_true (fun h => hk (upper.mp h)))]
      have hpc : p24.cursor.s.pc + (124 : BitVec 13).signExtend 64 = e.base + addr 148 :=
        pcOffset p24.cursor (n := 124)
      rw [hpc]
    obtain ⟨p148, _⟩ := placeBranch (a := a) p24 30 0 124 .BNE
      (by decide) (by decide) (by decide) (decode24 _ p24.cursor.board) rfl step hr24
    exact ⟨p148⟩

end Lantern.Proofs.RISCV64.lantern_seen_size

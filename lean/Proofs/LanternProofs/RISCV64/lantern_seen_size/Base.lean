import LanternProofs.RISCV64.lantern_seen_size.Index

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

def constantOffsets : List Nat := [42, 44, 46, 50, 52, 56]

structure ConstantReady (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  p : Point e 58 (events e a (indexedOffsets (roomKeys m a) ++ constantOffsets))
  bits : p.cursor.s.reg 6 = addr (roomBits m a)
  blocks : p.cursor.s.reg 7 = addr (roomBlocks m a)
  headers : p.cursor.s.reg 28 = addr (roomHeaders m a)
  total : p.cursor.s.reg 29 = addr (initialSize (roomKeys m a))
  input : p.cursor.s.reg 10 = addr a.room

theorem constantSize (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hk : roomKeys m a < 2 ^ 31) (start : IndexReady e m a) :
    Nonempty (ConstantReady e m a) := by
  let p42 := start.p
  obtain ⟨p44, h44⟩ := placeHalf (a := a) p42 (cSll 30 2) 30
    (p42.cursor.s.reg 30 <<< (2 : Nat)) (by decide) (by decide) (by decide) (by decide) (decode42 _ p42.cursor.board)
    rfl (retireCSll _ _ p42.cursor.agree p42.cursor.board 30 2) rfl rfl (by decide)
  obtain ⟨p46, h46⟩ := placeHalf (a := a) p44 (cAddi 30 7) 30
    (p44.cursor.s.reg 30 + addr 7) (by decide) (by decide) (by decide) (by decide) (decode44 _ p44.cursor.board)
    rfl (retireCAddi _ _ p44.cursor.agree p44.cursor.board 30 7) rfl rfl (by decide)
  obtain ⟨p50, h50⟩ := placeWord (a := a) p46 (imm 30 30 (-8) .ANDI) 30
    (p46.cursor.s.reg 30 &&& (-8#64)) (by decide) (by decide) (by decide) (decode46 _ p46.cursor.board)
    rfl (retireAndi _ _ p46.cursor.agree p46.cursor.board 30 30 (-8)) rfl rfl (by decide)
  obtain ⟨p52, h52⟩ := placeHalf (a := a) p50 (cAdd 29 30) 29
    (p50.cursor.s.reg 29 + p50.cursor.s.reg 30) (by decide) (by decide) (by decide) (by decide) (decode50 _ p50.cursor.board)
    rfl (retireCAdd _ _ p50.cursor.agree p50.cursor.board 29 30) rfl rfl (by decide)
  obtain ⟨p56, h56⟩ := placeWord (a := a) p52 (shift 30 5 5 .SLLI) 30
    (p52.cursor.s.reg 5 <<< (5 : Nat)) (by decide) (by decide) (by decide) (decode52 _ p52.cursor.board)
    rfl (retireSll _ _ p52.cursor.agree p52.cursor.board 30 5 5) rfl rfl (by decide)
  obtain ⟨p58, h58⟩ := placeHalf (a := a) p56 (cAdd 29 30) 29
    (p56.cursor.s.reg 29 + p56.cursor.s.reg 30) (by decide) (by decide) (by decide) (by decide) (decode56 _ p56.cursor.board)
    rfl (retireCAdd _ _ p56.cursor.agree p56.cursor.board 29 30) rfl rfl (by decide)
  have keep (r : Reg) (h29 : r ≠ 29) (h30 : r ≠ 30) : p58.cursor.s.reg r = p42.cursor.s.reg r := by
    rw [h58, putOther _ _ _ _ _ h29, h56, putOther _ _ _ _ _ h30, h52, putOther _ _ _ _ _ h29,
      h50, putOther _ _ _ _ _ h30, h46, putOther _ _ _ _ _ h30, h44, putOther _ _ _ _ _ h30]
  have slots : p50.cursor.s.reg 30 = addr (indexBytes (roomKeys m a)) := by
    rw [h50, putSelf _ _ _ _ (by decide), h46, putSelf _ _ _ _ (by decide),
      h44, putSelf _ _ _ _ (by decide), show p42.cursor.s.reg 30 = _ from start.count, shiftLow,
      ← BitVec.ofNat_add]
    exact roundedIndex hk
  have keyBytes : p56.cursor.s.reg 30 = addr (roomKeys m a * 32) := by
    rw [h56, putSelf _ _ _ _ (by decide), h52, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 29),
      h50, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 30),
      h46, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 30),
      h44, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 30),
      show p42.cursor.s.reg 5 = _ from start.keys, shiftLow]
  have total56 : p56.cursor.s.reg 29 = addr (112 + indexBytes (roomKeys m a)) := by
    rw [h56, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 30), h52, putSelf _ _ _ _ (by decide),
      slots, h50, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 30),
      h46, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 30),
      h44, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 30),
      show p42.cursor.s.reg 29 = _ from start.fixed, ← BitVec.ofNat_add]
  have total : p58.cursor.s.reg 29 = addr (initialSize (roomKeys m a)) := by
    rw [h58, putSelf _ _ _ _ (by decide), total56, keyBytes, ← BitVec.ofNat_add]
    rfl
  let out : Point e 58 (events e a (indexedOffsets (roomKeys m a) ++ constantOffsets)) :=
    ⟨p58.cursor, by simpa only [events, constantOffsets, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_assoc] using p58.walked, p58.memory⟩
  exact ⟨⟨out, (keep 6 (by decide) (by decide)).trans start.bits,
    (keep 7 (by decide) (by decide)).trans start.blocks,
    (keep 28 (by decide) (by decide)).trans start.headers, total,
    (keep 10 (by decide) (by decide)).trans start.input⟩⟩

end Lantern.Proofs.RISCV64.lantern_seen_size

import LanternProofs.RISCV64.lantern_seen_size.Points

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

theorem placeWord {e : Env} {a : Args} {off : Nat} {path : List Event} (p : Point e off path)
    (i : instruction) (reg : Reg) (v : Addr) (hoff : off + 4 ≤ 152) (he : off % 2 = 0)
    (hw : isRVC (half off) = false) (hd : Dec32 p.cursor.m off i)
    (hs : cpuStep p.cursor.s i = cpuPut (cpuAdvance p.cursor.s 4) reg v)
    (hr : Retired e.canRead p.cursor.m p.cursor.s 4 i) (hret : isRetIns i = false)
    (ha : accesses p.cursor.s i = (atOffset e a off).accesses)
    (hreg : reg = 5 ∨ reg = 6 ∨ reg = 7 ∨ reg = 28 ∨ reg = 29 ∨ reg = 30 ∨ reg = 31 ∨ reg = 10) :
    ∃ q : Point e (off + 4) (path ++ [atOffset e a off]),
      q.cursor.s = cpuPut (cpuAdvance p.cursor.s 4) reg v := by
  obtain ⟨t⟩ := transition32 p.cursor i (o' := off + 4) he hoff hw hd hr
    (by rw [hs, cpuPut_pc]; exact advanceAt p.cursor.pc 4)
    (by rw [hs, cpuPut_mem, cpuAdvance_mem]; exact p.cursor.placed)
  exact ⟨p.advance t hret ha (hs.symm ▸ p.walked.regs.put 4 _ _ hreg)
    (by rw [hs, cpuPut_mem, cpuAdvance_mem]), t.cpu.trans hs⟩

theorem placeHalf {e : Env} {a : Args} {off : Nat} {path : List Event} (p : Point e off path)
    (i : instruction) (reg : Reg) (v : Addr) (hoff : off + 2 ≤ 152) (he : off % 2 = 0)
    (hroom : off + 4 ≤ 152 ∨ off % 4 = 2) (hw : isRVC (half off) = true) (hd : Dec16 p.cursor.m off i)
    (hs : cpuStep p.cursor.s i = cpuPut (cpuAdvance p.cursor.s 2) reg v)
    (hr : Retired e.canRead p.cursor.m p.cursor.s 2 i) (hret : isRetIns i = false)
    (ha : accesses p.cursor.s i = (atOffset e a off).accesses)
    (hreg : reg = 5 ∨ reg = 6 ∨ reg = 7 ∨ reg = 28 ∨ reg = 29 ∨ reg = 30 ∨ reg = 31 ∨ reg = 10) :
    ∃ q : Point e (off + 2) (path ++ [atOffset e a off]),
      q.cursor.s = cpuPut (cpuAdvance p.cursor.s 2) reg v := by
  obtain ⟨t⟩ := transition16 p.cursor i (o' := off + 2) he hoff hroom hw hd hr
    (by rw [hs, cpuPut_pc]; exact advanceAt p.cursor.pc 2)
    (by rw [hs, cpuPut_mem, cpuAdvance_mem]; exact p.cursor.placed)
  exact ⟨p.advance t hret ha (hs.symm ▸ p.walked.regs.put 2 _ _ hreg)
    (by rw [hs, cpuPut_mem, cpuAdvance_mem]), t.cpu.trans hs⟩

def roomPrefix (e : Env) (a : Args) := events e a [0, 4, 8, 12]

structure RoomLoaded (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  p : Point e 16 (roomPrefix e a)
  keys : p.cursor.s.reg 5 = addr (roomKeys m a)
  bits : p.cursor.s.reg 6 = addr (roomBits m a)
  blocks : p.cursor.s.reg 7 = addr (roomBlocks m a)
  headers : p.cursor.s.reg 28 = addr (roomHeaders m a)
  input : p.cursor.s.reg 10 = addr a.room

theorem loadRoomPrefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) : Nonempty (RoomLoaded e m a) := by
  let p0 := enter e m a ha
  have in0 : p0.cursor.s.reg 10 = addr a.room := ha.2.argRegs 0 (by simp [argsList])
  obtain ⟨p4, h4⟩ := loadAt e m a ha he p0 5 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (decode0 _ p0.cursor.board) rfl (by decide) in0
  have in4 : p4.cursor.s.reg 10 = addr a.room := by
    rw [h4, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5)]
    exact in0
  obtain ⟨p8, h8⟩ := loadAt e m a ha he p4 6 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (decode4 _ p4.cursor.board) rfl (by decide) in4
  have in8 : p8.cursor.s.reg 10 = addr a.room := by
    rw [h8, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 6)]
    exact in4
  obtain ⟨p12, h12⟩ := loadAt e m a ha he p8 7 16 (by decide) (by decide) (by decide)
    (by decide) (by decide) (decode8 _ p8.cursor.board) rfl (by decide) in8
  have in12 : p12.cursor.s.reg 10 = addr a.room := by
    rw [h12, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 7)]
    exact in8
  obtain ⟨p16, h16⟩ := loadAt e m a ha he p12 28 24 (by decide) (by decide) (by decide)
    (by decide) (by decide) (decode12 _ p12.cursor.board) rfl (by decide) in12
  refine ⟨⟨p16, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [h16, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 28), h12,
      putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 7), h8, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6), h4]
    exact putSelf _ _ _ _ (by decide)
  · rw [h16, putOther _ _ _ _ _ (by decide : (6 : Reg) ≠ 28), h12,
      putOther _ _ _ _ _ (by decide : (6 : Reg) ≠ 7), h8]
    exact putSelf _ _ _ _ (by decide)
  · rw [h16, putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 28), h12]
    exact putSelf _ _ _ _ (by decide)
  · rw [h16]
    exact putSelf _ _ _ _ (by decide)
  · rw [h16, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 28)]
    exact in12

end Lantern.Proofs.RISCV64.lantern_seen_size

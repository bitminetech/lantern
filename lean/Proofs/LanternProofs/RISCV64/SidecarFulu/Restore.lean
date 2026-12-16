import LanternProofs.RISCV64.SidecarFulu.Stack
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)
theorem restoreOnce {g base l frame orig sm s} (h : Active g base l sm s)
    (ha : FrameEntry g base l frame orig) (hs : s.reg 2#5 = addr frame)
    (hsv : SavedFrame orig frame 11 s) (j : Fin 11)
    (hp : s.pc = base + addr (112+2*j.val)) :
    ∃ u f, stepScalar.run sm = .ok (some (restoreInstr j)) u ∧ Active g base l u f ∧
      f.pc = base + addr (112+2*(j.val+1)) ∧ f.mem = s.mem ∧
      (∀ r, f.reg r = if r = savedRegister j then orig.reg r else s.reg r) ∧
      Segment sm s u f [stackRow base frame (112+2*j.val) (8*(4+j.val)) false] := by
  let k := 8*(4+j.val)
  let j' : Fin 11 := j
  let i := restoreInstr j
  let f := cpuStep s i
  obtain ⟨hc, hz, hal, hfit, him⟩ := restoreWordAt g l j
  have hb : s.reg 2#5 + (BitVec.ofNat 6 (4+j.val) +++ 0#3).zeroExtend 64 = addr (frame+k) := by
    unfold savedIndex at him
    rw [him, hs, frameAddr]
  unfold savedIndex at hfit
  have hwin := ha.room.offset hfit
  rw [frameAddr] at hwin
  have ha₈ : (addr (frame+k)).toNat % 8 = 0 := by
    have ht := stepSlotFits ha.fits hfit
    have hn : frame+k < 2^64 := by unfold Fits at ht; omega
    have hh := ha.aligned
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; unfold k; omega

  have hm : f.mem = s.mem := by
    change (cpuPut (cpuAdvance s 2) (savedRegister j) _).mem = _
    rw [cpuPut_mem,cpuAdvance_mem]
  have hload : Loaded g base l f := fun x hx => by rw [hm]; exact h.loaded x hx
  obtain ⟨u, hr, hu, hsys⟩ := h.step16 hp hz hal hc (restoreDecoded sm h.board g l j)
    (retireLoadSlot sm s h.board h.view _ (savedRegister j') (hb ▸ hwin) (hb ▸ ha₈)) hload
  refine ⟨u, f, hr, hu, ?_, hm, ?_, ?_⟩
  · change (cpuPut (cpuAdvance s 2) (savedRegister j) _).pc = _
    rw [cpuPut_pc,cpuAdvance_pc,hp,pcAdvance]
    congr 1
  · have hval : read64Mem s.mem (addr (frame+k)) = orig.reg (savedRegister j') :=
      hsv j' j.isLt
    intro r
    change (cpuPut (cpuAdvance s 2) (savedRegister j')
      (read64Mem s.mem (s.reg 2#5 + (BitVec.ofNat 6 (4+j.val) +++ 0#3).zeroExtend 64))).reg r = _
    rw [cpuPut_reg, hb, hval]
    by_cases hz : r = 0
    · subst r
      have hn : (0 : Reg) ≠ savedRegister j' := by
        have hh : ∀ j : Fin 11, (0 : Reg) ≠ savedRegister j := by decide
        exact hh j'
      rw [ite_eq_left rfl, ite_eq_right hn]
      rfl
    · rw [ite_eq_right hz]
      by_cases hr : r = savedRegister j'
      · rw [ite_eq_left hr, ite_eq_left hr, hr]
      · rw [ite_eq_right hr, ite_eq_right hr, cpuAdvance_reg]


  · have seg := Segment.one (s := s) hr hu hsys rfl rfl
    have ev : mkEvent s (restoreInstr j) = stackRow base frame (112+2*j.val) (8*(4+j.val)) false := by
      change Event.mk s.pc (s.reg 2#5) [⟨false,s.reg 2#5 + addr (8*(BitVec.ofNat 6 (4+j.val)).toNat),8⟩] none = _
      have size : 4+j.val < 2^6 := by omega
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt size,hp,hs,frameAddr];rfl
    rw [ev] at seg
    exact seg
def restoreEvents (base : Addr) (frame : Nat) : Nat → List Event
  | 0 => []
  | n+1 => restoreEvents base frame n ++ [stackRow base frame (112+2*n) (8*(4+n)) false]

theorem restoreFrame {g base l frame orig sm s} (ha : FrameEntry g base l frame orig)
    (h : Active g base l sm s) (hsp : s.reg 2#5 = addr frame) (hsv : SavedFrame orig frame 11 s)
    (hp : s.pc = base+addr (112)) (n : Nat) (hn : n ≤ 11) :
    ∃ u f, Active g base l u f ∧
      f.pc = base+addr (112+2*n) ∧ f.mem = s.mem ∧
      (∀ r, f.reg r = if ∃ j : Fin 11, j.val < n ∧ r = savedRegister j
        then orig.reg r else s.reg r) ∧ Segment sm s u f (restoreEvents base frame n) := by
  classical
  induction n with
  | zero =>
    refine ⟨sm, s, h, by simpa using hp, rfl, ?_, ⟨.refl _,fun _ _ _ ht => ht⟩⟩
    intro r
    rw [ite_eq_right (fun ⟨j,hj,_⟩ => (Nat.not_lt_zero _ hj).elim)]
  | succ n ih =>
    obtain ⟨v, t, ht, hpc, hm, hg, ho⟩ := ih (by omega)
    have hsp' : t.reg 2#5 = addr frame := by
      rw [hg, ite_eq_right, hsp]
      rintro ⟨j, _, hj⟩
      have hh : ∀ j : Fin 11, (2#5 : Reg) ≠ savedRegister j := by decide
      exact hh _ hj
    have hsv' : SavedFrame orig frame 11 t := fun j h => by rw [hm]; exact hsv _ h
    let j : Fin 11 := ⟨n, by omega⟩
    obtain ⟨u, f, _, hu, hpf, hmf, hgf, hof⟩ := restoreOnce ht ha hsp' hsv' j hpc
    refine ⟨u, f, hu, hpf,
      hmf.trans hm, ?_, ho.join hof⟩
    intro r
    rw [hgf]
    by_cases h₁ : r = savedRegister j
    · rw [ite_eq_left h₁, ite_eq_left]
      exact ⟨j, by dsimp [j]; omega, h₁⟩
    · rw [ite_eq_right h₁, hg]
      by_cases h₂ : ∃ k : Fin 11, k.val < n ∧ r = savedRegister k
      · rw [ite_eq_left h₂, ite_eq_left (by obtain ⟨k,hk,hh⟩ := h₂; exact ⟨k, by omega, hh⟩)]
      · rw [ite_eq_right h₂, ite_eq_right]
        rintro ⟨k,hk,hh⟩
        by_cases hk' : k.val < n
        · exact h₂ ⟨k,hk',hh⟩
        · have hh' : k = j := Fin.ext (by dsimp [j]; omega)
          subst k
          exact h₁ hh

end Lantern.Proofs.RISCV64.SidecarFulu

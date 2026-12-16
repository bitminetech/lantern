import LanternProofs.RISCV64.SidecarFulu.Frame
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
theorem openStack {g base l frame sm s} (h : Active g base l sm s) (he : FrameEntry g base l frame s)
    (hp : s.pc = base) :
    ∃ u f, stepScalar.run sm = .ok (some (adjustFrame 56#6)) u ∧ Active g base l u f ∧
      f.pc = base+2#64 ∧ f.reg 2#5 = addr frame ∧ f.mem = s.mem ∧
      (∀ r, r ≠ 2#5 → f.reg r = s.reg r) ∧
      Segment sm s u f [row base (addr (frame+128)) 0] := by
  have hp' : s.pc = base + addr 0 := hp.trans (BitVec.add_zero _).symm

  obtain ⟨u,hr,hu,hsys⟩ := h.step16 hp' (i := i0) (by change 2 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte]) (deci0 sm h.board g _ _) (retireAdjustFrame sm s h.board h.view 56#6) h.loaded
  let f := cpuStep s (adjustFrame 56#6)
  refine ⟨u, f, hr, hu, ?_, ?_, rfl, ?_, ?_⟩
  · change s.pc + 2#64 = _;rw [hp]
  · have hnum : addr (frame+128) + (-128#64) = addr frame := by
      rw [← frameAddr, BitVec.add_assoc, show addr 128 + (-128#64) = 0#64 by decide, BitVec.add_zero]
    change (cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5+(-128#64))).reg 2#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, he.sp, hnum]
  · intro r hr
    change (cpuPut (cpuAdvance s 2) 2#5 _).reg r = _
    rw [cpuPut_reg]
    by_cases h₀ : r = 0
    · subst r; rfl
    · rw [ite_eq_right h₀, ite_eq_right hr, cpuAdvance_reg]

  · have seg := Segment.one (s := s) hr hu hsys rfl rfl
    have ev : mkEvent s i0 = row base (addr (frame+128)) 0 := by
      change Event.mk s.pc (s.reg 2#5) [] none = _
      rw [hp',he.sp];rfl
    rw [ev] at seg
    exact seg
def saveEvents (base : Addr) (frame : Nat) : (n : Nat) → n ≤ 11 → List Event
  | 0, _ => []
  | n+1, h => saveEvents base frame n (by omega) ++
      [stackRow base frame (2+2*n) (8*savedIndex ⟨n, by omega⟩) true]

theorem storeAt {g base l frame start sm s} (ha : FrameEntry g base l frame start)
    (h : Active g base l sm s) (hf : s.reg 2#5 = addr frame) (j : Fin 11)
    (hp : s.pc = base + addr (2+2*j.val)) :
    ∃ u f, stepScalar.run sm = .ok (some (saveInstr j)) u ∧ Active g base l u f ∧
      f.pc = base + addr (2+2*(j.val+1)) ∧ (∀ r, f.reg r = s.reg r) ∧
      f.mem = store64Mem s.mem (addr (frame+8*savedIndex j)) (s.reg (savedRegister j)) ∧
      Segment sm s u f [stackRow base frame (2+2*j.val) (8*savedIndex j) true] := by
  obtain ⟨hc, hz, hal, hs, him⟩ := saveWordAt g l j
  let k := 8*savedIndex j
  let f := cpuStep s (saveInstr j)
  have haddr : s.reg 2#5 + (BitVec.ofNat 6 (savedIndex j) +++ 0#3).zeroExtend 64 = addr (frame+k) := by
    rw [him, hf, frameAddr]
  have hfw : RAMWindow (addr (frame+k)) 8 := by
    have hh := ha.room.offset hs
    rwa [frameAddr] at hh
  have hfa : (addr (frame+k)).toNat % 8 = 0 := by
    have ht : frame+k < 2^64 := by have := ha.fits; unfold Fits at *; omega
    have hh := ha.aligned
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
    unfold k
    omega
  have hmem : f.mem = store64Mem s.mem (addr (frame+k)) (s.reg (savedRegister j)) := by
    change store64Mem s.mem (s.reg 2#5 + (BitVec.ofNat 6 (savedIndex j) +++ 0#3).zeroExtend 64) _ = _
    rw [haddr]
  have hload : Loaded g base l f := by
    intro i hi
    rw [hmem, store64Mem_outside _ _ _ (stepSlotFits ha.fits hs)]
    · exact h.loaded i hi
    · intro hh
      exact (ha.imageApart _ (stepSlotInside hs hh)).2 (imageOffset h.windowCode hi)
  have hr := retireSaveSlot sm s h.board h.view _ (savedRegister j) (haddr ▸ hfw) (haddr ▸ hfa)

  obtain ⟨u, hu, hstate, hsys⟩ := h.step16 hp hz hal hc (saveDecoded sm h.board g l j) hr hload
  refine ⟨u, f, hu, hstate, ?_, fun _ => rfl, hmem, ?_⟩
  · change s.pc + addr 2 = _
    rw [hp, pcAdvance]
    congr 1

  · have seg := Segment.one (s := s) hu hstate hsys rfl rfl
    have ev : mkEvent s (saveInstr j) = stackRow base frame (2+2*j.val) (8*savedIndex j) true := by
      change Event.mk s.pc (s.reg 2#5) [⟨true,s.reg 2#5 + addr (8*(BitVec.ofNat 6 (savedIndex j)).toNat),8⟩] none = _
      have size : savedIndex j < 2^6 := by unfold savedIndex;omega
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt size,hp,hf,frameAddr];rfl
    rw [ev] at seg
    exact seg

theorem readStackWord (m : Memory) (base : Nat) (v : Addr) (hf : Fits base 8) :
    read64Mem (store64Mem m (addr base) v) (addr base) = v := by
  rw [read64Mem_eq_ofNat_u64At _ _ hf, u64At_store64Mem _ _ _ hf]
  exact BitVec.ofNat_toNat 64 v

theorem readOtherWord (m : Memory) (base slot : Nat) (v : Addr) (hf : Fits base 8) (hg : Fits slot 8)
    (hap : Apart base 8 slot 8) :
    read64Mem (store64Mem m (addr slot) v) (addr base) = read64Mem m (addr base) := by
  rw [read64Mem_eq_ofNat_u64At _ _ hf, read64Mem_eq_ofNat_u64At _ _ hf]

  congr 1
  apply u64_same (off := 0) hf _ (by decide)
  intro q hq
  apply store64Mem_outside _ _ _ hg
  unfold Within at *
  unfold Apart at hap
  omega

theorem saveFrame {g base l frame start sm s} (ha : FrameEntry g base l frame start)
    (h : Active g base l sm s) (hf : s.reg 2#5 = addr frame) (n : Nat) (hn : n ≤ 11)
    (hp : s.pc = base+2#64) :
    ∃ u t, Active g base l u t ∧
      t.pc = base + addr (2+2*n) ∧ (∀ r, t.reg r = s.reg r) ∧ SavedFrame s frame n t ∧
      (∀ q, ¬Within frame 128 q → t.mem q = s.mem q) ∧ Segment sm s u t (saveEvents base frame n hn) := by
  induction n with
  | zero => exact ⟨sm, s, h, hp, fun _ => rfl, fun _ hh => (Nat.not_lt_zero _ hh).elim,
      fun _ _ => rfl, ⟨.refl _,fun _ _ _ ht => ht⟩⟩
  | succ n ih =>
    obtain ⟨u, f, hact, hpc, hreg, hs, hm, ho⟩ := ih (by omega)
    let j : Fin 11 := ⟨n, by omega⟩
    obtain ⟨v, t, _, hact', hpc', hregs, hmem, hobs⟩ := storeAt ha hact ((hreg _).trans hf) j hpc
    refine ⟨v, t, hact', hpc',
      fun r => (hregs r).trans (hreg r), ?_, ?_, ho.join hobs⟩
    · intro k hk
      have hfit := stepSlotFits ha.fits (saveWordAt g l j).2.2.2.1
      by_cases hkj : k = j
      · subst k
        rw [hmem, readStackWord _ _ _ hfit, hreg]
      · rw [hmem, readOtherWord _ _ _ _ (stepSlotFits ha.fits (saveWordAt g l k).2.2.2.1) hfit]
        · exact hs k (by have hk' : k.val ≠ n := fun hw => hkj (Fin.ext hw); omega)
        · exact (savedIndexDistinct k j hkj).elim
            (fun h => .inl (by omega)) (fun h => .inr (by omega))
    · intro q hq
      have h := (saveWordAt g l j).2.2.2.1
      rw [hmem, store64Mem_outside _ _ _ (stepSlotFits ha.fits h)]
      · exact hm q hq
      · exact fun hx => hq (stepSlotInside h hx)

end Lantern.Proofs.RISCV64.SidecarFulu

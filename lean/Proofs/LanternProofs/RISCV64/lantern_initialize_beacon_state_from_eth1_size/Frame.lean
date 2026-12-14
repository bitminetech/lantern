import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.FrameMemory

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 4000000

theorem regPutSame (s : CPU) (r : Reg) (v : Addr) (h : r ≠ 0) :
    (cpuPut s r v).reg r = v := by
  rw [cpuPut_reg, ite_eq_right h, ite_eq_left rfl]

theorem regPutOther (s : CPU) (d r : Reg) (v : Addr) (h : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  by_cases hz : r = 0
  · subst r
    simp [CPU.reg]
  · rw [cpuPut_reg, ite_eq_right hz, ite_eq_right h]

theorem pcNext (b : Addr) (x k : Nat) : b + addr x + addr k = b + addr (x+k) := by
  rw [BitVec.add_assoc]
  exact congrArg (b+·) (BitVec.ofNat_add _ _).symm

theorem slotDisplacement (k : Fin 11) :
    ((BitVec.ofNat 6 (k.val+2) +++ 0#3).zeroExtend 64) = addr (8*(k.val+2)) := by
  decide +revert

def prologueEvents (e : Env) (n : Nat) : List Event :=
  [instructionEvent e 0 (e.cpu.reg 2) []] ++
    (List.range n).map fun j => instructionEvent e (2*(j+1)) (frameBase e)
      [⟨true, frameSlot e (8*(j+2)), 8⟩]

structure FramePrefix (e : Env) (p : Preset) (n : Nat) where
  cursor : Cursor e p (2*(n+1))
  events : List Event
  run : Chunk e.canRead e.sail e.cpu cursor.sail cursor.cpu events
  seen : events = prologueEvents e n
  sp : cursor.cpu.reg 2 = frameBase e
  outside : ∀ q, ¬stack e q → cursor.cpu.mem q = e.cpu.mem q
  regs : ∀ r, r ≠ 2 → cursor.cpu.reg r = e.cpu.reg r
  saved : ∀ j < n, read64Mem cursor.cpu.mem (frameSlot e (8*(j+2))) = e.cpu.reg (frameReg j)

theorem enterFrame {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    Nonempty (FramePrefix e a.preset 0) := by
  have hp : e.cpu.pc = e.base + addr 0 := by
    have h := ha.2.pc
    rwa [ha.1.offset] at h
  let s : Cursor e a.preset 0 := ⟨e.sail, e.cpu, ha.1.board ▸ ha.2.board, ha.1.view ▸ ha.2.view,
    ha.1.placed ▸ ha.2.placed, hp, SystemRegistersAgree.refl e.sail⟩
  have hm : compressed 0 0x7159 (cAdjust 0x39) ∈ program a.preset := by
    apply List.mem_append_left
    exact List.mem_cons_self
  let c := compressed 0 0x7159 (cAdjust 0x39)
  have hr : Retired e.canRead s.sail s.cpu 2 (cAdjust 0x39) :=
    retireAdjustFrame s.sail s.cpu s.board s.view _
  have hpc : (cpuStep s.cpu (cAdjust 0x39)).pc = e.base + addr 2 := by
    change (cpuPut (cpuAdvance s.cpu 2) 2 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, s.pc, pcNext]
  have hmem : (cpuStep s.cpu (cAdjust 0x39)).mem = s.cpu.mem := cpuPut_mem _ _ _
  obtain ⟨d, hd, hrun⟩ := s.advance (r := c) hr hm (by decide) hpc (hmem.symm ▸ s.placed)
  change Nonempty (FramePrefix e a.preset 0)
  have hentry : s.cpu = e.cpu := rfl
  refine ⟨⟨d, [observed e.cpu (cAdjust 0x39)], ?_, ?_, ?_, ?_, ?_, fun j hj => (Nat.not_lt_zero _ hj).elim⟩⟩
  · rw [← hentry]
    exact hrun
  · rw [← hentry, s.event rfl (ac := []) rfl]
    rfl
  · rw [hd]
    change (cpuPut (cpuAdvance s.cpu 2) 2 _).reg 2 = _
    rw [regPutSame _ _ _ (by decide), hentry]
    change e.cpu.reg 2 + ((57#6 +++ 0#4).signExtend 64) = e.cpu.reg 2 - 112
    rw [show (57#6 +++ 0#4).signExtend 64 = -(112#64) by decide]
    bv_omega
  · intro q _
    rw [hd]
    change (cpuStep s.cpu (cAdjust 0x39)).mem q = _
    rw [hmem,hentry]
  · intro r hr'
    rw [hd]
    change (cpuPut (cpuAdvance s.cpu 2) 2 _).reg r = _
    rw [regPutOther _ _ _ _ hr', cpuAdvance_reg, hentry]

theorem saveSlot {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) (k : Fin 11) (f : FramePrefix e a.preset k.val) :
    Nonempty (FramePrefix e a.preset (k.val+1)) := by
  obtain ⟨r, hr, hoff, hw, hi⟩ := slotDecoded a.preset k
  let s := f.cursor.reindex hoff.symm
  let off := 8*(k.val+2)
  let imm := BitVec.ofNat 6 (k.val+2)
  let g := frameReg k.val
  let ins := cSave imm g
  have hk := k.isLt
  have hmemoff : s.cpu.reg 2#5 + (imm +++ 0#3).zeroExtend 64 = frameSlot e off := by
    rw [slotDisplacement k]
    change f.cursor.cpu.reg 2 + addr off = _
    rw [f.sp]
    rfl
  have hfit : off ≤ 104 := by unfold off; omega
  have ⟨hwin, hal⟩ := slotRAMAndAlign ha hfit (by unfold off; omega)
  have hret : Retired e.canRead s.sail s.cpu r.width r.ins := by
    rw [hw, hi]
    exact retireSaveSlot s.sail s.cpu s.board s.view imm g (hmemoff.symm ▸ hwin) (hmemoff.symm ▸ hal)
  have hnret : isRetIns r.ins = false := by rw [hi]; rfl
  have hp : (cpuStep s.cpu r.ins).pc = e.base + addr (2*(k.val+1+1)) := by
    rw [hi]
    change s.cpu.pc + addr 2 = _
    rw [s.pc, pcNext, hoff, show 2*(k.val+1)+2 = 2*(k.val+1+1) by omega]
  have hm : (cpuStep s.cpu r.ins).mem = store64Mem s.cpu.mem (frameSlot e off) (s.cpu.reg g) := by
    rw [hi]
    change store64Mem s.cpu.mem (s.cpu.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.cpu.reg g) = _
    rw [hmemoff]
  have hout : ∀ q, ¬stack e q → (cpuStep s.cpu r.ins).mem q = s.cpu.mem q := by
    intro q h
    rw [hm]
    exact frameStoreOutside ha _ hfit _ _ h
  obtain ⟨d, hd, hrun⟩ := s.advance hret hr hnret hp (placedOfOutside ha s.placed hout)
  have hreg r' : d.cpu.reg r' = s.cpu.reg r' := by rw [hd, hi]; rfl
  have hgreg : g ≠ 2 := by
    have ht (j : Fin 11) : frameReg j.val ≠ 2 := by decide +revert
    exact ht k
  refine ⟨⟨d, f.events ++ [observed s.cpu r.ins], f.run.append hrun, ?_, (hreg 2).trans f.sp, ?_,
    fun r' hr' => (hreg r').trans (f.regs r' hr'), ?_⟩⟩
  · have hs : s.cpu.reg 2 = frameBase e := f.sp
    have ha' : accesses s.cpu r.ins = [⟨true,frameSlot e off,8⟩] := by
      rw [hi]
      change [DataAccess.mk true (s.cpu.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8] = _
      rw [hmemoff]
    rw [f.seen, s.event hs ha', hoff]
    simp only [prologueEvents, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    rfl
  · intro q hq
    rw [hd, hout q hq]
    exact f.outside q hq
  · intro j hj
    rw [hd, hm]
    by_cases h : j = k.val
    · subst j
      exact (readOwnSlot ha hfit s.cpu.mem (s.cpu.reg g)).trans (f.regs _ hgreg)
    · have hj' : j < k.val := by omega
      have hdj : 8*(j+2) ≤ 104 := by omega
      have hsep : off+8 ≤ 8*(j+2) ∨ 8*(j+2)+8 ≤ off := by unfold off; omega
      rw [readOtherSlot ha hfit hdj hsep]
      exact f.saved _ hj'

theorem saveSlots {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (n : Nat) (hn : n ≤ 11) :
    Nonempty (FramePrefix e a.preset n) := by
  induction n with
  | zero => exact enterFrame ha
  | succ n ih =>
    obtain ⟨s⟩ := ih (by omega)
    exact saveSlot ha ⟨n, by omega⟩ s

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

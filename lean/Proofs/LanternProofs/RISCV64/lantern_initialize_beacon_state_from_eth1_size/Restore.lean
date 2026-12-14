import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Frame

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 6000000

theorem suffixRow (p : Preset) (k : Nat) (hk : k < suffix.length) :
    let r := suffix[k]
    { r with offset := bodyOffset p r.offset } ∈ program p := by
  dsimp
  apply List.mem_append_right
  apply List.mem_map.mpr
  exact ⟨suffix[k], List.mem_append_right _ (List.mem_of_getElem (l := suffix) rfl), rfl⟩

theorem restoreDecoded (p : Preset) (k : Fin 11) :
    ∃ r ∈ program p, r.offset = bodyOffset p (176+2*k.val) ∧ r.width = 2 ∧
      r.ins = cLoad (BitVec.ofNat 6 (k.val+2)) (frameReg k.val) := by
  have hf : k.val < suffix.length := Nat.lt_of_lt_of_le k.isLt (by decide)
  let row := suffix[k.val]
  refine ⟨{ row with offset := bodyOffset p row.offset }, suffixRow p k.val hf, ?_, ?_, ?_⟩
  all_goals
    obtain ⟨k, hk⟩ := k
    have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem suffixIncrement (p : Preset) (k : Nat) (hk : 2 ≤ k) :
    bodyOffset p k + 2 = bodyOffset p (k+2) := by
  cases p <;> simp [bodyOffset] <;> omega

def keptReg (r : Reg) : Prop := r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27

structure RestoreReady (e : Env) (s : CPU) : Prop where
  sp : s.reg 2 = frameBase e
  saved : ∀ j < 11, read64Mem s.mem (frameSlot e (8*(j+2))) = e.cpu.reg (frameReg j)
  kept : ∀ r, keptReg r → s.reg r = e.cpu.reg r

def restoreEvents (e : Env) (p : Preset) (n : Nat) : List Event :=
  (List.range n).map fun j => instructionEvent e (bodyOffset p (176+2*j)) (frameBase e)
    [⟨false, frameSlot e (8*(j+2)), 8⟩]

def epilogueEvents (e : Env) (p : Preset) : List Event :=
  restoreEvents e p 11 ++ [instructionEvent e (bodyOffset p 198) (frameBase e) []] ++
    [instructionEvent e (bodyOffset p 200) (e.cpu.reg 2) []]

structure RestorePrefix (e : Env) (p : Preset) (s : Cursor e p (bodyOffset p 176)) (n : Nat) where
  cursor : Cursor e p (bodyOffset p (176+2*n))
  events : List Event
  run : Chunk e.canRead s.sail s.cpu cursor.sail cursor.cpu events
  seen : events = restoreEvents e p n
  sameMemory : cursor.cpu.mem = s.cpu.mem
  unchanged : ∀ r, (∀ j < n, r ≠ frameReg j) → cursor.cpu.reg r = s.cpu.reg r
  restored : ∀ j < n, cursor.cpu.reg (frameReg j) = e.cpu.reg (frameReg j)

theorem restoreSlot {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cursor e a.preset (bodyOffset a.preset 176)} (he : RestoreReady e s.cpu)
    (k : Fin 11) (f : RestorePrefix e a.preset s k.val) :
    Nonempty (RestorePrefix e a.preset s (k.val+1)) := by
  obtain ⟨r, hr, hoff, hw, hi⟩ := restoreDecoded a.preset k
  let c := f.cursor.reindex hoff.symm
  let off := 8*(k.val+2)
  let imm := BitVec.ofNat 6 (k.val+2)
  let g := frameReg k.val
  have hk := k.isLt
  have hsp : c.cpu.reg 2 = frameBase e := by
    rw [show c.cpu = f.cursor.cpu from rfl, f.unchanged 2, he.sp]
    intro j hj
    have ht (i : Fin 11) : (2 : Reg) ≠ frameReg i.val := by decide +revert
    exact ht ⟨j, by omega⟩
  have hmemoff : c.cpu.reg 2#5 + (imm +++ 0#3).zeroExtend 64 = frameSlot e off := by
    rw [slotDisplacement k]
    change c.cpu.reg 2 + addr off = _
    rw [hsp]
    rfl
  have hfit : off ≤ 104 := by unfold off; omega
  have ⟨hwin, hal⟩ := slotRAMAndAlign ha hfit (by unfold off; omega)
  have hperm := slotReadPerm ha hfit
  have hret : Retired e.canRead c.sail c.cpu r.width r.ins := by
    rw [hw, hi]
    exact retireLoadSlot c.sail c.cpu c.board c.view imm g
      (hmemoff.symm ▸ hwin) (hmemoff.symm ▸ hal) (hmemoff.symm ▸ hperm)
  have hnret : isRetIns r.ins = false := by rw [hi]; rfl
  have hp : (cpuStep c.cpu r.ins).pc = e.base + addr (bodyOffset a.preset (176+2*(k.val+1))) := by
    rw [hi]
    change (cpuPut (cpuAdvance c.cpu 2) _ _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, c.pc, pcNext, hoff, suffixIncrement _ _ (by omega),
      show 176+2*k.val+2 = 176+2*(k.val+1) by omega]
  have hm : (cpuStep c.cpu r.ins).mem = c.cpu.mem := by
    rw [hi]
    change (cpuPut (cpuAdvance c.cpu 2) g _).mem = _
    rw [cpuPut_mem]
    rfl
  obtain ⟨d, hd, hrun⟩ := c.advance hret hr hnret hp (hm.symm ▸ c.placed)
  have hdiff (q : Reg) (hq : q ≠ g) : d.cpu.reg q = c.cpu.reg q := by
    rw [hd, hi]
    change (cpuPut (cpuAdvance c.cpu 2) g (read64Mem c.cpu.mem _)).reg q = _
    rw [regPutOther _ _ _ _ hq, cpuAdvance_reg]
  have hg : g ≠ 0 := by
    have ht (i : Fin 11) : frameReg i.val ≠ 0 := by decide +revert
    exact ht k
  refine ⟨⟨d, f.events ++ [observed c.cpu r.ins], f.run.append hrun, ?_, ?_, ?_, ?_⟩⟩
  · have ha' : accesses c.cpu r.ins = [⟨false,frameSlot e off,8⟩] := by
      rw [hi]
      change [DataAccess.mk false (c.cpu.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8] = _
      rw [hmemoff]
    rw [f.seen, c.event hsp ha', hoff]
    simp only [restoreEvents, List.range_succ, List.map_append, List.map_singleton]
    rfl
  · rw [hd, hm]
    exact f.sameMemory
  · intro q hq
    exact (hdiff q (hq k.val (by omega))).trans (f.unchanged q fun j hj => hq j (by omega))
  · intro j hj
    by_cases h : j = k.val
    · subst j
      rw [hd, hi]
      change (cpuPut (cpuAdvance c.cpu 2) g (read64Mem c.cpu.mem _)).reg g = _
      rw [regPutSame _ _ _ hg, hmemoff]
      change read64Mem f.cursor.cpu.mem _ = _
      rw [f.sameMemory]
      exact he.saved _ hk
    · have hneq : frameReg j ≠ g := by
        have ht (i k : Fin 11) : i.val ≠ k.val → frameReg i.val ≠ frameReg k.val := by
          decide +revert
        exact ht ⟨j, by omega⟩ k h
      exact (hdiff _ hneq).trans (f.restored j (by omega))

theorem restoreSlots {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cursor e a.preset (bodyOffset a.preset 176)} (he : RestoreReady e s.cpu)
    (n : Nat) (hn : n ≤ 11) :
    Nonempty (RestorePrefix e a.preset s n) := by
  induction n with
  | zero => exact ⟨⟨s, [], .nil _ _, rfl, rfl, fun _ _ => rfl, fun j hj => (Nat.not_lt_zero _ hj).elim⟩⟩
  | succ n ih =>
    obtain ⟨f⟩ := ih (by omega)
    exact restoreSlot ha he ⟨n, by omega⟩ f

theorem keptDistinct {r : Reg} (hr : keptReg r) (j : Fin 11) : r ≠ frameReg j.val := by
  rcases hr with rfl | rfl | rfl | rfl <;> decide +revert

theorem preservedClass {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    r = 2 ∨ keptReg (BitVec.ofNat 5 r) ∨ ∃ j < 11, BitVec.ofNat 5 r = frameReg j := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Or.inl rfl))
  · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr ⟨1, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨2, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨3, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨4, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨5, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨6, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨7, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨8, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨9, by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨10, by decide, rfl⟩)
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))

theorem restoreAndReturn {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (s : Cursor e a.preset (bodyOffset a.preset 176)) (hs : RestoreReady e s.cpu) :
    ∃ f ev, SailWalk e.canRead s.sail s.cpu f.sail f.cpu ev ∧ machine.returned e f ∧
      f.cpu.mem = s.cpu.mem ∧ f.cpu.reg 10 = s.cpu.reg 10 ∧ ev = epilogueEvents e a.preset := by
  obtain ⟨r⟩ := restoreSlots ha hs 11 (by decide)
  let c := r.cursor
  let row := compressed (bodyOffset a.preset 198) 0x6165 (cAdjust 7)
  have hmrow : row ∈ program a.preset := suffixRow a.preset 11 (by decide)
  have hret : Retired e.canRead c.sail c.cpu 2 (cAdjust 7) :=
    retireAdjustFrame c.sail c.cpu c.board c.view 7
  have hpc : (cpuStep c.cpu (cAdjust 7)).pc = e.base + addr (bodyOffset a.preset 200) := by
    change (cpuPut (cpuAdvance c.cpu 2) 2 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, c.pc, pcNext, suffixIncrement _ _ (by decide)]
  have hmem : (cpuStep c.cpu (cAdjust 7)).mem = c.cpu.mem := rfl
  obtain ⟨d, hd, hrun⟩ := c.advance (r := row) hret hmrow (by rfl) hpc (hmem.symm ▸ c.placed)
  have hchange (q : Reg) (hq : q ≠ 2) : d.cpu.reg q = c.cpu.reg q := by
    rw [hd]
    change (cpuPut (cpuAdvance c.cpu 2) 2 _).reg q = _
    rw [regPutOther _ _ _ _ hq, cpuAdvance_reg]
  have hsp : d.cpu.reg 2 = e.cpu.reg 2 := by
    rw [hd]
    change (cpuPut (cpuAdvance c.cpu 2) 2 _).reg 2 = _
    rw [regPutSame _ _ _ (by decide)]
    change r.cursor.cpu.reg 2 + (112#64) = _
    rw [r.unchanged 2, hs.sp]
    · unfold frameBase
      bv_omega
    · intro j hj
      have ht (i : Fin 11) : (2 : Reg) ≠ frameReg i.val := by decide +revert
      exact ht ⟨j, hj⟩
  have hra : d.cpu.reg 1 = e.cpu.reg 1 := (hchange 1 (by decide)).trans (r.restored 0 (by decide))
  have heven : (d.cpu.reg 1).toNat % 2 = 0 := hra.symm ▸ ha.2.raEven
  let ret := compressed (bodyOffset a.preset 200) 0x8082 cReturn
  have hmr : ret ∈ program a.preset := suffixRow a.preset 12 (by decide)
  have hret' : Retired e.canRead d.sail d.cpu 2 cReturn :=
    retireReturn d.sail d.cpu d.view d.board heven
  obtain ⟨f, hf, _, hv, hsys⟩ := retireRow (r := ret) d.pc d.view d.board d.placed hmr hret'
  let final : Final := ⟨f, cpuStep d.cpu cReturn⟩
  have hl : SailWalk e.canRead d.sail d.cpu final.sail final.cpu [observed d.cpu cReturn] :=
    .last (by decide) hf rfl hv
  refine ⟨final, r.events ++ [observed c.cpu (cAdjust 7)] ++ [observed d.cpu cReturn],
    (r.run.append hrun).close hl, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, d.system.trans hsys⟩
    · change d.cpu.reg 1 &&& ~~~(1#64) = _
      rw [evenMask _ heven, hra]
    · intro q hq
      change d.cpu.reg (BitVec.ofNat 5 q) = _
      rcases preservedClass hq with rfl | hk | ⟨j, hj, hq⟩
      · exact hsp
      · have hn : (BitVec.ofNat 5 q) ≠ 2 := by rcases hk with hk|hk|hk|hk <;> rw [hk] <;> decide
        exact (hchange _ hn).trans ((r.unchanged _ (fun j hj => keptDistinct hk ⟨j, hj⟩)).trans (hs.kept _ hk))
      · rw [hq, hchange _]
        · exact r.restored j hj
        · have ht (i : Fin 11) : frameReg i.val ≠ 2 := by decide +revert
          exact ht ⟨j, hj⟩
  · change d.cpu.mem = _
    rw [hd]
    change (cpuStep c.cpu (cAdjust 7)).mem = _
    rw [hmem]
    exact r.sameMemory
  · change d.cpu.reg 10 = _
    apply (hchange 10 (by decide)).trans
    apply r.unchanged
    intro j hj
    have ht (i : Fin 11) : (10 : Reg) ≠ frameReg i.val := by decide +revert
    exact ht ⟨j, hj⟩
  · have hframe : c.cpu.reg 2 = frameBase e := by
      rw [show c.cpu = r.cursor.cpu from rfl, r.unchanged 2, hs.sp]
      intro j hj
      have ht (i : Fin 11) : (2 : Reg) ≠ frameReg i.val := by decide +revert
      exact ht ⟨j, hj⟩
    rw [r.seen, c.event hframe (ac := []) rfl, d.event hsp (ac := []) rfl]
    rfl

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

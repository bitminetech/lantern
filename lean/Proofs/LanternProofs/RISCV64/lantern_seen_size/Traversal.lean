import LanternProofs.RISCV64.lantern_seen_size.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false


variable {canRead : Addr → Nat → Bool}

theorem advanceAt {s : CPU} {base : Addr} {i : Nat} (h : s.pc = base + addr i) (n : Nat) :
    (cpuAdvance s n).pc = base + addr (i + n) := by rw [cpuAdvance_pc, h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem putOther (s : CPU) (bytes : Nat) (rd r : Reg) (v : Addr) (h : r ≠ rd) :
    (cpuPut (cpuAdvance s bytes) rd v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr : r = 0
  · subst r; rfl
  · have hz : r ≠ 0#5 := hr
    simp [hz, h]

theorem putSelf (s : CPU) (bytes : Nat) (rd : Reg) (v : Addr) (h : rd ≠ 0) :
    (cpuPut (cpuAdvance s bytes) rd v).reg rd = v := by
  have hz : rd ≠ 0#5 := h
  rw [cpuPut_reg]
  simp [hz]

structure Cursor (canRead : Addr → Nat → Bool) (base : Addr) (off : Nat) where
  m : SailMachine
  s : CPU
  board : ScalarBoard m
  agree : Agrees canRead m s
  placed : Placed canRead base s.mem
  pc : s.pc = base + addr off

structure Transition {base : Addr} {off off' : Nat}
    (cur : Cursor canRead base off) (i : instruction) where
  next : Cursor canRead base off'
  cpu : next.s = cpuStep cur.s i
  retired : stepScalar.run cur.m = .ok (some i) next.m
  system : SystemRegistersAgree cur.m next.m

theorem transition16 {b : Addr} {o o' : Nat} (cur : Cursor canRead b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 2 ≤ 152) (hw : o + 4 ≤ 152 ∨ o % 4 = 2)
    (wide : isRVC (half o) = true) (hd : Dec16 cur.m o i) (rt : Retired canRead cur.m cur.s 2 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed canRead b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step16 cur.agree cur.board cur.placed o he hr cur.pc hw i wide hd hret, hsys⟩⟩

theorem transition32 {b : Addr} {o o' : Nat} (cur : Cursor canRead b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 4 ≤ 152) (wide : isRVC (half o) = false)
    (hd : Dec32 cur.m o i) (rt : Retired canRead cur.m cur.s 4 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed canRead b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step32 cur.agree cur.board cur.placed o he hr cur.pc i wide hd hret, hsys⟩⟩

theorem chain {b : Addr} {o o' : Nat} {c : Cursor canRead b o} {i : instruction}
    (t : Transition (off' := o') c i) (hn : isRetIns i = false) {mf sf es}
    (hs : SailWalk canRead t.next.m t.next.s mf sf es)
    {ev : Event} (he : ⟨c.s.pc, c.s.reg 2, accesses c.s i, none⟩ = ev) :
    SailWalk canRead c.m c.s mf sf (ev :: es) := by
  rw [← he]
  exact .step hn t.retired t.cpu t.next.agree hs


def loopPath (n : Nat) : List Nat :=
  (List.replicate n [34, 38, 40]).flatten ++ [34]

def loopEvents (base sp : Addr) (path : List Nat) : List Event :=
  path.map fun off => ⟨base + addr off, sp, [], none⟩

structure Segment {b : Addr} {x y : Nat} (c : Cursor canRead b x)
    (d : Cursor canRead b y) (path : List Nat) (sp : Addr) : Prop where
  prepend : ∀ {m s tail}, SailWalk canRead d.m d.s m s tail →
    SailWalk canRead c.m c.s m s (loopEvents b sp path ++ tail)

theorem Segment.append {b : Addr} {x y z : Nat} {c : Cursor canRead b x}
    {d : Cursor canRead b y} {f : Cursor canRead b z} {p q : List Nat} {sp : Addr}
    (h : Segment c d p sp) (k : Segment d f q sp) : Segment c f (p ++ q) sp := by
  constructor
  intro m s tail htail
  simpa only [loopEvents, List.map_append, List.append_assoc] using h.prepend (k.prepend htail)

theorem Segment.one {b : Addr} {x y : Nat} {c : Cursor canRead b x} {i : instruction}
    (t : Transition (off' := y) c i) {sp : Addr} (hsp : c.s.reg 2 = sp)
    (hn : isRetIns i = false) (ha : accesses c.s i = []) : Segment c t.next [x] sp where
  prepend := fun h => chain t hn h (by rw [c.pc, hsp, ha])

theorem evenPC {b : Addr} {off : Nat} (c : Cursor canRead b off)
    (hb : off < 152) (he : off % 2 = 0) : c.s.pc.toNat % 2 = 0 := by
  rw [c.pc, pcNat c.placed hb]
  have h := c.placed.aligned
  omega

/-- The placed branch skips the compressed loop body once the slot count
reaches the key threshold. The body retires C.SLLI and the signed C.J backedge. -/
theorem traverseLoop {b : Addr} (k : Nat) (hk : k < 2 ^ 31)
    (n : Nat) (hn : n ≤ 32) (hs : indexSlots k = 2 ^ n)
    (i fuel : Nat) (hcount : i + fuel = n) (c : Cursor canRead b 34)
    (h30 : c.s.reg 30 = addr (2 ^ i)) (h31 : c.s.reg 31 = addr (2 * k)) :
    ∃ d : Cursor canRead b 42, Segment c d (loopPath fuel) (c.s.reg 2) ∧
      SystemRegistersAgree c.m d.m ∧ d.s.mem = c.s.mem ∧ d.s.reg 30 = addr (indexSlots k) ∧
      ∀ g, g ≠ 30 → d.s.reg g = c.s.reg g := by
  induction fuel generalizing i c
  all_goals
    have c30 : (c.s.reg 30).toNat = 2 ^ i := by
      rw [h30, addr_exact (slots_approx_lt (by omega))]
    have c31 : (c.s.reg 31).toNat = 2 * k := by rw [h31, addr_exact (by omega)]
    have branch := retireBgeu c.m c.s c.agree c.board 30 31 8 (by decide)
      (evenPC c (by decide) (by decide))
  case zero =>
    have hi : i = n := by omega
    have htake : (c.s.reg 31#5).toNat ≤ (c.s.reg 30#5).toNat := by
      change (c.s.reg 31).toNat ≤ (c.s.reg 30).toNat
      rw [c31, c30, hi]
      exact slots_done hs
    have nextCPU : cpuStep c.s (br 30 31 8 .BGEU) = { c.s with pc := b + addr 42 } := by
      change (if decide ((c.s.reg 31#5).toNat ≤ (c.s.reg 30#5).toNat) then
        ({ c.s with pc := c.s.pc + (8 : BitVec 13).signExtend 64 } : CPU)
        else cpuAdvance c.s 4) = _
      rw [decide_eq_true htake, ite_eq_left rfl, c.pc, BitVec.add_assoc]
      rfl
    obtain ⟨t⟩ := transition32 (o' := 42) c _ (by decide) (by decide) (by decide)
      (decode34 c.m c.board) branch (by rw [nextCPU]) (nextCPU.symm ▸ c.placed)
    have ht : t.next.s = { c.s with pc := b + addr 42 } := t.cpu.trans nextCPU
    refine ⟨t.next, Segment.one t rfl rfl rfl, t.system, ?_, ?_, ?_⟩
    · rw [ht]
    · rw [ht]
      change c.s.reg 30 = _
      rw [h30, hs, hi]
    · intro g _
      rw [ht]
      rfl
  case succ fuel ih =>
    have hii : i < n := by omega
    have htake : ¬(c.s.reg 31#5).toNat ≤ (c.s.reg 30#5).toNat := by
      change ¬(c.s.reg 31).toNat ≤ (c.s.reg 30).toNat
      rw [c31, c30]
      exact Nat.not_le_of_gt (slots_continue hs hii)
    have nextCPU : cpuStep c.s (br 30 31 8 .BGEU) = cpuAdvance c.s 4 := by
      simp [cpuStep, htake]
    obtain ⟨t⟩ := transition32 (o' := 38) c _ (by decide) (by decide) (by decide)
      (decode34 c.m c.board) branch
      (by rw [nextCPU]; exact advanceAt c.pc 4) (nextCPU.symm ▸ c.placed)
    have ct : t.next.s = cpuAdvance c.s 4 := t.cpu.trans nextCPU
    let v := t.next.s.reg 30 <<< (1 : Nat)
    have shiftCPU : cpuStep t.next.s (cSll 30 1) = cpuPut (cpuAdvance t.next.s 2) 30 v := rfl
    obtain ⟨u⟩ := transition16 (o' := 40) t.next _ (by decide) (by decide)
      (by decide) (by decide) (decode38 _ t.next.board)
      (retireCSll _ _ t.next.agree t.next.board 30 1)
      (by rw [shiftCPU]; exact advanceAt t.next.pc 2) t.next.placed
    have huc : u.next.s = cpuPut (cpuAdvance t.next.s 2) 30 v := u.cpu.trans shiftCPU
    have jumpCPU : cpuStep u.next.s jumpBack = { u.next.s with pc := b + addr 34 } := by
      change { u.next.s with pc := u.next.s.pc + (BitVec.ofNat 11 2045 ++ 0#1).signExtend 64 } = _
      rw [backEdge, u.next.pc]
      have hpc : b + addr 40 + (-6#64) = b + addr 34 := by bv_omega
      rw [hpc]
    obtain ⟨w⟩ := transition16 (o' := 34) u.next _ (by decide) (by decide)
      (by decide) (by decide) (decode40 _ u.next.board)
      (retireJumpBack _ _ u.next.agree u.next.board (evenPC u.next (by decide) (by decide)))
      (by rw [jumpCPU]) (jumpCPU.symm ▸ u.next.placed)
    have hwc : w.next.s = { u.next.s with pc := b + addr 34 } := w.cpu.trans jumpCPU
    have nextValue : w.next.s.reg 30 = addr (2 ^ (i + 1)) := by
      rw [hwc]
      change u.next.s.reg 30 = _
      rw [huc, putSelf _ _ _ _ (by decide)]
      change t.next.s.reg 30 <<< (1 : Nat) = _
      rw [ct]
      change c.s.reg 30 <<< (1 : Nat) = _
      rw [h30, shiftLow, Nat.pow_succ 2 i]
    have same (g : Reg) (hg : g ≠ 30) : w.next.s.reg g = c.s.reg g := by
      rw [hwc]
      change u.next.s.reg g = _
      rw [huc, putOther _ _ _ _ _ hg, ct]
      rfl
    have st : t.next.s.reg 2 = c.s.reg 2 := by rw [ct]; rfl
    have su : u.next.s.reg 2 = c.s.reg 2 := by
      rw [huc, putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 30)]
      exact st
    obtain ⟨z, replay, system, mem, count, regs⟩ :=
      ih (i + 1) (by omega) w.next nextValue ((same 31 (by decide)).trans h31)
    have hmem : w.next.s.mem = c.s.mem := by rw [hwc, huc, ct]; rfl
    have seg1 := Segment.one t rfl rfl rfl
    have seg2 := Segment.one u st rfl rfl
    have seg3 := Segment.one w su rfl rfl
    have replay' : Segment w.next z (loopPath fuel) (c.s.reg 2) := same 2 (by decide) ▸ replay
    refine ⟨z, ?_, t.system.trans (u.system.trans (w.system.trans system)), mem.trans hmem,
      count, fun g hg => (regs g hg).trans (same g hg)⟩
    simpa only [loopPath, List.replicate_succ, List.flatten_cons, List.append_assoc,
      List.cons_append, List.nil_append] using seg1.append (seg2.append (seg3.append replay'))

end Lantern.Proofs.RISCV64.lantern_seen_size

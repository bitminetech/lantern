import LanternProofs.RISCV64.lantern_metrics_observe.Select

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

structure Head {r : Relocated} {e : Env} {m : Memory} {a : Args}
    (s : Started r e m a) (c : Cursor (r := r) e.canRead e.base 60) (i : Nat) : Prop where
  mem : c.s.mem = s.next.s.mem
  hist : c.s.reg 10 = addr a.histogram
  value : c.s.reg 12 = addr (sample m a)
  count : c.s.reg 6 = addr a.boundSet.count
  ptr : c.s.reg 28 = addr (limit a i)
  index : c.s.reg 29 = addr i
  preserved : Preserved e c.s

theorem Selected.head {r : Relocated} {e : Env} {m : Memory} {a : Args}
    {s : Started r e m a} (sel : Selected s) : Head s sel.next 0 :=
  ⟨sel.mem, sel.hist, sel.value, sel.count, sel.edge, sel.index, sel.preserved⟩

theorem maxCount (b : BoundSet) : b.count ≤ 11 := by cases b <;> decide

private theorem cursorEven {r : Relocated} {e : Env} {off : Nat}
    (c : Cursor (r := r) e.canRead e.base off) (ho : off < 96) (he : off % 2 = 0) :
    c.s.pc.toNat % 2 = 0 := by
  rw [c.pc, pcNat c.placed ho]
  have a := c.placed.aligned
  omega

theorem limitsReadable {m : Memory} {a : Args} {i : Nat} (hi : i < a.boundSet.count)
    (p : Address) (hp : Within (limit a i) 8 p) : readable m a p := by
  obtain ⟨hl, hr⟩ := limitsWindow a i hi
  exact Or.inr (Or.inr (Or.inr (Or.inr (disjointSlice hl hr hp))))

private theorem limitsAligned {m : Memory} {a : Args} (he : Entry m a) {i : Nat}
    (hi : i < a.boundSet.count) : (addr (limit a i)).toNat % 8 = 0 := by
  have hf := he.limitFit hi
  rw [addrNat _ (by unfold Fits at hf; omega)]
  have h := he.limitsAlign
  unfold limit
  omega

private theorem edgeWord {r : Relocated} {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (s : Started r e m a) {i : Nat} (hi : i < a.boundSet.count) :
    read64Mem s.next.s.mem (addr (limit a i)) = addr (threshold a.boundSet i) := by
  obtain ⟨hl, hr⟩ := limitsWindow a i hi
  have hf := he.limitFit hi
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ hf, addrNat _ (thresholdFits a.boundSet i hi), thresholdAt _ _ hi]
  unfold u64At
  exact (readLE_same (fun j hj => s.frame _
    (fun hw => disjoint he.apartLimits hw (disjointSlice hl hr (byte_within hf hj))))).trans
    (he.tables.edge i hi)

structure Stable (s t : CPU) : Prop where
  mem : t.mem = s.mem
  reg : ∀ j : Reg, j ≠ 30 → t.reg j = s.reg j

theorem Stable.trans {s t u : CPU} (h : Stable s t) (g : Stable t u) : Stable s u :=
  ⟨g.mem.trans h.mem, fun j hj => (g.reg j hj).trans (h.reg j hj)⟩

theorem Stable.keep {e : Env} {s t : CPU} (h : Stable s t) (hs : Preserved e s) : Preserved e t := by
  intro j hj
  exact (h.reg j (fun eq => hj (eq.symm ▸ (by decide : (30 : Reg) ∈ [5, 6, 7, 10, 11, 12, 28, 29, 30])))).trans (hs j hj)

private theorem branchStable (s : CPU) (x y : Reg) (imm : BitVec 13) :
    Stable s (cpuStep s (bgeu x y imm)) := by
  simp only [cpuStep]
  split <;> exact ⟨rfl, fun _ _ => rfl⟩

private theorem countCheck {r : Relocated} {e : Env} {m : Memory} {a : Args}
    {s : Started r e m a} {c : Cursor (r := r) e.canRead e.base 60} {i : Nat}
    (h : Head s c i) (hi : i ≤ a.boundSet.count) (out : Nat)
    (ho : (if i = a.boundSet.count then 78 else 64) = out) :
    ∃ d : Cursor (r := r) e.canRead e.base out,
      Prefix c d [event e 60] ∧ Stable c.s d.s := by
  have hb := maxCount a.boundSet
  have hc : ((c.s.reg 6).toNat ≤ (c.s.reg 29).toNat) ↔ i = a.boundSet.count := by
    rw [h.count, h.index, addrNat _ (by omega), addrNat _ (by omega)]
    omega
  have hp : (cpuStep c.s (bgeu 29 6 18)).pc = e.base + addr (if i = a.boundSet.count then 78 else 64) := by
    simp only [cpuStep, hc]
    split
    · change c.s.pc + (18#13).signExtend 64 = _
      rw [c.pc, BitVec.add_assoc]
      rfl
    · exact advanceAt c.pc 4
  have f := branchStable c.s 29 6 18
  rw [ho] at hp
  obtain ⟨t⟩ := at60 c (retireBgeu c.m c.s c.agree c.board 29 6 18 (by decide)
    (cursorEven c (by decide) (by decide))) hp (f.mem.symm ▸ c.placed)
  exact ⟨t.next, Prefix.one (e := e) t rfl h.preserved.sp [] rfl, t.cpu.symm ▸ f⟩

private theorem edgeCheck {r : Relocated} {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (hm : Match e a r)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    {s : Started r e m a} {c : Cursor (r := r) e.canRead e.base 60} {i : Nat}
    (h : Head s c i) (hi : i < a.boundSet.count) {d : Cursor (r := r) e.canRead e.base 64}
    (f : Stable c.s d.s) (out : Nat)
    (ho : (if sample m a ≤ threshold a.boundSet i then 78 else 72) = out) :
    ∃ t : Cursor (r := r) e.canRead e.base out,
      Prefix d t [event e 64 [readEvent (addr (limit a i))], event e 68] ∧ Stable d.s t.s := by
  have ea : d.s.reg 28 + (0#12).signExtend 64 = addr (limit a i) := by
    rw [f.reg 28 (by decide), h.ptr]
    exact addZero _
  have fit := he.limitFit hi
  have hr := limitsReadable (m := m) hi
  obtain ⟨t1⟩ := at64 (out := 68) d
    (retireLd d.m d.s d.agree d.board 30 28 0
      (ea.symm ▸ ramWindow hm ha fit (by decide) hr) (ea.symm ▸ limitsAligned he hi)
      (ea.symm ▸ accessSpan ha fit hr))
    (advanceAt d.pc 4) d.placed
  let q := t1.next
  have s1 : q.s = cpuPut (cpuAdvance d.s 4) 30 (addr (threshold a.boundSet i)) := by
    rw [t1.cpu]
    change cpuPut (cpuAdvance d.s 4) 30 (read64Mem d.s.mem (d.s.reg 28 + (0#12).signExtend 64)) = _
    rw [ea, f.mem, h.mem, edgeWord he s hi]
  have f1 : Stable d.s q.s := by
    rw [s1]
    exact ⟨rfl, fun j hj => putOther _ _ _ j _ hj⟩
  have qval : q.s.reg 30 = addr (threshold a.boundSet i) := by
    rw [s1]
    exact putSelf _ _ _ _ (by decide)
  have qsamp : q.s.reg 12 = addr (sample m a) :=
    (f1.reg _ (by decide)).trans ((f.reg _ (by decide)).trans h.value)
  have hc : ((q.s.reg 12).toNat ≤ (q.s.reg 30).toNat) ↔ sample m a ≤ threshold a.boundSet i := by
    have hsamp : sample m a < 2 ^ 64 := (decode m a.value).toBitVec.isLt
    rw [qsamp, qval, addrNat _ hsamp, addrNat _ (thresholdFits _ _ hi)]
  have hp : (cpuStep q.s (bgeu 30 12 10)).pc =
      e.base + addr (if sample m a ≤ threshold a.boundSet i then 78 else 72) := by
    simp only [cpuStep, hc]
    split
    · change q.s.pc + (10#13).signExtend 64 = _
      rw [q.pc, BitVec.add_assoc]
      rfl
    · exact advanceAt q.pc 4
  rw [ho] at hp
  have f2 := branchStable q.s 30 12 10
  obtain ⟨t2⟩ := at68 q (retireBgeu q.m q.s q.agree q.board 30 12 10 (by decide)
    (cursorEven q (by decide) (by decide))) hp (f2.mem.symm ▸ q.placed)
  have hpd := f.keep h.preserved
  have w1 := Prefix.one (e := e) t1 rfl hpd.sp [readEvent (addr (limit a i))] (by
    change [readEvent (d.s.reg 28 + (0#12).signExtend 64)] = _
    rw [ea])
  have w2 := Prefix.one (e := e) t2 rfl (f1.keep hpd).sp [] rfl
  exact ⟨t2.next, w1.append w2, f1.trans (t2.cpu.symm ▸ f2)⟩

private theorem jumpMem (s : CPU) (imm : BitVec 11) : (cpuStep s (cJump imm)).mem = s.mem := rfl

private theorem jumpReg (s : CPU) (imm : BitVec 11) (j : Reg) :
    (cpuStep s (cJump imm)).reg j = s.reg j := rfl

private theorem jumpPC (s : CPU) (imm : BitVec 11) :
    (cpuStep s (cJump imm)).pc = s.pc + ((imm ++ 0#1).signExtend 64) := rfl

private theorem scanAdvance {r : Relocated} {e : Env} {m : Memory} {a : Args}
    {s : Started r e m a} {c : Cursor (r := r) e.canRead e.base 60} {i : Nat}
    (h : Head s c i) {v : Cursor (r := r) e.canRead e.base 72} (f : Stable c.s v.s) :
    ∃ t : Cursor (r := r) e.canRead e.base 60,
      Prefix v t [event e 72, event e 74, event e 76] ∧ Head s t (i + 1) := by
  obtain ⟨t1⟩ := at72 (out := 74) v (retireCAddi v.m v.s v.agree v.board 28 16)
    (advanceAt v.pc 2) v.placed
  let q := t1.next
  have s1 : q.s = cpuPut (cpuAdvance v.s 2) 28 (addr (limit a (i + 1))) := by
    rw [t1.cpu]
    change cpuPut (cpuAdvance v.s 2) 28 (v.s.reg 28 + (16#6).signExtend 64) = _
    rw [f.reg 28 (by decide), h.ptr]
    change cpuPut (cpuAdvance v.s 2) 28 (addr (limit a i) + addr 16) = _
    have hlim : limit a i + 16 = limit a (i + 1) := by unfold limit; omega
    rw [addAt, hlim]
  obtain ⟨t2⟩ := at74 (out := 76) q (retireCAddi q.m q.s q.agree q.board 29 1)
    (advanceAt q.pc 2) q.placed
  let u := t2.next
  have s2 : u.s = cpuPut (cpuAdvance q.s 2) 29 (addr (i + 1)) := by
    rw [t2.cpu]
    change cpuPut (cpuAdvance q.s 2) 29 (q.s.reg 29 + (1#6).signExtend 64) = _
    have qi : q.s.reg 29 = addr i := by
      rw [s1, putOther _ _ _ _ _ (by decide), f.reg 29 (by decide), h.index]
    rw [qi, show (1#6).signExtend 64 = addr 1 by rfl]
    rw [addAt]
  have hpc : (cpuStep u.s (cJump (-8))).pc = e.base + addr 60 := by
    rw [jumpPC, u.pc, BitVec.add_assoc]
    congr 1
  have uEven : u.s.pc.toNat % 2 = 0 := cursorEven u (by decide) (by decide)
  have ur : Retired e.canRead u.m u.s 2 (cJump (-8)) := retireCJump u.m u.s u.agree u.board uEven
  have um : Placed r e.canRead e.base (cpuStep u.s (cJump (-8))).mem := by
    rw [jumpMem]
    exact u.placed
  obtain ⟨t3⟩ := at76 (out := 60) u ur hpc um
  have hv := f.keep h.preserved
  have hq : Preserved e q.s := s1.symm ▸ hv.put 2 28 _ (by decide)
  have hu : Preserved e u.s := s2.symm ▸ hq.put 2 29 _ (by decide)
  have hw : Preserved e t3.next.s := by
    intro j hj
    rw [t3.cpu, jumpReg]
    exact hu j hj
  have w1 := Prefix.one (e := e) t1 rfl hv.sp [] rfl
  have w2 := Prefix.one (e := e) t2 rfl hq.sp [] rfl
  have w3 := Prefix.one (e := e) t3 rfl hu.sp [] rfl
  have same (j : Reg) (h1 : j ≠ 28) (h2 : j ≠ 29) (h3 : j ≠ 30) :
      t3.next.s.reg j = c.s.reg j := by
    rw [t3.cpu, jumpReg]
    rw [s2, putOther _ _ _ _ _ h2, s1, putOther _ _ _ _ _ h1, f.reg j h3]
  have sameMem : t3.next.s.mem = s.next.s.mem := by
    rw [t3.cpu, jumpMem]
    rw [s2, cpuPut_mem, cpuAdvance_mem, s1, cpuPut_mem, cpuAdvance_mem, f.mem, h.mem]
  have ptr : t3.next.s.reg 28 = addr (limit a (i + 1)) := by
    rw [t3.cpu, jumpReg]
    rw [s2, putOther _ _ _ _ _ (by decide), s1]
    exact putSelf _ _ _ _ (by decide)
  have index : t3.next.s.reg 29 = addr (i + 1) := by
    rw [t3.cpu, jumpReg]
    rw [s2]
    exact putSelf _ _ _ _ (by decide)
  exact ⟨t3.next, (w1.append w2).append w3,
    ⟨sameMem, (same 10 (by decide) (by decide) (by decide)).trans h.hist,
      (same 12 (by decide) (by decide) (by decide)).trans h.value,
      (same 6 (by decide) (by decide) (by decide)).trans h.count, ptr, index, hw⟩⟩

theorem scanOne {r : Relocated} {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (hm : Match e a r)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    {s : Started r e m a} {c : Cursor (r := r) e.canRead e.base 60} {i : Nat}
    (h : Head s c i) (hi : i < chosen m a) :
    ∃ t : Cursor (r := r) e.canRead e.base 60, Prefix c t (scanTrace e a i) ∧ Head s t (i + 1) := by
  have hb : chosen m a ≤ a.boundSet.count := bucket_le_length _ _
  have hlt : i < a.boundSet.count := by omega
  have hn : i ≠ a.boundSet.count := by omega
  obtain ⟨d, wd, hd⟩ := countCheck h (by omega) 64 (ite_eq_right hn)
  obtain ⟨_, hsmall⟩ := before_bucket (sample m a) a.boundSet.limits (i := i) hi
  have hgt : ¬sample m a ≤ threshold a.boundSet i := by
    rw [thresholdAt _ _ hlt]
    omega
  obtain ⟨v, wv, hv⟩ := edgeCheck he hm ha h hlt hd 72 (ite_eq_right hgt)
  obtain ⟨t, wt, ht⟩ := scanAdvance h (hd.trans hv)
  exact ⟨t, (wd.append wv).append wt, ht⟩

theorem scanMany {r : Relocated} {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (hm : Match e a r)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    {s : Started r e m a} {c : Cursor (r := r) e.canRead e.base 60}
    (h : Head s c 0) (n : Nat) (hn : n ≤ chosen m a) :
    ∃ t : Cursor (r := r) e.canRead e.base 60,
      Prefix c t ((List.range n).flatMap fun i => scanTrace e a i) ∧ Head s t n := by
  induction n with
  | zero => exact ⟨c, Prefix.nil c, h⟩
  | succ n ih =>
    obtain ⟨d, wd, hd⟩ := ih (by omega)
    obtain ⟨t, wt, ht⟩ := scanOne he hm ha hd (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ⟨t, wd.append wt, ht⟩

theorem scanStop {r : Relocated} {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (hm : Match e a r)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    {s : Started r e m a} {c : Cursor (r := r) e.canRead e.base 60}
    (h : Head s c (chosen m a)) :
    ∃ t : Cursor (r := r) e.canRead e.base 78, Prefix c t (stopTrace e m a) ∧ Stable c.s t.s := by
  have hb : chosen m a ≤ a.boundSet.count := bucket_le_length _ _
  by_cases htop : chosen m a = a.boundSet.count
  · obtain ⟨d, wd, hd⟩ := countCheck h hb 78 (ite_eq_left htop)
    exact ⟨d, by simpa only [stopTrace, htop, ite_true, List.append_nil] using wd, hd⟩
  · obtain ⟨d, wd, hd⟩ := countCheck h hb 64 (ite_eq_right htop)
    have hlt : chosen m a < a.boundSet.count := by omega
    have hed : sample m a ≤ threshold a.boundSet (chosen m a) := by
      rw [thresholdAt _ _ hlt]
      exact at_bucket (sample m a) a.boundSet.limits hlt
    obtain ⟨v, wv, hv⟩ := edgeCheck he hm ha h hlt hd 78 (ite_eq_left hed)
    exact ⟨v, by simpa only [stopTrace, htop, ite_false] using wd.append wv, hd.trans hv⟩

end Lantern.Proofs.RISCV64.lantern_metrics_observe

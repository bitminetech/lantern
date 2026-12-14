import LanternProofs.X86_64.lantern_metrics_observe.Path

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2500000
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

def threshold (b : BoundSet) (i : Nat) : Nat := b.limits[i]?.getD 0

theorem threshold_at (b : BoundSet) (i : Nat) (h : i < b.limits.length) :
    threshold b i = b.limits[i] := by
  rw [threshold, List.getElem?_eq_getElem h]
  rfl

structure Head (e : Env) (m : Memory) (a : Args) (s : Cpu) (i : Nat) : Prop where
  pc : s.rip = e.base + addr 48
  live : Live s
  code : bytesLoaded (linkedCode e.base a) e.base s.mem
  sp : s.regs.get .rsp = e.cpu.regs.get .rsp
  index : s.regs.get .rax = addr i
  size : s.regs.get .rcx = addr a.boundSet.count
  edge : s.regs.get .r8 = addr (limit a i)
  sample : s.regs.get .rdx = addr (sample m a)
  table : ∀ j (_hj : j < a.boundSet.count),
    s.mem.readSize .q (addr (limit a j)) = addr (threshold a.boundSet j)

structure ScanFrame (s t : Cpu) : Prop where
  mem : t.mem = s.mem
  reg : ∀ r, r ≠ .rax → r ≠ .r8 → t.regs.get r = s.regs.get r
  floating : floatingState t = floatingState s
  direction : t.flags.df = s.flags.df

theorem ScanFrame.refl (s : Cpu) : ScanFrame s s :=
  ⟨rfl, fun _ _ _ => rfl, rfl, rfl⟩

theorem ScanFrame.trans {s t u : Cpu} (h : ScanFrame s t) (g : ScanFrame t u) : ScanFrame s u :=
  ⟨g.mem.trans h.mem, fun r h₁ h₂ => (g.reg r h₁ h₂).trans (h.reg r h₁ h₂),
    g.floating.trans h.floating, g.direction.trans h.direction⟩

theorem boundSize (b : BoundSet) : b.count ≤ 11 := by cases b <;> decide

theorem thresholdSize (b : BoundSet) (i : Nat) (hi : i < b.count) :
    threshold b i < 2 ^ 64 := by
  rw [threshold_at b i hi]
  have h : ∀ x ∈ b.limits, x < 2 ^ 64 := by cases b <;> decide
  exact h _ (List.getElem_mem hi)

theorem sampleSize (m : Memory) (a : Args) : sample m a < 2 ^ 64 :=
  (decode m a.value).toBitVec.isLt

private theorem countCompare {e : Env} {m : Memory} {a : Args} {s : Cpu} {i : Nat}
    (hm : Match e a) (hh : Head e m a s i) (hi : i ≤ a.boundSet.count) :
    ∃ t : Cpu, Walk e s t [(e.base + addr 48, cmpCount), (e.base + addr 51, enough)] [] ∧
      t.rip = e.base + addr (if i = a.boundSet.count then 67 else 53) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = s.ms ∧ t.flags.df = s.flags.df ∧
      floatingState t = floatingState s := by
  let q := next {s with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags} 3
  have hq : q.rip = e.base + addr 51 := addPC hh.pc
  have ht : Cc.eval .ae q.flags = decide (i = a.boundSet.count) := by
    change Cc.eval .ae (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags) = _
    have hb := boundSize a.boundSet
    rw [compareAboveEqual, hh.index, hh.size, addr_exact (by omega), addr_exact (by omega)]
    by_cases he : i = a.boundSet.count
    · simp [he]
    · have hf : ¬a.boundSet.count ≤ i := by omega
      simp [he, hf]
  let take := decide (i = a.boundSet.count)
  let t := {q with rip := e.base + addr (if take then 51 + 2 + 14 else 51 + 2)}
  have hstep : step enough q = t := by
    change step ⟨.jcc .ae (addr 14), 2⟩ q = t
    exact branch (a := a) (s := q) (off := 51) (d := 14) hm
      (show bytesLoaded (linkedCode e.base a) e.base q.mem from hh.code)
      (show Live q from hh.live) hq .ae (by decide) take ht
  have hpc : t.rip = e.base + addr (if i = a.boundSet.count then 67 else 53) := by
    by_cases he : i = a.boundSet.count <;> simp only [t, take, he, decide_true, decide_false,
      ite_true, ite_false, Bool.false_eq_true, Bool.true_eq] <;> rfl
  have w₁ := Walk.one (s := s) (t := q) (off := 48) hm hh.code hh.pc (by rfl : instructions e.base a 48 = some cmpCount)
    (by decide) hh.live (cmpCountStep s hh.live) (rfl : accessOf cmpCount s = []) hh.sp
  have w₂ := Walk.one (s := q) (t := t) (off := 51) hm hh.code hq (by rfl : instructions e.base a 51 = some enough)
    (by decide) hh.live hstep (rfl : accessOf enough q = []) hh.sp
  exact ⟨t, w₁.append w₂, hpc, rfl, rfl, rfl, rfl, rfl⟩

private theorem compareAccess (t : Cpu) :
    accessOf cmpEdge t = [readAccess (t.regs.get .r8)] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

private theorem edgeCompare {e : Env} {m : Memory} {a : Args} {s : Cpu} {i : Nat}
    (hm : Match e a) (hh : Head e m a s i) (hi : i < a.boundSet.count)
    {t : Cpu} (hpc : t.rip = e.base + addr 53) (hr : t.regs = s.regs) (hmem : t.mem = s.mem)
    (hl : Live t) :
    ∃ u : Cpu, Walk e t u [(e.base + addr 53, cmpEdge), (e.base + addr 56, withinEdge)]
        [readAccess (addr (limit a i))] ∧
      u.rip = e.base + addr (if sample m a ≤ threshold a.boundSet i then 67 else 58) ∧
      u.regs = t.regs ∧ u.mem = t.mem ∧ u.ms = t.ms ∧ u.flags.df = t.flags.df ∧
      floatingState u = floatingState t := by
  have hsp : t.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hr, hh.sp]
  have hcode : bytesLoaded (linkedCode e.base a) e.base t.mem := hmem.symm ▸ hh.code
  let q := next {t with
    flags := Flags.sub .q (t.regs.get .rdx) (t.mem.readSize .q (t.regs.get .r8)) t.flags} 3
  have hq : q.rip = e.base + addr 56 := addPC hpc
  have ht : Cc.eval .be q.flags = decide (sample m a ≤ threshold a.boundSet i) := by
    change Cc.eval .be (Flags.sub .q (t.regs.get .rdx) (t.mem.readSize .q (t.regs.get .r8)) t.flags) = _
    rw [compareBelowEqual, hmem, hr, hh.sample, hh.edge, hh.table i hi,
      addr_exact (sampleSize m a), addr_exact (thresholdSize a.boundSet i hi)]
  let take := decide (sample m a ≤ threshold a.boundSet i)
  let u := {q with rip := e.base + addr (if take then 56 + 2 + 9 else 56 + 2)}
  have hstep : step withinEdge q = u := by
    change step ⟨.jcc .be (addr 9), 2⟩ q = u
    exact branch (a := a) (s := q) (off := 56) (d := 9) hm
      (show bytesLoaded (linkedCode e.base a) e.base q.mem from hcode)
      (show Live q from hl) hq .be (by decide) take ht
  have hp : u.rip = e.base + addr (if sample m a ≤ threshold a.boundSet i then 67 else 58) := by
    by_cases he : sample m a ≤ threshold a.boundSet i <;>
      simp only [u, take, he, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq] <;> rfl
  have hacs : accessOf cmpEdge t = [readAccess (addr (limit a i))] := by
    rw [compareAccess, hr, hh.edge]
  have w₁ := Walk.one (s := t) (t := q) (off := 53) hm hcode hpc (by rfl : instructions e.base a 53 = some cmpEdge)
    (by decide) hl (cmpEdgeStep t hl) hacs hsp
  have w₂ := Walk.one (s := q) (t := u) (off := 56) hm hcode hq (by rfl : instructions e.base a 56 = some withinEdge)
    (by decide) hl hstep (rfl : accessOf withinEdge q = []) hsp
  have hr₁ : u.regs = t.regs := by rfl
  have hm₁ : u.mem = t.mem := by rfl
  have hs₁ : u.ms = t.ms := by rfl
  have hd₁ : u.flags.df = t.flags.df := by rfl
  have hf₁ : floatingState u = floatingState t := by simp only [floatingState, u, q, next]
  exact ⟨u, w₁.append w₂, hp, hr₁, hm₁, hs₁, hd₁, hf₁⟩

theorem scanProgress (e : Env) (m : Memory) (a : Args) (hm : Match e a)
    {s : Cpu} {i : Nat} (hh : Head e m a s i) (hi : i < chosen m a) :
    ∃ u, Walk e s u (scanTrace e.base) [readAccess (addr (limit a i))] ∧
      Head e m a u (i + 1) ∧ ScanFrame s u := by
  have hchosen : chosen m a ≤ a.boundSet.count := bucket_le_length (sample m a) a.boundSet.limits
  have hlt : i < a.boundSet.count := by omega
  have hne : i ≠ a.boundSet.count := by omega
  obtain ⟨t, hw, hpc, hregs, hmem, hl, hdf, hfp⟩ := countCompare hm hh (by omega)
  have hp53 : t.rip = e.base + addr 53 := by
    rw [ite_eq_right hne] at hpc
    exact hpc
  obtain ⟨v, hv, hpv, hrv, hmv, hlv, hdv, hfv⟩ := edgeCompare hm hh hlt hp53 hregs hmem (hl.trans hh.live)
  obtain ⟨_, hsmall⟩ := before_bucket (sample m a) a.boundSet.limits (i := i) hi
  have hx : ¬sample m a ≤ threshold a.boundSet i := by
    rw [threshold_at a.boundSet i hlt]
    exact Nat.not_le.mpr hsmall
  have hp58 : v.rip = e.base + addr 58 := by
    rw [ite_eq_right hx] at hpv
    exact hpv
  have hregsV := hrv.trans hregs
  have hmemV := hmv.trans hmem
  have hsp : v.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hregsV, hh.sp]
  have hcode : bytesLoaded (linkedCode e.base a) e.base v.mem := hmemV.symm ▸ hh.code
  have hlive : Live v := hlv.trans (hl.trans hh.live)
  let q := next {put v .r8 (v.regs.get .r8 + 16) with
    flags := Flags.add .q (v.regs.get .r8) 16 v.flags} 4
  let r := next {put q .rax (q.regs.get .rax + 1) with
    flags := Flags.inc .q (q.regs.get .rax) q.flags} 3
  let u := {r with rip := e.base + addr 48}
  have hp62 : q.rip = e.base + addr 62 := addPC hp58
  have hp65 : r.rip = e.base + addr 65 := addPC hp62
  have hd : r.rip + addr 2 + (-19#64) = e.base + addr 48 := by
    rw [hp65]
    bv_omega
  have hc : canonical (r.rip + addr 2 + (-19#64)) = true := by
    rw [hd]
    exact bytesLoaded_canonical_at hcode 48 (by simp [fetchBytes])
  have hj : step loopBack r = u := by
    change step ⟨.jmp (.rel (-19#64)), 2⟩ r = u
    exact (step_jmp_rel (s := r) (len := 2) (-19#64) (show Live r from hlive) hc).trans
      (congrArg (fun p => {r with rip := p}) hd)
  have hspQ : q.regs.get .rsp = e.cpu.regs.get .rsp := by
    simp [q, regs_set_ne, hsp]
  have hspR : r.regs.get .rsp = e.cpu.regs.get .rsp := by
    simp [r, regs_set_ne, hspQ]
  have w₁ := Walk.one (s := v) (t := q) (off := 58) hm hcode hp58 (by rfl : instructions e.base a 58 = some nextEdge)
    (by decide) hlive (nextEdgeStep v hlive) (rfl : accessOf nextEdge v = []) hsp
  have w₂ := Walk.one (s := q) (t := r) (off := 62) hm hcode hp62 (by rfl : instructions e.base a 62 = some incIndex)
    (by decide) hlive (incIndexStep q hlive) (rfl : accessOf incIndex q = []) hspQ
  have w₃ := Walk.one (s := r) (off := 65) hm hcode hp65 (by rfl : instructions e.base a 65 = some loopBack)
    (by decide) hlive hj (rfl : accessOf loopBack r = []) hspR
  refine ⟨u, ?_, ⟨rfl, hlive, hcode, hspR, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (((hw.append hv).append w₁).append w₂).append w₃
  · change (q.regs.set .rax (q.regs.get .rax + 1)).get .rax = _
    rw [regs_set_same]
    change (v.regs.set .r8 (v.regs.get .r8 + 16)).get .rax + 1 = _
    rw [regs_set_ne _ _ _ (by decide), hregsV, hh.index]
    exact (BitVec.ofNat_add (n := 64) i 1).symm
  · simpa [u, r, q, regs_set_ne, hregsV] using hh.size
  · change (q.regs.set .rax (q.regs.get .rax + 1)).get .r8 = _
    rw [regs_set_ne _ _ _ (by decide)]
    change (v.regs.set .r8 (v.regs.get .r8 + 16)).get .r8 = _
    rw [regs_set_same, hregsV, hh.edge, ← show addr 16 = (16 : Val) by rfl, ← BitVec.ofNat_add]
    congr 1 <;> omega
  · simpa [u, r, q, regs_set_ne, hregsV] using hh.sample
  · intro j hj
    exact hmemV.symm ▸ hh.table j hj
  · refine ⟨hmemV, ?_, hfv.trans hfp, hdv.trans hdf⟩
    intro g hg₁ hg₂
    simp [u, r, q, regs_set_ne, hregsV, Ne.symm hg₁, Ne.symm hg₂]

theorem scanMany (e : Env) (m : Memory) (a : Args) (hm : Match e a)
    {s : Cpu} {i n : Nat} (hs : Head e m a s i) (hn : i + n = chosen m a) :
    ∃ t, Walk e s t (scans e.base n)
      ((List.range' i n).map fun j => readAccess (addr (limit a j))) ∧
      Head e m a t (chosen m a) ∧ ScanFrame s t := by
  induction n generalizing i s with
  | zero =>
    have hi : i = chosen m a := by omega
    exact ⟨s, Walk.nil e s, hi ▸ hs, ScanFrame.refl s⟩
  | succ n ih =>
    obtain ⟨u, wu, hu, fu⟩ := scanProgress e m a hm hs (by omega)
    obtain ⟨t, wt, ht, ft⟩ := ih hu (by omega)
    refine ⟨t, ?_, ht, fu.trans ft⟩
    simpa [scans, List.replicate_succ, List.range'_succ] using wu.append wt

theorem scanStop (e : Env) (m : Memory) (a : Args) (hm : Match e a) {s : Cpu}
    (hh : Head e m a s (chosen m a)) :
    ∃ t, Walk e s t (stopTrace e.base (decide (chosen m a = a.boundSet.count)))
      (if chosen m a = a.boundSet.count then [] else [readAccess (addr (limit a (chosen m a)))]) ∧
      t.rip = e.base + addr 67 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ Live t ∧
      t.flags.df = s.flags.df ∧ floatingState t = floatingState s := by
  have hk : chosen m a ≤ a.boundSet.count := bucket_le_length (sample m a) a.boundSet.limits
  obtain ⟨t, hw, hpc, hregs, hmem, hl, hdf, hfp⟩ := countCompare hm hh hk
  by_cases he : chosen m a = a.boundSet.count
  · refine ⟨t, ?_, by rwa [ite_eq_left he] at hpc, hregs, hmem, hl.trans hh.live, hdf, hfp⟩
    simpa only [he, decide_true, ite_true, stopTrace, instrPair, List.map_cons, List.map_nil, List.append_nil] using hw
  · have hlt : chosen m a < a.boundSet.count := by omega
    have hpc' : t.rip = e.base + addr 53 := by rwa [ite_eq_right he] at hpc
    have hb : sample m a ≤ threshold a.boundSet (chosen m a) := by
      rw [threshold_at _ _ hlt]
      exact at_bucket (sample m a) a.boundSet.limits hlt
    obtain ⟨u, hwu, hpu, hru, hmu, hlu, hdu, hfu⟩ :=
      edgeCompare hm hh hlt hpc' hregs hmem (hl.trans hh.live)
    refine ⟨u, ?_, ?_, hru.trans hregs, hmu.trans hmem, hlu.trans (hl.trans hh.live),
      hdu.trans hdf, hfu.trans hfp⟩
    · simpa only [stopTrace, he, decide_false, Bool.false_eq_true, ite_false, instrPair, List.map_cons, List.map_nil, List.nil_append] using hw.append hwu
    · rw [ite_eq_left hb] at hpu
      exact hpu

end Lantern.Proofs.X86_64.lantern_metrics_observe

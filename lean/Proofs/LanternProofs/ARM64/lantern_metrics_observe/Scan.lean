import LanternProofs.ARM64.lantern_metrics_observe.Select

namespace Lantern.Proofs.ARM64.lantern_metrics_observe

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

structure Head (e : Env) (m : RMemory) (a : Args) (s : State) (i : Nat) : Prop where
  pc : s.pc = e.base + addr 60
  code : e.prog.CodeLoaded s.mem
  sp : s.sp = e.state.sp
  live : s.status = .Running
  hist : val s 0 = addr a.histogram
  value : val s 2 = addr (sample m a)
  count : val s 10 = addr a.boundSet.count
  ptr : val s 12 = addr (limit a i)
  index : val s 13 = addr i
  table : ∀ j < a.boundSet.count, s.mem.read64 (addr (limit a j)) = addr (threshold a.boundSet j)
  read : ∀ j < a.boundSet.count, s.mem.canRead (addr (limit a j)) 8 = true

structure Frame (s t : State) : Prop where
  mem : t.mem = s.mem
  hist : val t 0 = val s 0
  index : val t 13 = val s 13
  count : val t 10 = val s 10
  ptr : val t 12 = val s 12
  value : val t 2 = val s 2
  preserved : Preserved s t

theorem Frame.trans {s t u : State} (h : Frame s t) (g : Frame t u) : Frame s u :=
  ⟨g.mem.trans h.mem, g.hist.trans h.hist, g.index.trans h.index, g.count.trans h.count,
    g.ptr.trans h.ptr, g.value.trans h.value, h.preserved.trans g.preserved⟩

theorem maxCount (b : BoundSet) : b.count ≤ 11 := by cases b <;> decide

theorem addrNat (n : Nat) (h : n < 2 ^ 64) : (addr n).toNat = n :=
  (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h)

private theorem countCheck {e : Env} {m : RMemory} {a : Args} {r : Relocated}
    (hm : Match e a r) {s : State} {i : Nat} (h : Head e m a s i) (hi : i ≤ a.boundSet.count) :
    ∃ t, Prefix e s t [event e 60, event e 64] ∧
      t.pc = e.base + addr (if i = a.boundSet.count then 92 else 68) ∧ Frame s t := by
  let flags := (AddWithCarry64 (val s 13) (~~~val s 10) true).2
  let q := (s.setPState flags).advancePC
  let t := q.setPC (e.base + addr (if i = a.boundSet.count then 92 else 68))
  have qp : q.pc = e.base + addr 64 := addPC h.pc
  have hc : ConditionHolds .CS q.pstate = decide (i = a.boundSet.count) := by
    change ConditionHolds .CS flags = _
    have hb := maxCount a.boundSet
    unfold flags
    rw [cmpAboveEqual, h.index, h.count, addrNat _ (by omega), addrNat _ (by omega)]
    by_cases eq : i = a.boundSet.count
    · simp [eq]
    · have hn : ¬ a.boundSet.count ≤ i := by omega
      simp [eq, hn]
  have ht : e.prog.evalInst (.bCond .CS 28) q = t := by
    rw [branchStep _ _ _ _ _ hc, qp]
    unfold t
    by_cases eq : i = a.boundSet.count <;> simp only [eq, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true] <;> rw [BitVec.add_assoc] <;> rfl
  have w1 := Prefix.one (s := s) (t := q) hm ⟨15, by decide⟩ [] h.code h.pc h.sp h.live
    rfl rfl (compareStep _ _ _ _) rfl
  have w2 := Prefix.one (s := q) (t := t) hm ⟨16, by decide⟩ [] h.code qp h.sp h.live rfl rfl ht rfl
  exact ⟨t, w1.append w2, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, (keepFlags _ _).trans (keepPC _ _)⟩⟩

private theorem load64Known (p : Program) (s : State) (dst src : Nat) (off address value : BitVec 64)
    (ha : val s src + off = address) (hr : s.mem.canRead address 8 = true)
    (hv : s.mem.read64 address = value) :
    p.evalInst (load64 dst src off) s = (put s dst value).advancePC := by
  rw [load64Step p s dst src off (by rw [ha]; exact hr), ha, hv]

private theorem edgeFrame (s : State) (v pc : BitVec 64) (flags : PState) :
    Frame s (((put s 14 v).advancePC.setPState flags).advancePC.setPC pc) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_,
    ((keepPut s 14 (by decide) v).trans (keepFlags ((put s 14 v).advancePC) flags)).trans
      (keepPC _ _)⟩
  all_goals exact getDifferent s 14 _ (by decide) (by decide) (by decide) v

private theorem edgeCheck {e : Env} {m : RMemory} {a : Args} {r : Relocated}
    (hm : Match e a r) {s : State} {i : Nat} (h : Head e m a s i) (hi : i < a.boundSet.count)
    {t : State} (ht : t.pc = e.base + addr 68) (f : Frame s t) :
    ∃ u, Prefix e t u [event e 68 [read (addr (limit a i))], event e 72, event e 76] ∧
      u.pc = e.base + addr (if sample m a ≤ threshold a.boundSet i then 92 else 80) ∧
      Frame t u := by
  let v := addr (threshold a.boundSet i)
  let q := (put t 14 v).advancePC
  let flags := (AddWithCarry64 (val q 2) (~~~val q 14) true).2
  let w := (q.setPState flags).advancePC
  let u := w.setPC (e.base + addr (if sample m a ≤ threshold a.boundSet i then 92 else 80))
  have qp : q.pc = e.base + addr 72 := addPC ht
  have wp : w.pc = e.base + addr 76 := addPC qp
  have tptr : val t 12 = addr (limit a i) := f.ptr.trans h.ptr
  have tea : val t 12 + (0 : BitVec 64) = addr (limit a i) :=
    (addZero (val t 12)).trans tptr
  have trd : t.mem.canRead (addr (limit a i)) 8 = true := by rw [f.mem]; exact h.read i hi
  have tv : t.mem.read64 (addr (limit a i)) = v := by rw [f.mem]; exact h.table i hi
  have hd : e.prog.evalInst (load64 14 12) t = q := load64Known e.prog t 14 12 0 _ v tea trd tv
  have hsample : val q 2 = addr (sample m a) :=
    (afterPutOther t 14 2 (by decide) (by decide) (by decide) v).trans (f.value.trans h.value)
  have hval : val q 14 = v := afterPutSame t 14 (by decide) v
  have hc : ConditionHolds .LS w.pstate = decide (sample m a ≤ threshold a.boundSet i) := by
    change ConditionHolds .LS flags = _
    unfold flags
    rw [cmpBelowEqual, hsample, hval]
    rw [sampleBits]
    change decide (sample m a ≤ v.toNat) = _
    exact congrArg (fun n => decide (sample m a ≤ n)) (addrNat _ (thresholdFits _ _ hi))
  have hu : e.prog.evalInst (.bCond .LS 16) w = u := by
    rw [branchStep _ _ _ _ _ hc, wp]
    unfold u
    by_cases eq : sample m a ≤ threshold a.boundSet i <;> simp only [eq, decide_true, decide_false,
      ite_true, ite_false, Bool.false_eq_true] <;> rw [BitVec.add_assoc] <;> rfl
  have raw : dataAccesses (load64 14 12) t = [read (addr (limit a i))] := by
    change [read (val t 12 + 0)] = _
    rw [tptr, addZero]
  have hcode : e.prog.CodeLoaded t.mem := f.mem.symm ▸ h.code
  have hsp := f.preserved.sp.trans h.sp
  have hlive := f.preserved.status.trans h.live
  have w1 := Prefix.one (s := t) (t := q) hm ⟨17, by decide⟩ [read (addr (limit a i))] hcode ht hsp hlive
    rfl rfl hd raw
  have w2 := Prefix.one (s := q) (t := w) hm ⟨18, by decide⟩ [] hcode qp hsp hlive
    rfl rfl (compareStep _ _ _ _) rfl
  have w3 := Prefix.one (s := w) (t := u) hm ⟨19, by decide⟩ [] hcode wp hsp hlive
    rfl rfl hu rfl
  exact ⟨u, (w1.append w2).append w3, rfl, edgeFrame t v _ flags⟩

theorem scanOne {e : Env} {m : RMemory} {a : Args} {r : Relocated}
    (hm : Match e a r) {s : State} {i : Nat} (h : Head e m a s i) (hi : i < chosen m a) :
    ∃ t, Prefix e s t (scanTrace e a i) ∧ Head e m a t (i + 1) ∧ t.mem = s.mem ∧ Preserved s t := by
  have hb : chosen m a ≤ a.boundSet.count := bucket_le_length _ _
  have hlt : i < a.boundSet.count := by omega
  have hn : i ≠ a.boundSet.count := by omega
  obtain ⟨v, w, hv, fv⟩ := countCheck hm h (by omega)
  rw [ite_eq_right hn] at hv
  obtain ⟨u, w', hu, fu⟩ := edgeCheck hm h hlt hv fv
  have f := fv.trans fu
  obtain ⟨_, hsmall⟩ := before_bucket (sample m a) a.boundSet.limits (i := i) hi
  have hgt : ¬sample m a ≤ threshold a.boundSet i := by
    rw [thresholdAt _ _ hlt]
    omega
  rw [ite_eq_right hgt] at hu
  let q := (put u 12 (addr (limit a (i + 1)))).advancePC
  let v' := (put q 13 (addr (i + 1))).advancePC
  let t := v'.setPC (e.base + addr 60)
  have pq : q.pc = e.base + addr 84 := addPC hu
  have pv : v'.pc = e.base + addr 88 := addPC pq
  have d1 : e.prog.evalInst (addImm 12 12 16) u = q := by
    rw [addImmStep, f.ptr, h.ptr]
    have ha : limit a i + 16 = limit a (i + 1) := by unfold limit; omega
    change (put u 12 (addr (limit a i) + addr 16)).advancePC = _
    rw [addrPlus, ha]
  have d2 : e.prog.evalInst (addImm 13 13 1) q = v' := by
    rw [addImmStep, valAdv, getDifferent _ _ _ (by decide) (by decide) (by decide), f.index, h.index]
    change (put q 13 (addr i + addr 1)).advancePC = _
    rw [addrPlus]
  have d3 : e.prog.evalInst (.b (-28)) v' = t := by
    rw [backStep, pv]
    unfold t
    congr 1
    bv_omega
  have hc : e.prog.CodeLoaded u.mem := f.mem.symm ▸ h.code
  have hz := f.preserved.sp.trans h.sp
  have hl := f.preserved.status.trans h.live
  have w1 := Prefix.one (s := u) (t := q) hm ⟨20, by decide⟩ [] hc hu hz hl rfl rfl d1 rfl
  have w2 := Prefix.one (s := q) (t := v') hm ⟨21, by decide⟩ [] hc pq hz hl rfl rfl d2 rfl
  have w3 := Prefix.one (s := v') (t := t) hm ⟨22, by decide⟩ [] hc pv hz hl rfl rfl d3 rfl
  have hkeep : Preserved s t := ((f.preserved.trans (keepPut u 12 (by decide) _)).trans
    (keepPut q 13 (by decide) _)).trans (keepPC v' _)
  refine ⟨t, (((w.append w').append w1).append w2).append w3,
    ⟨rfl, hc, hkeep.sp.trans h.sp, hkeep.status.trans h.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, f.mem, hkeep⟩
  · change val (put q 13 _) 0 = _
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide), valAdv,
      getDifferent _ _ _ (by decide) (by decide) (by decide), f.hist, h.hist]
  · change val (put q 13 _) 2 = _
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide), valAdv,
      getDifferent _ _ _ (by decide) (by decide) (by decide), f.value, h.value]
  · change val (put q 13 _) 10 = _
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide), valAdv,
      getDifferent _ _ _ (by decide) (by decide) (by decide), f.count, h.count]
  · change val (put q 13 _) 12 = _
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide), valAdv, getSame _ _ (by decide)]
  · exact getSame q 13 (by decide) _
  · intro j hj
    change u.mem.read64 _ = _
    rw [f.mem]
    exact h.table j hj
  · intro j hj
    change u.mem.canRead _ _ = _
    rw [f.mem]
    exact h.read j hj

theorem scanMany {e : Env} {m : RMemory} {a : Args} {r : Relocated}
    (hm : Match e a r) {s : State} (h : Head e m a s 0) (n : Nat) (hn : n ≤ chosen m a) :
    ∃ t, Prefix e s t ((List.range n).flatMap fun i => scanTrace e a i) ∧
      Head e m a t n ∧ t.mem = s.mem ∧ Preserved s t := by
  induction n with
  | zero =>
    exact ⟨s, Prefix.nil e s, h, rfl, ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨t, w, hh, hm', hp⟩ := ih (by omega)
    obtain ⟨u, w', hu, hm'', hp'⟩ := scanOne hm hh (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ⟨u, w.append w', hu, hm''.trans hm', hp.trans hp'⟩

theorem scanStop {e : Env} {m : RMemory} {a : Args} {r : Relocated}
    (hm : Match e a r) {s : State} (h : Head e m a s (chosen m a)) :
    ∃ t, Prefix e s t (stopTrace e m a) ∧ t.pc = e.base + addr 92 ∧ Frame s t := by
  have hb : chosen m a ≤ a.boundSet.count := bucket_le_length _ _
  obtain ⟨t, w, hp, ht⟩ := countCheck hm h hb
  by_cases htop : chosen m a = a.boundSet.count
  · simp only [htop, ite_true] at hp
    exact ⟨t, by simpa [stopTrace, htop] using w, hp, ht⟩
  · rw [ite_eq_right htop] at hp
    have hlt : chosen m a < a.boundSet.count := by omega
    obtain ⟨u, w', hu, hf⟩ := edgeCheck hm h hlt hp ht
    have hed : sample m a ≤ threshold a.boundSet (chosen m a) := by
      rw [thresholdAt _ _ hlt]
      exact at_bucket (sample m a) a.boundSet.limits hlt
    rw [ite_eq_left hed] at hu
    exact ⟨u, by simpa only [stopTrace, htop, ite_false] using w.append w', hu, ht.trans hf⟩

end Lantern.Proofs.ARM64.lantern_metrics_observe

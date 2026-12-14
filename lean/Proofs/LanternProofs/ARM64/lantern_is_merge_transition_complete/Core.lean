import LanternProofs.ARM64.lantern_is_merge_transition_complete.Flow

/-! Compose the actual scan and branch continuations until the epilogue. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def FrameBytes (e : Env) (s t : State) : Prop :=
  ∀ q, ¬Within (lenSlot e) 8 q → ¬Within (flagSlot e) 8 q → t.mem.read8 q = s.mem.read8 q

theorem FrameBytes.trans {e : Env} {s t u : State} (a : FrameBytes e s t) (b : FrameBytes e t u) :
    FrameBytes e s u := fun q hl hf => (b q hl hf).trans (a q hl hf)

theorem FrameBytes.ofMemory (e : Env) {s t : State} (h : t.mem = s.mem) : FrameBytes e s t :=
  fun q _ _ => congrArg (fun m : Arm64.Memory => m.read8 q) h

def finishAt (e : Env) (p : Preset) : Lantern.Reference.Address := wrapperPC e (atMain p 0xbc)

def gateTrace (e : Env) (p : Preset) (g : Gate) : List Event := [row e (gateAt p g)]

open Classical in
noncomputable def lastScansTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  (scanTrace e m a .feeAndHash ++ gateTrace e a.preset .shared) ++
    if Scan.feeAndHash.zero m a then scanTrace e m a .transactions else []

open Classical in
noncomputable def coreTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  (scanTrace e m a .packed ++ gateTrace e a.preset .packed) ++
  if Scan.packed.zero m a then
    (scanTrace e m a .words ++ gateTrace e a.preset .words) ++
    if Scan.words.zero m a then extraTrace e m a ++
      if extraCount m a = 0 then lastScansTrace e m a else gateTrace e a.preset .shared
    else gateTrace e a.preset .shared
  else gateTrace e a.preset .shared

theorem sharedZero {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (ha : Admit e m a) (hf : InFrame e m a s) (hp : s.pc = wrapperPC e (gateAt a.preset .shared))
    (hv : s.readReg64 (.gpr 0#5) = 0#64) :
    ∃ f ev, Prefix e s f ev ∧ ev.length = 1 ∧ InFrame e m a f ∧ FrameBytes e s f ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧ f.pc = finishAt e a.preset ∧ ev = gateTrace e a.preset .shared := by
  obtain ⟨f, ev, hr, hn, hf, hm, hv, hp, hevt⟩ := gate ha hf .shared hp 0#64 hv
  have hpc : gateAt a.preset .shared + gateDisp .shared = atMain a.preset 0xbc := by
    cases a.preset <;> decide
  exact ⟨f, ev, hr, hn, hf, FrameBytes.ofMemory e hm, hv, by simpa [hpc, finishAt] using hp, hevt⟩

open Classical in
theorem finishScans {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (he : Entry m a) (ha : Admit e m a) (hf : InFrame e m a s)
    (hp : s.pc = wrapperPC e (scanOffset a.preset .feeAndHash)) :
    ∃ f ev, Prefix e s f ev ∧ ev.length ≤ 513 ∧ InFrame e m a f ∧ FrameBytes e s f ∧
      f.readReg64 (.gpr 0#5) = (if Scan.feeAndHash.zero m a ∧ Scan.transactions.zero m a then 1#64 else 0#64) ∧
      f.pc = finishAt e a.preset ∧ ev = lastScansTrace e m a := by
  obtain ⟨u, us, hu, hlen, hup, huf, hv, hum, hue⟩ := runScan he ha hf .feeAndHash hp
  have hpc : u.pc = wrapperPC e (gateAt a.preset .shared) := by
    have h : scanOffset a.preset .feeAndHash + 28 = gateAt a.preset .shared := by cases a.preset <;> decide
    rw [hup, h]
  by_cases hz : Scan.feeAndHash.zero m a
  · rw [ite_eq_left hz] at hv
    obtain ⟨t, ts, ht, htn, htf, htm, _, htp, hte⟩ := gate ha huf .shared hpc 1#64 hv
    have hnext : t.pc = wrapperPC e (scanOffset a.preset .transactions) := by
      have h : gateAt a.preset .shared + 4 = scanOffset a.preset .transactions := by cases a.preset <;> decide
      simpa only [show ¬ (1#64 : Lantern.Reference.Address) = 0 by decide, ite_false, h] using htp
    obtain ⟨f, fs, hr, hn, hp, hf, hv, hm, hfe⟩ := runScan he ha htf .transactions hnext
    have hlast : scanOffset a.preset .transactions + 28 = atMain a.preset 0xbc := by cases a.preset <;> decide
    refine ⟨f, (us ++ ts) ++ fs, (Prefix.append hu ht).append hr, ?_, hf,
      (FrameBytes.trans hum (FrameBytes.ofMemory e htm)).trans hm, ?_, by rw [hp, hlast, finishAt], ?_⟩
    · simp only [List.length_append, hlen, htn, hn, Scan.length]
      decide
    · simpa only [hz, true_and] using hv
    · simp only [lastScansTrace, hz, ite_true, hue, hte, hfe, gateTrace]
  · rw [ite_eq_right hz] at hv
    obtain ⟨f, fs, hr, hn, hf, hm, hv, hp, hfe⟩ := sharedZero ha huf hpc hv
    refine ⟨f, us ++ fs, Prefix.append hu hr, ?_, hf, FrameBytes.trans hum hm, ?_, hp, ?_⟩
    · simp only [List.length_append, hlen, hn, Scan.length]
      decide
    · simpa only [hz, false_and, ite_false] using hv
    · simp only [lastScansTrace, hz, ite_false, hue, hfe, List.append_nil]

open Classical in
theorem completeScans {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (he : Entry m a) (ha : Admit e m a) (hf : InFrame e m a s)
    (hp : s.pc = wrapperPC e (scanOffset a.preset .packed)) :
    ∃ f ev, Prefix e s f ev ∧ ev.length ≤ 2730 ∧ InFrame e m a f ∧ FrameBytes e s f ∧
      f.readReg64 (.gpr 0#5) = (if headerZero m a then 1#64 else 0#64) ∧ f.pc = finishAt e a.preset ∧ ev = coreTrace e m a := by
  obtain ⟨u, us, hu, hlen, hup, huf, hv, hum, hue⟩ := runScan he ha hf .packed hp
  have hpc : u.pc = wrapperPC e (gateAt a.preset .packed) := by
    have h : scanOffset a.preset .packed + 28 = gateAt a.preset .packed := by cases a.preset <;> decide
    rw [hup, h]
  have hzDef : headerZero m a ↔ Scan.packed.zero m a ∧ Scan.words.zero m a ∧ extraCount m a = 0 ∧
      Scan.feeAndHash.zero m a ∧ Scan.transactions.zero m a := Iff.rfl
  by_cases hp : Scan.packed.zero m a
  · rw [ite_eq_left hp] at hv
    obtain ⟨t, ts, ht, htn, htf, htm, _, htp, hte⟩ := gate ha huf .packed hpc 1#64 hv
    have hnext : t.pc = wrapperPC e (scanOffset a.preset .words) := by
      have h : gateAt a.preset .packed + 4 = scanOffset a.preset .words := by cases a.preset <;> decide
      simpa only [show ¬ (1#64 : Lantern.Reference.Address) = 0 by decide, ite_false, h] using htp
    obtain ⟨w, ws, hw, hwn, hwp, hwf, hwv, hwm, hwe⟩ := runScan he ha htf .words hnext
    have hpre := (Prefix.append hu ht).append hw
    have hframe := (FrameBytes.trans hum (FrameBytes.ofMemory e htm)).trans hwm
    have hpc : w.pc = wrapperPC e (gateAt a.preset .words) := by
      have h : scanOffset a.preset .words + 28 = gateAt a.preset .words := by cases a.preset <;> decide
      rw [hwp, h]
    by_cases hzero : Scan.words.zero m a
    · rw [ite_eq_left hzero] at hwv
      obtain ⟨x, xs, hx, hxn, hxf, hxm, _, hxp, hxe⟩ := gate ha hwf .words hpc 1#64 hwv
      have hnext : x.pc = wrapperPC e (atMain a.preset 0x74) := by
        have h : gateAt a.preset .words + 4 = atMain a.preset 0x74 := by cases a.preset <;> decide
        simpa only [show ¬ (1#64 : Lantern.Reference.Address) = 0 by decide, ite_false, h] using hxp
      obtain ⟨y, ys, hy, hyn, hyf, hym, hyv, hyp, hye⟩ := checkExtra he ha hxf hnext
      have hpre := (hpre.append hx).append hy
      have hframe := (hframe.trans (FrameBytes.ofMemory e hxm)).trans (FrameBytes.ofMemory e hym)
      by_cases hc : extraCount m a = 0
      · have hpc : y.pc = wrapperPC e (scanOffset a.preset .feeAndHash) := by
          rw [ite_eq_left hc] at hyp
          exact hyp
        obtain ⟨f, fs, hr, hn, hf, hfm, hv, hfp, hfe⟩ := finishScans he ha hyf hpc
        refine ⟨f, _, hpre.append hr, ?_, hf, hframe.trans hfm, ?_, hfp, ?_⟩
        · simp only [List.length_append, hlen, htn, hwn, hxn, hyn, Scan.length]
          omega
        · simpa only [hzDef, hp, hzero, hc, true_and] using hv
        · simp only [coreTrace, hp, hzero, hc, ite_true, hue, hte, hwe, hxe, hye, hfe, gateTrace, List.append_assoc]
      · have hpc : y.pc = wrapperPC e (gateAt a.preset .shared) := by
          rw [ite_eq_right hc] at hyp
          exact hyp
        obtain ⟨f, fs, hr, hn, hf, hfm, hv, hfp, hfe⟩ := sharedZero ha hyf hpc hyv
        refine ⟨f, _, hpre.append hr, ?_, hf, hframe.trans hfm, ?_, hfp, ?_⟩
        · simp only [List.length_append, hlen, htn, hwn, hxn, hyn, hn, Scan.length]
          decide
        · simpa only [hzDef, hp, hzero, hc, true_and, false_and, ite_false] using hv
        · simp only [coreTrace, hp, hzero, hc, ite_true, ite_false, hue, hte, hwe, hxe, hye, hfe, gateTrace, List.append_assoc]
    · rw [ite_eq_right hzero] at hwv
      obtain ⟨x, xs, hx, hxn, hxf, hxm, hxv, hxp, hxe⟩ := gate ha hwf .words hpc 0#64 hwv
      have hpc : x.pc = wrapperPC e (gateAt a.preset .shared) := by
        have h : gateAt a.preset .words + gateDisp .words = gateAt a.preset .shared := by
          cases a.preset <;> decide
        rw [hxp, ite_eq_left (show (0#64 : Lantern.Reference.Address) = 0 from rfl), h]
      obtain ⟨f, fs, hr, hn, hf, hfm, hv, hfp, hfe⟩ := sharedZero ha hxf hpc hxv
      refine ⟨f, _, (hpre.append hx).append hr, ?_, hf,
        (hframe.trans (FrameBytes.ofMemory e hxm)).trans hfm, ?_, hfp, ?_⟩
      · simp only [List.length_append, hlen, htn, hwn, hxn, hn, Scan.length]
        decide
      · simpa only [hzDef, hp, hzero, true_and, false_and, ite_false] using hv
      · simp only [coreTrace, hp, hzero, ite_true, ite_false, hue, hte, hwe, hxe, hfe, gateTrace, List.append_assoc]
  · rw [ite_eq_right hp] at hv
    obtain ⟨x, xs, hx, hxn, hxf, hxm, hxv, hxp, hxe⟩ := gate ha huf .packed hpc 0#64 hv
    have hpc : x.pc = wrapperPC e (gateAt a.preset .shared) := by
      have h : gateAt a.preset .packed + gateDisp .packed = gateAt a.preset .shared := by
        cases a.preset <;> decide
      rw [hxp, ite_eq_left (show (0#64 : Lantern.Reference.Address) = 0 from rfl), h]
    obtain ⟨f, fs, hr, hn, hf, hfm, hv, hfp, hfe⟩ := sharedZero ha hxf hpc hxv
    refine ⟨f, _, (Prefix.append hu hx).append hr, ?_, hf,
      (FrameBytes.trans hum (FrameBytes.ofMemory e hxm)).trans hfm, ?_, hfp, ?_⟩
    · simp only [List.length_append, hlen, hxn, hn, Scan.length]
      decide
    · simpa only [hzDef, hp, false_and, ite_false] using hv
    · simp only [coreTrace, hp, ite_false, hue, hxe, hfe, gateTrace, List.append_assoc]

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

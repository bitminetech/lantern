import LanternProofs.X86_64.lantern_committee_cache_init.Exit
import LanternProofs.CommitteeCacheInitWrites

namespace Lantern.Proofs.X86_64.lantern_committee_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open lantern_committee_cache_size (put)

set_option maxRecDepth 4096
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

def countFits (m : Memory) (a : Args) : Prop :=
  count m a ≤ CommitteeCacheSize.maxValidators a.preset

instance (m : Memory) (a : Args) : Decidable (countFits m a) := inferInstanceAs (Decidable (_ ≤ _))

def bodyPath (e : Env) (a : Args) : List (Val × Instr) :=
  headerPath e a ++ (markersPath e a 4 ++ exitPath e a true)

def path (e : Env) (m : Memory) (a : Args) : List (Val × Instr) :=
  countPrefix e a ++
    if countFits m a then capacityPrefix e a ++
      (if required m a ≤ a.extent then bodyPath e a else exitPath e a false)
    else exitPath e a false

def observedData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  [⟨false, addr a.validators, 8⟩] ++
    (if countFits m a then [⟨false, addr a.cache, 8⟩] ++
      (if required m a ≤ a.extent then
        (writes a (count m a)).map (fun w => ⟨true, addr w.1, 8⟩) else [])
    else []) ++ [⟨false, e.cpu.regs.get .rsp, 8⟩]

theorem pathCloses (e : Env) (m : Memory) (a : Args) : closes 0 (path e m a) = true := by
  by_cases hf : countFits m a <;> by_cases hc : required m a ≤ a.extent <;> simp only [path, bodyPath, hf, hc, ↓reduceIte] <;> rfl

theorem pathBound (e : Env) (m : Memory) (a : Args) : (path e m a).length ≤ stepBound m a := by
  by_cases hf : countFits m a <;> by_cases hc : required m a ≤ a.extent <;>
    simp only [path, bodyPath, hf, hc, ↓reduceIte] <;> change _ ≤ 37 <;>
    first | (change 37 ≤ 37; decide) | (change 15 ≤ 37; decide) | (change 8 ≤ 37; decide)

private theorem writeRead (mem : Mem) (m : Memory) (a : Args)
    (he : entry m a) (hcap : required m a ≤ a.extent) :
    (markerWrites (headerWrites mem a (count m a)) a (count m a) 0 4).read =
      applyWrites mem.read a (count m a) := by
  have h : ∀ w ∈ writes a (count m a), Fits w.1 8 := by
    intro w hw
    have hb := (writeRange m a hcap w hw).2.1
    have hf := he.2.2.2.2.1
    unfold Fits at *
    omega
  let n := count m a
  have h1 := h (a.cache + 8, n) (by simp [writes, n])
  have h2 := h (a.cache + 16, 0) (by simp [writes])
  have hc : ∀ i < 4, Fits (cursor a n i) 8 := fun i hi => cursorFits m a hcap he (Nat.le_of_lt hi)
  have h3 := hc 0 (by decide)
  have h4 := hc 1 (by decide)
  have h5 := hc 2 (by decide)
  have h6 := hc 3 (by decide)
  let mem1 := mem.writeSize .q (addr (a.cache + 8)) (addr n)
  let mem2 := mem1.writeSize .q (addr (a.cache + 16)) (addr 0)
  let mem3 := mem2.writeSize .q (addr (cursor a n 0)) (addr 0)
  let mem4 := mem3.writeSize .q (addr (cursor a n 1)) (addr 0)
  let mem5 := mem4.writeSize .q (addr (cursor a n 2)) (addr 0)
  let mem6 := mem5.writeSize .q (addr (cursor a n 3)) (addr 0)
  have hm1 : mem1.read = writeWord mem.read (a.cache + 8) n := wordWrite mem _ _ h1
  have hm2 : mem2.read = writeWord mem1.read (a.cache + 16) 0 := wordWrite mem1 _ _ h2
  have hm3 : mem3.read = writeWord mem2.read (cursor a n 0) 0 := wordWrite mem2 _ _ h3
  have hm4 : mem4.read = writeWord mem3.read (cursor a n 1) 0 := wordWrite mem3 _ _ h4
  have hm5 : mem5.read = writeWord mem4.read (cursor a n 2) 0 := wordWrite mem4 _ _ h5
  have hm6 : mem6.read = writeWord mem5.read (cursor a n 3) 0 := wordWrite mem5 _ _ h6
  change mem6.read = _
  simp only [hm6, hm5, hm4, hm3, hm2, hm1, applyWrites_expanded, cursor, n]


theorem referenceWriteFrame (mem : Memory) (m : Memory) (a : Args)
    (hcap : required m a ≤ a.extent) :
    ∀ p, ¬writable m a p → applyWrites mem a (count m a) p = mem p := by
  intro p hp
  unfold applyWrites
  have h : ∀ w ∈ writes a (count m a), ¬Within w.1 8 p := by
    intro w hw hwithin
    have hr := writeRange m a hcap w hw
    exact hp ⟨by unfold Within at hwithin; omega, by unfold Within at hwithin; omega⟩
  generalize writes a (count m a) = list at h ⊢
  induction list generalizing mem with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun w hw => h w (.tail _ hw)), writeWord_outside _ _ _ _ (h x (.head _))]

structure Replay (e : Env) (m : Memory) (a : Args) where
  final : Cpu
  ran : Run e.fetch e.cpu (path e m a) final
  status : final.regs.get .rax = addr (evaluate a.preset (count m a) a.extent)
  mem : final.mem.read =
    if evaluate a.preset (count m a) a.extent = Status.OK then applyWrites m a (count m a) else m
  abi : machine.returned e final
  accesses : accessList (observations e.cpu (path e m a)) = observedData e m a
  stack : ∀ obs ∈ observations e.cpu (path e m a),
    obs.1.regs.get .rsp = e.cpu.regs.get .rsp ∨ obs.1.regs.get .rsp = savedSp e

theorem replay (e : Env) (m : Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) :
    Nonempty (Replay e m a) := by
  obtain ⟨pref, hpRun, hpPc, hpLive, hpMem, hpSp, hpOut, hpN, hpStatus, hpRegs,
    hpDf, hpMx, hpFs, hpGs, hpAccess, hpStack⟩ := initialCountRun e m a ha he
  have hpFrame : FramePreserved (savedCpu e) pref := by
    refine ⟨hpSp, hpLive.trans ha.2.live.symm, ?_, hpDf, hpMx, hpFs, hpGs⟩
    intro g hg
    have hv := hpRegs g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hv
  have hpCode : bytesLoaded (presetBytes a.preset) e.base pref.mem := by
    rw [hpMem]
    simpa only [ha.1.2.2.2.2.1] using ha.2.loaded
  have entryMem : e.cpu.mem.read = m := funext ha.2.memory
  change accessList (observations e.cpu (countPrefix e a)) = _ at hpAccess
  change ∀ obs ∈ observations e.cpu (countPrefix e a), _ at hpStack
  change pref.rip = e.base + addr (if countFits m a then 27 else 100) at hpPc
  by_cases hf : countFits m a
  · have hpPc' : pref.rip = e.base + addr 27 := by
      simpa only [countFits] using (by rw [hpPc, ite_eq_left hf] : pref.rip = e.base + addr 27)
    obtain ⟨cap⟩ := checkedCapacityRun e m a pref ha he hpLive hpPc' hpMem hpN hpOut hf
    have hcapMem := cap.mem.trans hpMem
    have hcapCode : bytesLoaded (presetBytes a.preset) e.base cap.out.mem := by rwa [cap.mem]
    have hcapFrame := hpFrame.trans cap.frame
    have hcapLive : Live cap.out := cap.frame.live.trans hpLive
    have hstatus := evaluate_fits a.preset (count m a) a.extent hf
    change evaluate a.preset (count m a) a.extent =
      (if required m a ≤ a.extent then Status.OK else Status.BUFFER_TOO_SMALL) at hstatus
    by_cases hc : required m a ≤ a.extent
    · have hcapPc : cap.out.rip = e.base + addr 54 := by rw [cap.pc, ite_eq_left hc]
      obtain ⟨head⟩ := initializeHeader e m a cap.out ha he hc hcapLive hcapPc hcapCode cap.output cap.validators
      have hheadLive : Live head.out := head.frame.live.trans hcapLive
      have hheadPc : head.out.rip = e.base + addr (if 0 < 4 then 83 else 98) := head.pc
      obtain ⟨markers⟩ := initializeMarkers e m a ha he hc 4 0 (by decide) head.out hheadLive hheadPc
        head.code head.cursorReg head.strideReg head.remaining
      have hd : evaluate a.preset (count m a) a.extent = Status.OK := by
        rw [hstatus, ite_eq_left hc]
      have hm : markers.out.mem.read = applyWrites e.cpu.mem.read a (count m a) := by
        rw [markers.mem, head.mem, hcapMem, writeRead _ _ _ he hc]
      have hframe := hcapFrame.trans (head.frame.trans markers.frame)
      obtain ⟨tail⟩ := returnReplay e m a markers.out true ha hframe markers.pc markers.code
        (fun p hp => by rw [hm, referenceWriteFrame _ _ _ hc _ hp])
      refine ⟨⟨tail.out, ?_, ?_, ?_, tail.abi, ?_, ?_⟩⟩
      · simp only [path, bodyPath, hf, hc, ↓reduceIte]
        exact hpRun.append (cap.ran.append (head.ran.append (markers.ran.append tail.ran)))
      · rw [tail.status, hd] <;> rfl
      · rw [tail.mem, hm, entryMem, hd, ite_eq_left rfl]
      · simp only [path, bodyPath, observedData, hf, hc, ↓reduceIte]
        rw [observeSplits hpRun, observeSplits cap.ran, observeSplits head.ran, observeSplits markers.ran,
          accessList_append, accessList_append, accessList_append, accessList_append, hpAccess,
          cap.accesses, head.accesses, markers.accesses, tail.accesses]
        rfl
      · intro obs ho
        simp only [path, bodyPath, hf, hc, ↓reduceIte] at ho
        rw [observeSplits hpRun, observeSplits cap.ran, observeSplits head.ran, observeSplits markers.ran] at ho
        simp only [List.mem_append] at ho
        rcases ho with hp | hh | hh | hh | hh
        · exact hpStack obs hp
        · exact Or.inr ((cap.stack obs hh).trans hpSp)
        · exact Or.inr ((head.stack obs hh).trans hcapFrame.sp)
        · exact Or.inr ((markers.stack obs hh).trans (hcapFrame.trans head.frame).sp)
        · exact tail.stack obs hh
    · have hcapPc : cap.out.rip = e.base + addr 100 := by rw [cap.pc, ite_eq_right hc]
      obtain ⟨tail⟩ := returnReplay e m a cap.out false ha hcapFrame hcapPc hcapCode (fun p _ => by rw [hcapMem])
      have hd : evaluate a.preset (count m a) a.extent = Status.BUFFER_TOO_SMALL := by
        rw [hstatus, ite_eq_right hc]
      refine ⟨⟨tail.out, ?_, ?_, ?_, tail.abi, ?_, ?_⟩⟩
      · simp only [path, hf, hc, ↓reduceIte]
        exact hpRun.append (cap.ran.append tail.ran)
      · rw [tail.status, cap.status, hd] <;> rfl
      · rw [tail.mem, hcapMem, entryMem, hd, ite_eq_right (by decide)]
      · simp only [path, observedData, hf, hc, ↓reduceIte]
        rw [observeSplits hpRun, observeSplits cap.ran, accessList_append, accessList_append,
          hpAccess, cap.accesses, tail.accesses]
        rfl
      · intro obs ho
        simp only [path, hf, hc, ↓reduceIte] at ho
        rw [observeSplits hpRun, observeSplits cap.ran] at ho
        simp only [List.mem_append] at ho
        rcases ho with hp | hh | hh
        · exact hpStack obs hp
        · exact Or.inr ((cap.stack obs hh).trans hpSp)
        · exact tail.stack obs hh
  · have hpPc' : pref.rip = e.base + addr 100 := by rw [hpPc, ite_eq_right hf]
    obtain ⟨tail⟩ := returnReplay e m a pref false ha hpFrame hpPc' hpCode (fun p _ => by rw [hpMem])
    have hd : evaluate a.preset (count m a) a.extent = Status.INVALID_OVERFLOW :=
      evaluate_overflow _ _ _ (Nat.lt_of_not_ge hf)
    refine ⟨⟨tail.out, ?_, ?_, ?_, tail.abi, ?_, ?_⟩⟩
    · simp only [path, hf, ↓reduceIte]
      exact hpRun.append tail.ran
    · rw [tail.status, hpStatus, hd] <;> rfl
    · rw [tail.mem, hpMem, entryMem, hd, ite_eq_right (by decide)]
    · simp only [path, observedData, hf, ↓reduceIte]
      rw [observeSplits hpRun, accessList_append, hpAccess, tail.accesses]
      rfl
    · intro obs ho
      simp only [path, hf, ↓reduceIte] at ho
      rw [observeSplits hpRun, List.mem_append] at ho
      exact ho.elim (hpStack obs) (tail.stack obs)

end Lantern.Proofs.X86_64.lantern_committee_cache_init

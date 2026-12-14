import LanternProofs.ARM64.lantern_committee_cache_init.Exit

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open lantern_committee_cache_size (r BytesRelation frameMem frameWrite setSuccess spFrame liftStep)

set_option maxRecDepth 4096
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

def successEvent (e : Env) : Event := ⟨e.base + 100, spFrame e.state, [], none⟩

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  prefixEvents e a ++
    (if ok m a then capacityEvents e a ++
      if required m a ≤ a.extent then
        headerEvents e a ++ markersEvents e a (count m a) 0 4 ++ [successEvent e]
      else []
     else []) ++ closeEvents e

def expectedMem (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Arm64.Memory :=
  if ok m a ∧ required m a ≤ a.extent then
    markersMem (headerMem (frameMem e.state) a (count m a)) a (count m a) 0 4
  else frameMem e.state

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e m a)
  returned : machine.returned e final
  status : final.readReg64 (r 0) = addr (evaluate a.preset (count m a) a.extent)
  mem : final.mem = expectedMem e m a
  footprint : BytesRelation (frameMem e.state) final.mem (writable m a)

private theorem identityBytes (mem : Arm64.Memory) (f : Lantern.Reference.Address → Prop) : BytesRelation mem mem f :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨pr⟩ := replayPrefix e m a ha he
  let F := frameMem e.state
  have Fr := frameWrite ha.2.stackBytes ha.2.stackRoom
  have fcode := loadAfterWrite Fr ha.1 ha.2.placed (fun q hq => (ha.2.stackApart q hq).1) ha.2.loaded
  by_cases hf : ok m a
  · obtain ⟨cap⟩ := replayCapacity e m a ha he hf pr
    have mc : cap.out.mem = F := cap.mem.trans pr.mem
    have hc : e.prog.CodeLoaded cap.out.mem := by rwa [mc]
    have runc : cap.out.status = .Running := cap.kept.running.trans pr.running
    have spc : cap.out.sp = spFrame e.state := cap.kept.sp.trans pr.sp
    have capRegs k (hk : (19 ≤ k ∧ k ≤ 28) ∨ k = 18) :
        cap.out.readReg64 (r k) = e.state.readReg64 (r k) :=
      (cap.kept.regs k ⟨by omega, by omega⟩).trans (pr.preserved k hk)
    have ov := evaluate_fits a.preset (count m a) a.extent hf
    have branch : e.prog.evalInst overflowBranch pr.s = pr.s.advancePC := by rw [pr.branch, ite_eq_left hf]
    by_cases hb : required m a ≤ a.extent
    · have capPC : cap.out.pc = e.base + addr 60 := by rw [cap.pc, ite_eq_left hb]
      have hRel : BytesRelation e.state.mem cap.out.mem (fun q => stack e q ∨ writable m a q) := by
        rw [mc]
        exact Fr.mono (fun _ h => Or.inl h)
      obtain ⟨head⟩ := replayHeader e m a cap.out he ha hb capPC hc hRel runc spc cap.cache cap.validators pr.countFits
      have hl : BytesRelation e.state.mem head.out.mem (fun q => stack e q ∨ writable m a q) :=
        hRel.trans (head.relation.mono (fun _ h => Or.inr h))
      obtain ⟨tail⟩ := replayMarkers e m a he ha hb 4 0 (by decide) head.out head.code hl
        (head.kept.running.trans runc) (head.kept.sp.trans spc)
        head.pc head.position head.distance head.remaining
      let S := tail.out
      let done := (S.writeReg64 (r 0) 0).advancePC
      have hp : S.pc = e.base + addr 100 := tail.pc
      have pd := pcAdvance hp
      have hSet : e.prog.evalInst setSuccess S = done := rfl
      have keepDone : Preserved cap.out done :=
        head.kept.trans (tail.kept.trans (preserveWrite S 0 (by decide) 0))
      have hm : BytesRelation F done.mem (writable m a) := by
        rw [← mc]
        exact head.relation.trans tail.relation
      have hg : done.readReg64 (r 0) = 0 := readAfterWriteSame S 0#5 (by decide) 0
      have hrd : S.status = .Running := tail.kept.running.trans (head.kept.running.trans runc)
      have hsd : S.sp = spFrame e.state := tail.kept.sp.trans (head.kept.sp.trans spc)
      obtain ⟨f, walk, abi, link, mem, status, vs, fs⟩ :=
        finish ha done pd (keepDone.sp.trans spc) (keepDone.running.trans runc) tail.code 0 hm hg
          (fun k hk => (keepDone.regs k ⟨by omega, by omega⟩).trans (capRegs k hk))
          (keepDone.vectors.trans (cap.kept.vectors.trans pr.vectors))
          (keepDone.fpStatus.trans (cap.kept.fpStatus.trans pr.fpStatus))
      have f25 := fetch ha.1 tail.code ⟨25, by decide⟩ hp rfl
      have ev25 : e.mkEvent setSuccess S = successEvent e := noDataEvent ha.1 hp hsd rfl
      have walkS := liftStep hSet hrd f25 rfl rfl walk
      rw [ev25] at walkS
      refine ⟨⟨f, ?_, ⟨abi, link, vs, fs⟩, ?_, ?_, ?_⟩⟩
      · simpa only [events, hf, hb, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
          using pr.walk branch (cap.walk (head.walk (tail.walk walkS)))
      · rw [status, ov, ite_eq_left (show CommitteeCacheSize.byteSize a.preset (count m a) ≤ a.extent from hb)]; rfl
      · change f.mem = _
        rw [mem]
        change tail.out.mem = _
        rw [tail.mem, head.mem, mc]
        simp only [expectedMem, F, hf, hb, and_self, ↓reduceIte]
      · rwa [mem]
    · have capPC : cap.out.pc = e.base + addr 104 := by rw [cap.pc, ite_eq_right hb]
      have hrel : BytesRelation F cap.out.mem (writable m a) := mc ▸ identityBytes F _
      obtain ⟨f, walk, abi, link, mem, status, vs, fs⟩ :=
        finish ha cap.out capPC spc runc hc 1 hrel cap.small capRegs
          (cap.kept.vectors.trans pr.vectors) (cap.kept.fpStatus.trans pr.fpStatus)
      refine ⟨⟨f, ?_, ⟨abi, link, vs, fs⟩, ?_, ?_, ?_⟩⟩
      · simpa only [events, hf, hb, ↓reduceIte, List.append_nil, List.append_assoc]
          using pr.walk branch (cap.walk walk)
      · rw [status, ov, ite_eq_right (show ¬CommitteeCacheSize.byteSize a.preset (count m a) ≤ a.extent from hb)]; rfl
      · rw [mem, mc]
        simp only [expectedMem, F, hf, hb, and_false, ↓reduceIte]
      · rwa [mem]
  · let failure := pr.s.setPC (pr.s.pc + 68)
    have branch : e.prog.evalInst overflowBranch pr.s = failure := by rw [pr.branch, ite_eq_right hf]
    have hpc : failure.pc = e.base + addr 104 := by
      change pr.s.pc + 68#64 = _
      rw [pr.pc, BitVec.add_assoc]
      rfl
    have hl : e.prog.CodeLoaded failure.mem := by change e.prog.CodeLoaded pr.s.mem; rwa [pr.mem]
    have hw : BytesRelation F failure.mem (writable m a) := by
      change BytesRelation F pr.s.mem (writable m a)
      rw [pr.mem]
      exact identityBytes F _
    have hov : CommitteeCacheSize.maxValidators a.preset < count m a := Nat.lt_of_not_ge hf
    obtain ⟨f, walk, abi, link, mem, status, vs, fs⟩ :=
      finish ha failure hpc pr.sp pr.running hl 4 hw pr.failed pr.preserved pr.vectors pr.fpStatus
    refine ⟨⟨f, ?_, ⟨abi, link, vs, fs⟩, ?_, ?_, ?_⟩⟩
    · simpa only [events, hf, ↓reduceIte, List.append_nil] using pr.walk branch walk
    · rw [status, evaluate_overflow _ _ _ hov]; rfl
    · rw [mem]
      change pr.s.mem = _
      rw [pr.mem]
      simp only [expectedMem, hf, false_and, ↓reduceIte]
    · rwa [mem]

end Lantern.Proofs.ARM64.lantern_committee_cache_init

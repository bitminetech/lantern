import LanternProofs.ARM64.AppMetObs.Events

namespace Lantern.ARM64.AppMetObs
open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.lantern_metrics_observe
open Lantern.Proofs.ARM64.lantern_node_eth1_check (wordCanWrite)
open Lantern.ARM64.AppObservationEvents

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

variable {e : Env} {m b : RMemory} {a : Args} {u s : State} {mem : Arm64.Memory}

def StoreSafe (a : Args) (p : BitVec 64) :=
  ∀ j < 8, Writable a (p + addr j)

theorem grant (h : admitted e m a) (rel : MemRel e a mem) {p} (hwrite : StoreSafe a p) :
    mem.canWrite p 8 = true :=
  wordCanWrite _ _ _ rel.perm (fun j hj => (h.2.writePerm _ (hwrite j hj)).2)

theorem keep (h : admitted e m a) (_he : Entry b a) (rel : MemRel e a mem) {p}
    (hwrite : StoreSafe a p) (v : BitVec 64) : MemRel e a (mem.write64 p v) := by
  have fit : Fits p.toNat 8 := by
    have h₀ := hwrite 0 (by decide)
    have h₇ := hwrite 7 (by decide)
    change Within a.plan.histogram 112 (p + 0#64) at h₀
    change Within a.plan.histogram 112 (p + 7#64) at h₇
    rw [BitVec.add_zero] at h₀
    unfold Within at h₀ h₇
    rw [BitVec.toNat_add, show (7#64).toNat = 7 from rfl] at h₇
    unfold Fits; omega
  have inside (q : BitVec 64) (hq : Within p.toNat 8 q) : Writable a q := by
    have hs := hwrite (q.toNat-p.toNat) (by unfold Within at hq;omega)
    rw [show p + addr (q.toNat-p.toNat) = q by
      apply BitVec.eq_of_toNat_eq
      have := q.isLt
      unfold Within at hq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega] at hs
    exact hs
  have := rel.write h fit v (fun q hq hw => h.2.dataApart _ (inside q hw) hq)
    (fun q hq hw => (h.1.apart q hq).2 (inside q hw))
  simpa [addr] using this

def Writes (a : Args) (s : State) (op : Instr) :=
  ∀ p, ⟨true,p,8⟩ ∈ dataAccesses op s → StoreSafe a p

private theorem savePair (h : admitted e m a) (he : Entry b a) (rel : MemRel e a s.mem)
    (hw : Writes a s pairStore) (prog : Program) :
    MemRel e a (prog.evalInst pairStore s).mem := by
  have w₀ : StoreSafe a (val s 0) := hw _ (by simp [dataAccesses,evalAddrMode,MemWidth.bytes])
  have w₈ : StoreSafe a (val s 0 + 8) := hw _ (by simp [dataAccesses,evalAddrMode,MemWidth.bytes])
  rw [pairStoreStep _ _ (grant h rel w₀) (grant h rel w₈)]
  exact keep h he (keep h he rel w₀ _) w₈ _

private theorem saveBucket (h : admitted e m a) (he : Entry b a) (rel : MemRel e a s.mem)
    (hw : Writes a s bucketStore) (prog : Program) :
    MemRel e a (prog.evalInst bucketStore s).mem := by
  have w := hw (val s 9 + (val s 13 <<< 3)) (by simp [dataAccesses,indexedEA,MemWidth.bytes])
  rw [indexedStoreStep _ _ (grant h rel w)]
  exact keep h he rel w _

private theorem sameLoad (p : Program) (s : State) (r b : Nat) (o : BitVec 64) :
    (p.evalInst (load64 r b o) s).mem = s.mem ∧ (p.evalInst (load32 r b o) s).mem = s.mem := by
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,State.writeReg,State.writeReg64,argReg]
  <;> constructor <;> split <;> rfl

private theorem pairRead (p : Program) (s : State) :
    (p.evalInst pairLoad s).mem = s.mem := by
  simp [Program.evalInst,execInstWithSvc,execLdp,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,State.writeReg,State.writeReg64,argReg]
  <;> split <;> rfl

private theorem bucketRead (p : Program) (s : State) :
    (p.evalInst bucketLoad s).mem = s.mem := by
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,State.writeReg,State.writeReg64,argReg]
  <;> split <;> rfl

theorem preserve (h : admitted e m a) (he : Entry b a) (rel : MemRel e a s.mem)
    (p : Relocated) (j : Fin 29) (prog : Program) (hw : Writes a s (instrs p)[j.val]!) :
    MemRel e a (prog.evalInst (instrs p)[j.val]! s).mem ∧
      Lantern.Proofs.ARM64.lantern_app_store_slot.event (instrs p)[j.val]! s =
        ⟨s.pc,s.sp,dataAccesses (instrs p)[j.val]! s,none⟩ := by
  obtain ⟨j,hj⟩ := j
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨?_,rfl⟩
  · change MemRel e a (prog.evalInst (load64 1 1) s).mem
    rw [(sameLoad _ _ _ _ _).1];exact rel
  · change MemRel e a (prog.evalInst (load64 2 2) s).mem
    rw [(sameLoad _ _ _ _ _).1];exact rel
  · change MemRel e a (prog.evalInst (pairLoad) s).mem
    rw [pairRead];exact rel
  · change MemRel e a (prog.evalInst (addImm 9 9 1) s).mem
    rw [addImmStep];exact rel
  · change MemRel e a (prog.evalInst (addShift 10 10 2 0) s).mem
    rw [addShiftStep _ _ _ _ _ _ (by decide)];exact rel
  · change MemRel e a (prog.evalInst (pairStore) s).mem
    exact savePair h he rel hw prog
  · change MemRel e a (prog.evalInst (.adr true (g 9) (adrpOffset p.descriptorPage)) s).mem
    rw [adrpStep];exact rel
  · change MemRel e a (prog.evalInst (addImm 9 9 (immLo p.descriptorLow)) s).mem
    rw [addImmStep];exact rel
  · change MemRel e a (prog.evalInst (addShift 9 9 1 4) s).mem
    rw [addShiftStep _ _ _ _ _ _ (by decide)];exact rel
  · change MemRel e a (prog.evalInst (load32 10 9) s).mem
    rw [(sameLoad _ _ _ _ _).2];exact rel
  · change MemRel e a (prog.evalInst (load32 11 9 8) s).mem
    rw [(sameLoad _ _ _ _ _).2];exact rel
  · change MemRel e a (prog.evalInst (.adr true (g 12) (adrpOffset p.limitsPage)) s).mem
    rw [adrpStep];exact rel
  · change MemRel e a (prog.evalInst (addImm 12 12 (immLo p.limitsLow)) s).mem
    rw [addImmStep];exact rel
  · change MemRel e a (prog.evalInst (addShift 12 12 11 4) s).mem
    rw [addShiftStep _ _ _ _ _ _ (by decide)];exact rel
  · change MemRel e a (prog.evalInst (clear 13) s).mem
    rw [clearStep];exact rel
  · change MemRel e a (prog.evalInst (cmp 13 10) s).mem
    rw [compareStep];exact rel
  · change MemRel e a (prog.evalInst (.bCond .CS 28) s).mem
    rw [branchStep _ _ _ _ _ rfl];exact rel
  · change MemRel e a (prog.evalInst (load64 14 12) s).mem
    rw [(sameLoad _ _ _ _ _).1];exact rel
  · change MemRel e a (prog.evalInst (cmp 2 14) s).mem
    rw [compareStep];exact rel
  · change MemRel e a (prog.evalInst (.bCond .LS 16) s).mem
    rw [branchStep _ _ _ _ _ rfl];exact rel
  · change MemRel e a (prog.evalInst (addImm 12 12 16) s).mem
    rw [addImmStep];exact rel
  · change MemRel e a (prog.evalInst (addImm 13 13 1) s).mem
    rw [addImmStep];exact rel
  · change MemRel e a (prog.evalInst (.b (-28)) s).mem
    rw [backStep];exact rel
  · change MemRel e a (prog.evalInst (addImm 9 0 16) s).mem
    rw [addImmStep];exact rel
  · change MemRel e a (prog.evalInst (bucketLoad) s).mem
    rw [bucketRead];exact rel
  · change MemRel e a (prog.evalInst (addImm 10 10 1) s).mem
    rw [addImmStep];exact rel
  · change MemRel e a (prog.evalInst (bucketStore) s).mem
    exact saveBucket h he rel hw prog
  · change MemRel e a (prog.evalInst (clear 0) s).mem
    rw [clearStep];exact rel
  · change MemRel e a (prog.evalInst (.ret (g 30)) s).mem
    rw [returnStep];exact rel

end Lantern.ARM64.AppMetObs

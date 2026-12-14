import LanternProofs.ARM64.lantern_metrics_observe.Steps

namespace Lantern.Proofs.ARM64.lantern_metrics_observe

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev RMemory := Lantern.Reference.Memory
abbrev read (p : BitVec 64) (n : Nat := 8) : DataAccess := ⟨false, p, n⟩
abbrev write (p : BitVec 64) (n : Nat := 8) : DataAccess := ⟨true, p, n⟩

def event (e : Env) (off : Nat) (ac : List DataAccess := []) : Event :=
  ⟨e.base + addr off, e.state.sp, ac, none⟩

def startTrace (e : Env) (a : Args) : List Event :=
  [event e 0 [read (addr a.selector)], event e 4 [read (addr a.value)],
    event e 8 [read (addr a.histogram), read (addr (a.histogram + 8))],
    event e 12, event e 16,
    event e 20 [write (addr a.histogram), write (addr (a.histogram + 8))]]

def setupTrace (e : Env) (a : Args) : List Event :=
  [event e 24, event e 28, event e 32, event e 36 [read (addr (descriptor a)) 4],
    event e 40 [read (addr (descriptor a + 8)) 4], event e 44, event e 48, event e 52, event e 56]

def scanTrace (e : Env) (a : Args) (i : Nat) : List Event :=
  [event e 60, event e 64, event e 68 [read (addr (limit a i))],
    event e 72, event e 76, event e 80, event e 84, event e 88]

def stopTrace (e : Env) (m : RMemory) (a : Args) : List Event :=
  let k := chosen m a
  [event e 60, event e 64] ++
    if k = a.boundSet.count then [] else [event e 68 [read (addr (limit a k))], event e 72, event e 76]

def finishTrace (e : Env) (m : RMemory) (a : Args) : List Event :=
  let p := addr (bucketAddress a (chosen m a))
  [event e 92, event e 96 [read p], event e 100, event e 104 [write p], event e 108, event e 112]

def path (e : Env) (m : RMemory) (a : Args) : List Event :=
  startTrace e a ++ setupTrace e a ++ ((List.range (chosen m a)).flatMap fun i => scanTrace e a i) ++
    stopTrace e m a ++ finishTrace e m a

structure Prefix (e : Env) (s t : State) (tr : List Event) : Prop where
  extend : ∀ {u tail}, DWalk e.prog e.mkEvent 0 t u tail → DWalk e.prog e.mkEvent 0 s u (tr ++ tail)

theorem Prefix.nil (e : Env) (s : State) : Prefix e s s [] := ⟨fun h => h⟩

theorem Prefix.append {e : Env} {s t u : State} {l r : List Event} (hx : Prefix e s t l)
    (hy : Prefix e t u r) : Prefix e s u (l ++ r) := by
  refine ⟨fun h => ?_⟩
  rw [List.append_assoc]
  exact hx.extend (hy.extend h)

theorem Prefix.one {e : Env} {a : Args} {p : Relocated} {s t : State} (hm : Match e a p)
    (i : Fin 29) (ac : List DataAccess)
    (hload : e.prog.CodeLoaded s.mem) (hpc : s.pc = e.base + addr (4 * i.val))
    (hsp : s.sp = e.state.sp) (hlive : s.status = .Running)
    (hnr : isReturn (instrs p)[i.val]! = false) (hnc : isCall (instrs p)[i.val]! = false)
    (hstep : e.prog.evalInst (instrs p)[i.val]! s = t)
    (haccess : dataAccesses (instrs p)[i.val]! s = ac) :
    Prefix e s t [event e (4 * i.val) ac] := by
  refine ⟨fun h => ?_⟩
  have hw : DWalk e.prog e.mkEvent 0 s _ (e.mkEvent (instrs p)[i.val]! s :: _) :=
    dwalk_flat_step hlive (fetch hm hload hpc) hnr hnc (hstep.symm ▸ h)
  have hev : e.mkEvent (instrs p)[i.val]! s = event e (4 * i.val) ac := by
    rw [hm.event]
    simp only [event, hpc, hsp, haccess]
  rw [hev] at hw
  exact hw

theorem close {e : Env} {a : Args} {p : Relocated} {s : State} (hm : Match e a p)
    (hload : e.prog.CodeLoaded s.mem) (hpc : s.pc = e.base + addr 112)
    (hsp : s.sp = e.state.sp) (hlive : s.status = .Running) :
    DWalk e.prog e.mkEvent 0 s (s.setPC (val s 30)) [event e 112] := by
  have hf := fetch hm hload (i := ⟨28, by decide⟩) hpc
  change e.prog.fetchMem s.mem s.pc = some (.ret (g 30)) at hf
  have hnext : (e.prog.evalInst (.ret (g 30)) s).status = .Running := by
    rw [returnStep]
    exact hlive
  have h := DWalk.last hlive hf (by rfl) hnext (mkEv := e.mkEvent)
  rw [returnStep] at h
  have hev : e.mkEvent (.ret (g 30)) s = event e 112 := by
    rw [hm.event]
    simp only [event, hpc, hsp]
    rfl
  rw [hev] at h
  exact h

theorem addPC {e : Env} {s : State} {off : Nat} (h : s.pc = e.base + addr off) :
    s.advancePC.pc = e.base + addr (off + 4) := by
  change s.pc + addr 4 = _
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem readAccess {e : Env} {m : RMemory} {a : Args} (ha : admitted e m a) {p n : Nat}
    (hf : Fits p n) (hr : ∀ q, Within p n q → MetricsObserve.readable m a q) :
    e.state.mem.canRead (addr p) n = true := by
  have h : ∀ j < n, e.state.mem.canRead (addr p + addr j) 1 = true := by
    intro j hj
    apply ha.2.readPerm
    rw [← BitVec.ofNat_add]
    exact hr _ (byte_within hf hj)
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall n fun j hj => ?_, allNoLazyFree_of_canRead1 n h⟩
  have h1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at h1
  exact h1.1

theorem writeAccess {e : Env} {m : RMemory} {a : Args} (ha : admitted e m a) {p : Nat}
    (hf : Fits p 8) (hr : ∀ q, Within p 8 q → MetricsObserve.writable m a q) :
    e.state.mem.canWrite (addr p) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  exact (ha.2.writePerm _ (hr _ (by rw [← BitVec.ofNat_add]; exact byte_within hf hj))).2

theorem loadedAfterWrite {e : Env} {m : RMemory} {a : Args} {p : Relocated} (hm : Match e a p)
    (ha : admitted e m a) {mem : Arm64.Memory} (hc : e.prog.CodeLoaded mem) {base : Nat}
    (hfits : Fits base 8) (hf : ∀ q, Within base 8 q → MetricsObserve.writable m a q) (v : BitVec 64) :
    e.prog.CodeLoaded (mem.write64 (addr base) v) := by
  unfold Arm64.Program.CodeLoaded at hc ⊢
  obtain ⟨hal, hfit, hread⟩ := hc
  refine ⟨hal, hfit, fun j hj => ?_⟩
  have hb : e.prog.base = e.base := by rw [hm.program]; rfl
  have hl : e.prog.code.length = 116 := by
    rw [hm.program, program, ofWords_code_length, Array.length_toList, wordsLength]
  have hj' : j < 116 := by rwa [hl] at hj
  let q := e.prog.base + addr j
  have hqt : q.toNat = e.base.toNat + j := by
    change (e.prog.base + addr j).toNat = _
    have hspan := ha.2.placed
    rw [hm.size] at hspan
    rw [hb, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hq : image e q := by unfold image Within; rw [hqt, hm.size]; omega
  have hnot : ¬Within base 8 q := fun hw => ha.2.dataApart q (hf q hw) hq
  obtain ⟨hr, hp, hs⟩ := hread j hj
  exact ⟨(read8_write64_outside mem base hfits v q hnot).trans hr,
    (perm_write64 mem (addr base) q v).trans hp,
    isLazyFree_write64_false mem (addr base) q v hs⟩

theorem readWord (mem : Arm64.Memory) (p : Nat) :
    mem.read64 (addr p) = (decode mem.read8 p).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change (mem.read64 (addr p)).toNat = (decode mem.read8 p).toNat
  rw [read64_toNat_eq_u64At mem mem.read8 (fun _ => rfl) p, decode_nat]

theorem writeWord (mem : Arm64.Memory) (p : Nat) (v : UInt64) (hf : Fits p 8) :
    WordWrite mem.read8 (mem.write64 (addr p) v.toBitVec).read8 p v := by
  refine ⟨?_, read8_write64_outside mem p hf v.toBitVec⟩
  exact readLE_write64 mem p v.toBitVec hf

end Lantern.Proofs.ARM64.lantern_metrics_observe

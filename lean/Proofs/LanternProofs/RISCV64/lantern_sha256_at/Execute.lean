import LanternProofs.RISCV64.lantern_sha256_at.Enter
import LanternProofs.RISCV64.lantern_sha256_at.Epilogue

/-! Compose the linked Sail execution through both overflow exits and successful SHA. -/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sha256_at

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.Sha256At
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_sha256_at.Decode
open Lantern.Proofs.RISCV64.lantern_sha256_at.Steps

def overflowEvents (e : Env) (a : Args) : List Event :=
  guardEvents e a ++ [⟨e.base + 48#64, stackSlot e, [], none⟩] ++ epilogueEvents e

def successEvents (e : Env) (a : Args) (sha : CPU) : List Event :=
  guardEvents e a ++ enterEvents e a ++ shaEvents e.textBytes e.base sha (shaCount sha) ++
    [⟨e.base + 46#64, stackSlot e, [], none⟩] ++ epilogueEvents e

structure Execution (e : Env) (m : Reference.Memory) (a : Args) (f : Final) (evs : List Event) : Prop where
  sail : SailWalk e.base (shaAddress e) e.textBytes e.sail e.cpu f.sail f.cpu evs
  returned : Returned e f
  ra : f.cpu.reg 1#5 = e.cpu.reg 1#5
  result : Sha256At.result m a (f.cpu.reg 10#5).toNat f.cpu.mem
  frame : ∀ p, ¬writable m a p → ¬stack e p → f.cpu.mem p = m p

theorem runFailure {e : Env} {m : Reference.Memory} {a : Args} (h : RunEnv e m a)
    {ms : SailMachine} {s : CPU} (ck : Checked e a ms s) (bad : ¬validSize a) :
    ∃ f, Execution e m a f (overflowEvents e a) := by
  have pc : s.pc = e.base + 48#64 := by rw [ck.pc, checkedPC, ite_eq_right bad]
  obtain ⟨ms', hs, hb, ha, hp⟩ := step_30 ck.board ck.agrees (placed h) h.fixed.2.2.2.1 ck.loaded pc
  let t := cpuStep s i30
  change StateAgrees ramWindowPred ms' t at ha
  have model : t = cpuPut (cpuAdvance s 2) 10#5 4#64 := rfl
  have tPC : t.pc = e.base + 50#64 := by rw [model, cpuPut_pc, cpuAdvance_pc, pc, BitVec.add_assoc]; rfl
  have tMem : t.mem = s.mem :=
    (congrArg CPU.mem model).trans (cpuAdvance_put_mem s 2 10#5 4#64)
  have tSP : t.reg 2#5 = stackSlot e :=
    (congrArg (fun x : CPU => x.reg 2#5) model).trans ((cpuAdvance_put_other s 2 10#5 2#5 (by decide) 4#64).trans ck.sp)
  have tStatus : t.reg 10#5 = 4#64 :=
    (congrArg (fun x : CPU => x.reg 10#5) model).trans (cpuPut_reg_eq _ 10#5 (by decide) _)
  have ready : ReadyToReturn e ms' t := by
    refine ⟨hb, ha, by rw [tMem]; exact ck.loaded, tPC, tSP, ?_, ?_⟩
    · rw [tMem, ck.mem]; exact restoreSlot h
    · intro r hr h2
      exact (congrArg (fun x : CPU => x.reg (BitVec.ofNat 5 r)) model).trans
        ((cpuAdvance_put_other s 2 10#5 _ (pres_not_ra_or_status hr).2 4#64).trans (ck.preserves r hr h2))
  obtain ⟨f, walked, returned, hRA, hMem, status⟩ := runEpilogue h ready
  have outside (p : Reference.Address) (out : ¬stack e p) : f.cpu.mem p = m p := by
    rw [hMem, tMem, ck.mem, sameOutsideSlot h p out, h.valid.memory]
  have ev : mkEvent s i30 = ⟨e.base + 48#64, stackSlot e, [], none⟩ := by
    change Event.mk s.pc (s.reg 2#5) [] none = _
    rw [pc, ck.sp]
  refine ⟨f, ⟨?_, returned, hRA, ?_, fun p _ out => outside p out⟩⟩
  · unfold overflowEvents
    rw [List.append_assoc, ← ev]
    apply ck.prepend
    exact prependStep (e := e) (s' := t) (i := i30)
      (fun eq => caller_ne_sha (placed h) ck.loaded.room 48 (by decide) (pc.symm.trans eq))
      hs (by decide) hp rfl ha walked
  · rw [Sha256At.result, ite_eq_right bad, status, tStatus]
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi
      have fit : Fits a.header 24 := by
        have := h.entry.2.2.1
        have := h.entry.2.2.2.1
        unfold Fits; omega
      exact outside _ (fun ht => (h.valid.stackApart _ ht).2.2 (Or.inl (addrWithin _ _ i fit hi)))
    · intro i hi
      exact outside _ (fun ht => (h.valid.stackApart _ ht).2.2 (Or.inr (addrWithin _ _ i h.entry.2.2.2.2.2.1 hi)))

def calleeCPU (e : Env) (s : CPU) : Crypto.RISCV64.CPU :=
  Lantern.Proofs.RISCV64.CryptoCall.toCryptoCPU s (shaPerm e.textBytes e.base)

private theorem returnSuccess {e : Env} {m : Reference.Memory} {a : Args} (h : RunEnv e m a)
    {mOut : SailMachine} {out : CPU} (bOut : ScalarBoard mOut)
    (aOut : StateAgrees ramWindowPred mOut out) (eOut : ShaExit e m a out) :
    ∃ f, SailWalk e.base (shaAddress e) e.textBytes mOut out f.sail f.cpu
      (⟨e.base + 46#64, stackSlot e, [], none⟩ :: epilogueEvents e) ∧ Returned e f ∧
      f.cpu.reg 1#5 = e.cpu.reg 1#5 ∧ f.cpu.mem = out.mem ∧ f.cpu.reg 10#5 = out.reg 10#5 := by
  obtain ⟨ms', hs, hb, ha, hp⟩ := step_2e bOut aOut (placed h) h.fixed.2.2.2.1 eOut.loaded eOut.pc
  let t := cpuStep out i2e
  change StateAgrees ramWindowPred ms' t at ha
  have tPC : t.pc = e.base + 50#64 := by
    change out.pc + 4#64 = _
    rw [eOut.pc, BitVec.add_assoc]; rfl
  have ready : ReadyToReturn e ms' t :=
    ⟨hb, ha, eOut.loaded, tPC, eOut.sp, eOut.slotRa, eOut.pres⟩
  obtain ⟨f, walked, returned, hRA, hMem, status⟩ := runEpilogue h ready
  have ev : mkEvent out i2e = ⟨e.base + 46#64, stackSlot e, [], none⟩ := by
    change Event.mk out.pc (out.reg 2#5) [] none = _
    rw [eOut.pc, eOut.sp]
  refine ⟨f, ?_, returned, hRA, hMem, status⟩
  rw [← ev]
  exact prependStep (e := e) (s' := t) (i := i2e)
    (fun eq => caller_ne_sha (placed h) eOut.loaded.room 46 (by decide) (eOut.pc.symm.trans eq))
    hs (by decide) hp rfl ha walked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem runSuccess {e : Env} {m : Reference.Memory} {a : Args} (h : RunEnv e m a)
    {ms : SailMachine} {s : CPU} (ck : Checked e a ms s) (good : validSize a) :
    ∃ f sha, ShaEntry e m a sha ∧
      Crypto.RISCV64.CallEntry (shaAddress e) (calleeCPU e sha) (bytesAt m a.bytes a.length) ∧
      Execution e m a f (successEvents e a sha) := by
  obtain ⟨mCall, sc, bCall, aCall, eCall, enter⟩ := enterSha h ck good
  obtain ⟨mOut, bOut, aOut, platform, eOut, ran, callEntry⟩ := runSha h bCall aCall eCall
  obtain ⟨f, walked', returned, hRA, hMem, status⟩ := returnSuccess h bOut aOut eOut
  refine ⟨f, sc, eCall, callEntry, ?_, returned, hRA, ?_, ?_⟩
  · unfold successEvents
    simp only [List.append_assoc, List.singleton_append]
    apply ck.prepend
    apply enter
    exact .callSha eCall.pc ran platform aOut walked'
  · rw [hMem, status, eOut.status]
    exact eOut.result
  · intro p hp ht
    rw [hMem]
    exact eOut.outside p (fun q => hp (Or.inl q)) (fun q => hp (Or.inr q)) ht

end Lantern.Proofs.RISCV64.lantern_sha256_at

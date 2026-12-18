import LanternProofs.RISCV64.lantern_get_consolidation_churn_limit.Equal
import LanternProofs.RISCV64.ConsolidationUpdate.Call

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

abbrev Site := Lantern.Proofs.RISCV64.EarlierConsolidation.Site
def label (a : Args) := if later a then "lantern_get_consolidation_churn_limit"
  else "lantern_get_consolidation_churn_limit"
def lateSite (l : Site) : Lantern.Proofs.RISCV64.GloasConsolidation.Site :=
  let c := l.chain
  ⟨c.callee,c.epoch,c.slot,c.preset,c.hi,c.lo,c.hi1,c.lo1,c.hi3,c.lo3⟩
def lateEnv (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) :=
  let b := target e a
  let c := { e with base := b, textBytes := 64, entryOffset := 0, cpu := s, sail := u, bound := 176 }
  { c with
    board := ScalarBoard u
    view := StateAgrees e.canRead u s
    placed := RAMWindow b 66 ∧ b.toNat % 4 = 0 ∧ Lantern.Proofs.RISCV64.GloasConsolidation.Loaded a.preset c (lateSite l) s
    imageRead := ∀ q, Within b.toNat 66 q → e.canRead q 1 = true
    execRun := Lantern.Proofs.RISCV64.BalanceChurn.SailDWalk e.canRead 0 }
def earlyEnv (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) :=
  let b := target e a
  let c := { e with base := b, textBytes := 54, entryOffset := 0, cpu := s, sail := u, bound := 224 }
  { c with
    board := ScalarBoard u
    view := StateAgrees e.canRead u s
    placed := RAMWindow b 56 ∧ b.toNat % 4 = 0 ∧ Lantern.Proofs.RISCV64.EarlierConsolidation.Loaded c l s
    imageRead := ∀ q, Within b.toNat 56 q → e.canRead q 1 = true
    execRun := Lantern.Proofs.RISCV64.BalanceChurn.SailDWalk e.canRead 0 }

def sub (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) :=
  if later a then lateEnv e a l u s else earlyEnv e a l u s
def depth (a : Args) := if later a then 176 else 224
def extent (a : Args) := if later a then 66 else 56
def size (a : Args) := if later a then 64 else 54
def bytes (a : Args) (l : Site) (i : Nat) :=
  if later a then Lantern.Proofs.RISCV64.GloasConsolidation.linkedByte a.preset l.chain.hi l.chain.lo i
  else Lantern.Proofs.RISCV64.EarlierConsolidation.linkedByte l.hi l.lo i

def layers (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) (b : Lantern.Reference.BalanceChurn.Args) : Prop :=
  if later a then Lantern.Proofs.RISCV64.GloasConsolidation.Layout a.preset (lateEnv e a l u s) b (lateSite l)
  else Lantern.Proofs.RISCV64.EarlierConsolidation.Layout (earlyEnv e a l u s) b l

structure Layout (e : Env) (a : Args) (l : Site) : Prop where
  name : e.calleeName (target e a) = label a
  placed : RAMWindow (target e a) (extent a)
  align : (target e a).toNat % 4 = 0
  loaded : ∀ i < size a, e.cpu.mem (target e a + addr i) = bytes a l i
  read : ∀ q, Within (target e a).toNat (extent a) q → e.canRead q 1 = true
  inner : layers e a l e.sail e.cpu a.toLimit
  separate : ∀ p, argumentByte a p → ¬stack e p

def machine : Lantern.Contract.Machine Args where
  Env := Contract.Env
  Final := Contract.Final
  admissible e m a := admitted e m a ∧ ∃ l, Layout e a l
  stack := stack
  exec := Exec
  returned := fun e f => Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout e a l) → (∃ l, Layout d a l) →
      ∃ l, Layout e a l ∧ Layout d a l

variable {l : Site}
theorem Call.inputs (ha : admitted e m a) (he : Entry .consolidation m a) (h : Call e m a u s) :
    SameConsolidation m s.mem a :=
  sameConsolidation he fun p hp => (h.original p (fun sk => (ha.2.stackApart p sk).2.1 hp)).symm

theorem tmpIn (ha : admitted e m a) {q : Addr} (h : Within (tmp e) 8 q) : stack e q :=
  localByte ha (i:=32) (by decide) h
theorem tmpSlot (ha : admitted e m a) (he : Entry .consolidation m a)
    (sep : ∀ p, argumentByte a p → ¬stack e p) :
    ActivationCall.Slot a.toLimit (tmp e) := by
  have ft : Fits (tmp e) 8 := localFit ha (i:=32) (by decide)
  have ts : ∀ p, Within (tmp e) 8 p → stack e p :=
    fun _ h => tmpIn ha h
  have len := slotInside he
  have scr := scratchHeader he
  have align : tmp e % 8 = 0 := by have := ha.2.spAligned;have := ha.2.stackRAM;unfold tmp low;omega
  refine ⟨⟨align,ft,?_,?_⟩,?_⟩
  · exact Lantern.Proofs.RISCV64.BalanceChurn.apart_of_not_both_within ft (stateFit he) (by decide) (by omega)
      (fun p h u => sep p (.inl (.inl (.inl u))) (ts p h))
  · exact Lantern.Proofs.RISCV64.BalanceChurn.apart_of_not_both_within ft (scratchFit he) (by decide) (by omega)
      (fun p h u => sep p (.inl (.inl (.inr (.inl u)))) (ts p h))
  · exact Lantern.Proofs.RISCV64.BalanceChurn.apart_of_not_both_within ft (cfgFit he) (by decide) (by decide)
      (fun p h u => sep p (.inl (.inr u)) (ts p h))


def reads (a : Args) (b : Reference.Memory) (t : Nat) (q : Reference.Address) :=
  Lantern.Reference.GetConsolidationChurnLimit.readable b (childArgs a t) q

theorem childRead (he : Entry .consolidation m a) (inp : SameConsolidation m s.mem a) {t : Nat} {p : Reference.Address}
    (hr : reads a s.mem t p) : readable a p := by
  exact inp.read he (tmp:=t) hr

theorem childImage (ha : admitted e m a) {q : Addr}
    (h : Within (target e a).toNat (extent a) q) : image e q := by
  have win := ha.1.placed.mp ha.2.placed
  have fit : e.base.toNat + e.textBytes ≤ 0x100000000 := win.2
  rw [ha.1.text] at fit
  unfold image
  rw [ha.1.text]
  unfold target off mode at h
  simp only at h
  unfold Within extent at *
  change e.base.toNat + (if later a then 306 else 296) ≤ 0x100000000 at fit
  change e.base.toNat ≤ q.toNat ∧ q.toNat < e.base.toNat + (if later a then 306 else 296)
  by_cases g : later a = true
  · rw [ite_eq_left g] at fit ⊢
    simp only [ite_eq_left g] at h
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 240 < 2^64),
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [ite_eq_right g] at fit ⊢
    simp only [ite_eq_right g] at h
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 240 < 2^64),
      Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem childStack (ha : admitted e m a) (h : Call e m a u s) {q : Addr}
    (sc : stack (sub e a l u s) q) : stack e q ∧ ¬Within (low e) 64 q := by
  have hl := lowFit ha
  unfold Fits at hl
  unfold sub at sc
  rw [stack,ha.2.stackBound]
  split at sc <;> simp only [stack,lateEnv,earlyEnv,Lantern.Proofs.RISCV64.ActivationChurn.child,h.sp,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : low e < 2^64)] at sc <;> unfold Within low at * <;> omega

theorem Call.copy (ha : admitted e m a) (h : Call e m a u s)
    {q : Addr} (nw : ¬e.canWrite q 1 = true) : s.mem q = e.cpu.mem q :=
  (h.original q (fun sk => nw (ha.2.stackPerm q sk).2)).trans (ha.2.memory q).symm

end Lantern.Proofs.RISCV64.ConsolidationUpdate

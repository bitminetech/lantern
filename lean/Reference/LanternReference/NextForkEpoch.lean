import EthLib.Consensus.Enr
import LanternReference.ComputeForkVersion
import LanternReference.NodeWindow

namespace Lantern.Reference.NextForkEpoch

open Lantern.Models Lantern.Contract
open EthLib.Consensus (Config BlobScheduleEntry FAR_FUTURE_EPOCH)

abbrev Args := ComputeForkVersion.Args
abbrev argsList := ComputeForkVersion.argsList

def Readable (a : Args) (p : Address) := Within a.epoch 8 p ∨ Within a.config 1928 p

structure Entry (_ : Memory) (a : Args) : Prop where
  epochAligned : a.epoch % 8 = 0
  epochFit : Fits a.epoch 8
  configAligned : a.config % 8 = 0
  configFit : Fits a.config 1928
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartEpoch : Apart a.out 8 a.epoch 8
  apartConfig : Apart a.out 8 a.config 1928

def future : Nat := 2^64 - 1
def limit (f : Fork) := if 6 ≤ f.number then 32 else 0
def epoch (m : Memory) (a : Args) := u64At m a.epoch
def fulu (m : Memory) (a : Args) := u64At m (a.config+96)
def count (m : Memory) (a : Args) := min (u64At m (a.config+400)) (limit a.fork)
def value (m : Memory) (a : Args) (d : Nat) := u64At m (a.config+d)

def records (m : Memory) (a : Args) : Nat → Nat → List BlobScheduleEntry
  | _, 0 => []
  | d, n+1 => ⟨UInt64.ofNat (value m a d), UInt64.ofNat (value m a (d+8))⟩ ::
      records m a (d+16) n

/-- The object's fork is the last known upgrade. Later forks are unscheduled. -/
def config (m : Memory) (a : Args) : Config :=
  { ComputeForkVersion.configAt m a.config with
    ALTAIR_FORK_EPOCH := if 1 ≤ a.fork.number then UInt64.ofNat (value m a 16) else FAR_FUTURE_EPOCH
    BELLATRIX_FORK_EPOCH := if 2 ≤ a.fork.number then UInt64.ofNat (value m a 32) else FAR_FUTURE_EPOCH
    CAPELLA_FORK_EPOCH := if 3 ≤ a.fork.number then UInt64.ofNat (value m a 48) else FAR_FUTURE_EPOCH
    DENEB_FORK_EPOCH := if 4 ≤ a.fork.number then UInt64.ofNat (value m a 64) else FAR_FUTURE_EPOCH
    ELECTRA_FORK_EPOCH := if 5 ≤ a.fork.number then UInt64.ofNat (value m a 80) else FAR_FUTURE_EPOCH
    FULU_FORK_EPOCH := if 6 ≤ a.fork.number then UInt64.ofNat (value m a 96) else FAR_FUTURE_EPOCH
    GLOAS_FORK_EPOCH := if 7 ≤ a.fork.number then UInt64.ofNat (value m a 112) else FAR_FUTURE_EPOCH

    BLOB_SCHEDULE := records m a 408 (count m a) }

def ref (m : Memory) (a : Args) :=
  (((config m a).nextDigestEpoch (UInt64.ofNat (epoch m a))).getD FAR_FUTURE_EPOCH).toNat

theorem countBound (m : Memory) (a : Args) : count m a ≤ 32 :=
  Nat.le_trans (Nat.min_le_right ..) (by unfold limit;split <;> decide)

theorem forkBound (f : Fork) : f.number ≤ 7 := by cases f <;> decide

theorem norm (m : Memory) (a : Args) (d : Nat) :
    (UInt64.ofNat (value m a d)).toNat = value m a d :=
  UInt64.toNat_ofNat_of_lt' (SeenSize.u64At_lt ..)

def improve (ep floor candidate best : Nat) :=
  if candidate < floor then best else if ep < candidate then min best candidate else best

def scan (m : Memory) (a : Args) (floor : Nat) : Nat → Nat → Nat → Nat
  | _, 0, best => best
  | d, n+1, best => scan m a floor (d+16) n (improve (epoch m a) floor (value m a d) best)

def answer (m : Memory) (a : Args) :=
  scan m a 0 16 a.fork.number (scan m a (fulu m a) 408 (count m a) future)

theorem improveBound {b : Nat} (h : b < 2^64) (e f v : Nat) : improve e f v b < 2^64 := by
  unfold improve
  split
  · exact h
  split
  · exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) h
  exact h

theorem scanBound (m : Memory) (a : Args) (f d n b : Nat) (h : b < 2^64) :
    scan m a f d n b < 2^64 := by
  induction n generalizing d b with
  | zero => exact h
  | succ n ih => exact ih _ _ (improveBound h ..)

private def FitsEpochs (xs : List UInt64) (e z : Nat) :=
  ∀ x ∈ xs, e < x.toNat → z ≤ x.toNat

private theorem le_scan (m : Memory) (a : Args) (floor d n b z : Nat) :
    z ≤ scan m a floor d n b ↔ z ≤ b ∧
      FitsEpochs (((records m a d n).map (·.EPOCH)).filter (floor ≤ ·.toNat)) (epoch m a) z := by
  induction n generalizing d b with
  | zero => simp [scan,records,FitsEpochs]
  | succ n ih =>
    rw [scan,ih,records]
    simp only [List.map_cons,List.filter_cons,norm,decide_eq_true_eq,improve]
    by_cases h : floor ≤ value m a d
    · simp only [h,ite_true,ite_eq_right (Nat.not_lt.mpr h),FitsEpochs,List.forall_mem_cons,norm]
      split <;> grind
    · simp only [ite_eq_right h,ite_eq_left (Nat.lt_of_not_ge h)]

private theorem sortedBound (xs : List UInt64) (ep : UInt64) (z : Nat)
    (sorted : xs.Pairwise (fun x y => x.toNat ≤ y.toNat)) :
    z ≤ ((xs.eraseDups.find? (ep < ·)).getD FAR_FUTURE_EPOCH).toNat ↔
      z ≤ future ∧ FitsEpochs xs ep.toNat z := by
  match xs with
  | [] => simp [FitsEpochs,show FAR_FUTURE_EPOCH.toNat = future from rfl]
  | x :: tail =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    rw [List.eraseDups_cons,List.find?_cons]
    by_cases after : ep < x
    · simp only [after,decide_true,Option.getD_some]
      have hx : ep.toNat < x.toNat := after
      constructor
      · intro h
        have top : x.toNat < 2^64 := x.toBitVec.isLt
        refine ⟨Nat.le_trans h (show x.toNat ≤ future by unfold future;omega),?_⟩
        intro y hy _
        rcases List.mem_cons.mp hy with rfl | m
        · exact h
        exact Nat.le_trans h (first _ m)
      · exact fun h => h.2 _ (List.mem_cons_self ..) hx
    · simp only [after,decide_false]
      rw [sortedBound _ _ _ (rest.filter _)]
      apply and_congr_right
      intro _
      constructor
      · intro h y hy late
        have ne : y ≠ x := by intro eq;subst y;exact after late
        exact h y (List.mem_filter.mpr ⟨(List.mem_cons.mp hy).resolve_left ne,by simp [ne]⟩) late
      · exact fun h y hy => h y (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1)
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le ..)


private def upgrades (cfg : Config) : List UInt64 :=
  [cfg.ALTAIR_FORK_EPOCH,
    cfg.BELLATRIX_FORK_EPOCH,
    cfg.CAPELLA_FORK_EPOCH,
    cfg.DENEB_FORK_EPOCH,
    cfg.ELECTRA_FORK_EPOCH,
    cfg.FULU_FORK_EPOCH,
    cfg.GLOAS_FORK_EPOCH,
    cfg.HEZE_FORK_EPOCH]

private def blobs (cfg : Config) :=
  (cfg.BLOB_SCHEDULE.map (·.EPOCH)).filter (cfg.FULU_FORK_EPOCH ≤ ·)

private theorem noChange (x : Option UInt64) :
    ((x.filter (· ≠ FAR_FUTURE_EPOCH)).getD FAR_FUTURE_EPOCH) = x.getD FAR_FUTURE_EPOCH := by
  cases x with
  | none => rfl
  | some v =>
    by_cases h : v = FAR_FUTURE_EPOCH
    · subst v;rfl
    · simp [Option.filter,h]

private theorem le_ref (m : Memory) (a : Args) (z : Nat) :
    z ≤ ref m a ↔ z ≤ future ∧ FitsEpochs (blobs (config m a)) (epoch m a) z ∧
      FitsEpochs (upgrades (config m a)) (epoch m a) z := by
  let c := config m a
  let raw := 0 :: upgrades c ++ blobs c
  let sorted := raw.mergeSort (· ≤ ·)
  have hs : sorted.Pairwise (fun x y => x.toNat ≤ y.toNat) := by
    have pw : sorted.Pairwise (fun x y => decide (x ≤ y) = true) := by
      apply List.pairwise_mergeSort
      · intro x y z h g
        simp only [decide_eq_true_eq,UInt64.le_iff_toNat_le] at *
        omega
      · intro x y
        simp only [Bool.or_eq_true,decide_eq_true_eq,UInt64.le_iff_toNat_le]
        exact Nat.le_total ..
    simpa only [decide_eq_true_eq,UInt64.le_iff_toNat_le] using pw
  have perm : sorted.Perm raw := List.mergeSort_perm ..
  rw [ref,Config.nextDigestEpoch,noChange]
  change z ≤ ((sorted.eraseDups.find? (UInt64.ofNat (epoch m a) < ·)).getD FAR_FUTURE_EPOCH).toNat ↔ _
  rw [sortedBound _ _ _ hs,UInt64.toNat_ofNat_of_lt' (show epoch m a < 2^64 from SeenSize.u64At_lt ..)]
  simp only [FitsEpochs,perm.mem_iff,raw,c,List.forall_mem_cons,List.forall_mem_append,
    UInt64.toNat_zero,Nat.not_lt_zero,false_implies,true_and]
  exact and_congr_right fun _ => and_comm

private theorem blobList (m : Memory) (a : Args) :
    blobs (config m a) =
      ((records m a 408 (count m a)).map (·.EPOCH)).filter (fulu m a ≤ ·.toNat) := by
  have sched : (config m a).BLOB_SCHEDULE = records m a 408 (count m a) := by simp only [config]
  by_cases active : 6 ≤ a.fork.number
  · have hf : (config m a).FULU_FORK_EPOCH = UInt64.ofNat (value m a 96) :=
      ite_eq_left active
    have cmp : (fun x : UInt64 => decide ((config m a).FULU_FORK_EPOCH ≤ x)) =
        (fun x : UInt64 => decide (fulu m a ≤ x.toNat)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,hf,UInt64.le_iff_toNat_le,norm]
      rfl
    unfold blobs
    rw [cmp,sched]
  · have nil : count m a = 0 := by simp [count,limit,active]
    rw [blobs,sched,nil]; rfl

private theorem forksList (m : Memory) (a : Args) (z : Nat) (top : z ≤ future) :
    FitsEpochs (upgrades (config m a)) (epoch m a) z ↔
      FitsEpochs (((records m a 16 a.fork.number).map (·.EPOCH)).filter (0 ≤ ·.toNat)) (epoch m a) z := by
  have far : FAR_FUTURE_EPOCH.toNat = future := rfl
  cases h : a.fork <;>
    simp [upgrades,config,ComputeForkVersion.configAt,h,Fork.number,FitsEpochs,records,far,top]

theorem ref_eq (m : Memory) (a : Args) : ref m a = answer m a := by
  have iff (z : Nat) : z ≤ ref m a ↔ z ≤ answer m a := by
    rw [le_ref,blobList,answer,le_scan,le_scan]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,(forksList m a z h.1).mp h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2,(forksList m a z h.1.1).mpr h.2⟩⟩
  exact Nat.le_antisymm ((iff _).mp (Nat.le_refl _)) ((iff _).mpr (Nat.le_refl _))

theorem refBound (m : Memory) (a : Args) : ref m a < 2^64 := by
  rw [ref_eq,answer]
  exact scanBound _ _ _ _ _ _ (scanBound _ _ _ _ _ _ (by decide))

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

def Writable (a : Args) (p : Address) := Within a.out 8 p

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

theorem post {m f : Memory} {a : Args} (w : Write m a.out (ref m a) f) :
    Post m a 0 f := ⟨⟨rfl,w.holds⟩,w.frame⟩

def spec : Spec Args where
  name := "lantern_next_fork_epoch"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.NextForkEpoch

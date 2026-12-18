import LanternProofs.X86_64.lantern_get_consolidation_churn_limit.Equal
import LanternProofs.ConsolidationCall
import LanternProofs.X86_64.ConsolidationUpdate.Program

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


abbrev Log := List (Val × Instr)
abbrev origin (e : Env) := e.base
abbrev Site := Lantern.Proofs.X86_64.EarlierConsolidation.Site
def later (a : Args) := decide (a.fork = Fork.gloas)
def target (e : Env) (a : Args) := e.base + (if later a then 224#64 else 224#64)
def lateSite (l : Site) : Lantern.Proofs.X86_64.GloasConsolidation.Site :=
  ⟨l.chain.callee,l.chain.epoch,l.chain.slot,l.chain.preset⟩

def lateEnv (e : Env) (a : Args) (l : Site) (s : Cpu) :=
  let c := { e with base := target e a, textSize := 80, entryOffset := 0, cpu := s, bound := 168, valid := True }
  { c with
    fetch := Lantern.Proofs.X86_64.GloasConsolidation.fetch a.preset c (lateSite l)
    loaded := fun mem => bytesLoaded (Lantern.Proofs.X86_64.GloasConsolidation.linkedBytes (Lantern.Proofs.X86_64.GloasConsolidation.disp c (lateSite l)) a.preset) c.base mem ∧
      (Lantern.Proofs.X86_64.GloasConsolidation.child c (lateSite l) s).loaded mem }

def earlyEnv (e : Env) (a : Args) (l : Site) (s : Cpu) :=
  let c := { e with base := target e a, textSize := 69, entryOffset := 0, cpu := s, bound := 216, valid := True }
  { c with
    fetch := Lantern.Proofs.X86_64.EarlierConsolidation.fetch c l
    loaded := fun mem => bytesLoaded (Lantern.Proofs.X86_64.EarlierConsolidation.linkedBytes (Lantern.Proofs.X86_64.EarlierConsolidation.disp c l)) c.base mem ∧
      (Lantern.Proofs.X86_64.EarlierConsolidation.child c l s).loaded mem }

def sub (e : Env) (a : Args) (l : Site) (s : Cpu) :=
  if later a then lateEnv e a l s else earlyEnv e a l s
def layers (e : Env) (a : Args) (l : Site) (s : Cpu) (b : Lantern.Reference.BalanceChurn.Args) : Prop :=
  if later a then Lantern.Proofs.X86_64.GloasConsolidation.Layout a.preset (lateEnv e a l s) b (lateSite l)
  else Lantern.Proofs.X86_64.EarlierConsolidation.Layout (earlyEnv e a l s) b l
def images (e : Env) (a : Args) (l : Site) (q : Val) :=
  if later a then (q - target e a).toNat < 80 ∨ Lantern.Proofs.X86_64.GloasConsolidation.images (lateSite l) q
  else (q - target e a).toNat < 69 ∨ Lantern.Proofs.X86_64.EarlierConsolidation.images l q

def fetch (e : Env) (a : Args) (l : Site) (s : Cpu) :=
  if (s.rip-e.base).toNat < 210 then fetchAt (imageBytes a.preset (later a)) (instrAt a.preset (later a)) e.base s
  else (sub e a l e.cpu).fetch s

structure Layout (e : Env) (a : Args) (l : Site) : Prop where
  text : e.textSize = 210
  offset : e.entryOffset = 0
  valid : e.valid = True
  code : e.fetch = fetch e a l
  loaded : e.loaded = (fun mem => bytesLoaded (imageBytes a.preset (later a)) e.base mem ∧
    (sub e a l e.cpu).loaded mem)
  canon : canonical (target e a) = true
  name : e.calleeName (target e a) = (if later a then "lantern_get_consolidation_churn_limit"
    else "lantern_get_consolidation_churn_limit")
  perm : ∀ q, (q - target e a).toNat < (if later a then 80 else 69) →
    e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q
  apart : ∀ p, Contract.code e p → ¬images e a l p
  inner : layers e a l e.cpu a.toLimit
  separate : ∀ p, argumentByte a p → ¬stack e p
  scratch : ∀ p, Within a.scratch a.scratchBytes p → e.authority.readable p ∧ e.authority.writable p

abbrev admitted (e : Env) (m : Memory) (a : Args) :=
  (∃ l, Layout e a l) ∧ Admissible (argsList a) (readable a) (writable .consolidation a) e m ∧ e.bound = 280

theorem initial (ha : admitted e m a) : bytesLoaded (imageBytes a.preset (later a)) e.base e.cpu.mem := by
  obtain ⟨_,h⟩ := ha.1
  have ld := ha.2.1.loaded
  rw [h.loaded] at ld
  exact ld.1

theorem getOp (ha : admitted e m a) (load : bytesLoaded (imageBytes a.preset (later a)) e.base s.mem)
    {op : Instr} (pc : s.rip = e.base + addr i) (hi : instrAt a.preset (later a) i = some op)
    (bound : i < 210 ∧ i + op.len ≤ 210) : e.fetch s = some op := by
  obtain ⟨_,h⟩ := ha.1
  have inside : (s.rip-e.base).toNat < 210 := by
    rw [pc];exact Lantern.Proofs.X86_64.EarlierConsolidation.offset_lt (by decide) bound.1
  rw [h.code,fetch,ite_eq_left inside]
  exact fetchAt_of_loaded _ _ _ _ i op load pc hi (by rw [bodySize];exact bound.2) (by omega)

theorem subFetch {l : Site} (h : Layout e a l) (s t : Cpu) (i : Instr)
    (hit : (sub e a l s).fetch t = some i) : e.fetch t = some i := by
  have img : images e a l t.rip := by
    unfold sub at hit
    unfold images
    split at hit
    next g =>
      rw [ite_eq_left g]
      change Lantern.Proofs.X86_64.GloasConsolidation.fetch a.preset (lateEnv e a l s) (lateSite l) t = some i at hit
      unfold Lantern.Proofs.X86_64.GloasConsolidation.fetch at hit
      split at hit
      next j hj =>
        left
        unfold fetchAt at hj
        dsimp only at hj
        split at hj
        next ins eq =>
          have z := Lantern.Proofs.X86_64.GloasConsolidation.instrAt_lt eq
          rw [Lantern.Proofs.X86_64.GloasConsolidation.linkedBytes_size] at z
          exact z
        next => contradiction
      next =>
        right
        change lantern_get_total_active_balance.combinedFetch _ _ _ _ _ _ _ = _ at hit
        unfold lantern_get_total_active_balance.combinedFetch at hit
        split at hit
        next j hj =>
          left
          unfold fetchAt at hj
          dsimp only at hj
          split at hj
          next ins heq =>
            have lt := lantern_get_total_active_balance.instrAt_lt heq
            rw [lantern_get_total_active_balance.linkedBytes_size] at lt
            exact lt
          next => contradiction
        next => exact Or.inr (lantern_get_total_active_balance.c1Fetch_off_lt hit)
    next g =>
      rw [ite_eq_right g]
      change Lantern.Proofs.X86_64.EarlierConsolidation.fetch (earlyEnv e a l s) l t = some i at hit
      unfold Lantern.Proofs.X86_64.EarlierConsolidation.fetch at hit
      split at hit
      next j hj =>
        left
        unfold fetchAt at hj
        dsimp only at hj
        split at hj
        next ins eq =>
          have z := Lantern.Proofs.X86_64.EarlierConsolidation.instrAt_lt eq
          rw [Lantern.Proofs.X86_64.EarlierConsolidation.linkedBytes_size] at z
          exact z
        next => contradiction
      next =>
        right
        exact Lantern.Proofs.X86_64.EarlierConsolidation.calleeImage (e:=earlyEnv e a l s) (l:=l) (s:=s) hit
  have absent : ¬(t.rip-e.base).toNat < 210 := fun cp =>
    h.apart _ (by unfold Contract.code;rw [h.text];exact cp) img
  rw [h.code,fetch,ite_eq_right absent]
  unfold sub at hit ⊢
  split <;> rename_i g
  · rw [ite_eq_left g] at hit;exact hit
  · rw [ite_eq_right g] at hit;exact hit

end Lantern.Proofs.X86_64.ConsolidationUpdate

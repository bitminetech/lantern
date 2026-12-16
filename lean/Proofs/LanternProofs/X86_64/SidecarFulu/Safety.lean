import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Execution


namespace Lantern.Proofs.X86_64.SidecarFulu

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}


variable {o : Outcome} {tr : Trace} {rd : List Val}
open GetBlobParameters (blobScheduleCount configSize)
theorem closesTrace (ob : o ≠ .high → o ≠ .empty → Observed g e m a c tr rd) :
    closes 0 (trace g e a c tr o) = true ∧ (trace g e a c tr o).length ≤ stepBound m a := by
  by_cases early : o = .high ∨ o = .empty
  · rcases early with rfl|rfl <;> exact ⟨rfl,by simp [trace,lastTrace,stepBound]⟩
  obtain ⟨ne,nt⟩ := not_or.mp early
  obtain ⟨cl,sz,_⟩ := ob ne nt
  have last : closes 0 (suffix e o) = true := by cases o <;> first | rfl | contradiction
  have eq : trace g e a c tr o = beforeCall g e a c ++ (tr ++ suffix e o) := by
    cases o <;> first | rfl | contradiction
  rw [eq]
  constructor
  · refine BuilderPaymentQuorum.closes_call_compose (tC := tr) (tPost := suffix e o)
      (tPre := [row e 0 f0, row e 4 f4, row e 9 f9, row e 14 f14, row e 21 f21, row e 29 f29, row e 31 f31, row e 36 f36, row e 38 f38, row e 42 (shrSlot a.preset), row e 46 f46, row e 50 f50, row e 53 f53]) (pCall := row e 58 (f58 (disp g e c))) ?_ rfl rfl cl last
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  · cases o <;> simp [beforeCall,suffix,lastTrace,stepBound] <;> omega

theorem wordVisible {x n b : Nat} {p : Val} (fit : Fits x n) (le : x ≤ b) (lt : b+8 ≤ x+n)
    (hp : p ∈ visible e (addr b)) : Within x n p := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  rw [← BitVec.ofNat_add]
  exact byte fit le lt (List.mem_range.mp hj)

theorem safeOut (he : Entry m a) {p : Val} (hp : p ∈ writes e a o) : Within a.out 8 p := by
  apply wordVisible (e := e) he.outFit (Nat.le_refl _) (Nat.le_refl _)
  unfold writes at hp
  split at hp <;> simpa using hp

theorem safeIn (he : Entry m a) (hf : a.era = .fulu)
    (ob : o ≠ .high → o ≠ .empty → Observed g e m a c tr rd) {p : Val}
    (hp : p ∈ reads e a rd o) : readable m a p := by
  have field (i : Nat) (lt : i+8 ≤ 72) (hit : p ∈ visible e (addr a.sidecar + addr i)) :
      readable m a p := by
    rw [← BitVec.ofNat_add] at hit
    apply Or.inl
    have fit := he.sideFit
    rw [sideSize hf] at fit ⊢
    exact wordVisible fit (by omega) (by omega) hit
  have cfg (h : o ≠ .high) (k : o ≠ .empty) (hit : p ∈ rd) : readable m a p := by
    obtain ⟨s,sc,_,_,rfl⟩ := (ob h k).log
    apply Or.inr
    have fit := he.sourceFit
    rw [sourceSize hf] at fit ⊢
    rcases List.mem_append.mp hit with cnt|loop
    · exact wordVisible fit (by unfold GetBlobParameters.blobScheduleCountOffset;omega)
        (by unfold configSize GetBlobParameters.blobScheduleCountOffset;omega) cnt
    · exact Lantern.Proofs.X86_64.lantern_get_blob_parameters.loopReads_readable
        s.mem.read (inputs g e a) e fit (blobScheduleCount s.mem.read a.source)
        (by rw [← sc.count];exact he.count hf) p loop
  cases o <;> simp only [reads,List.mem_append] at hp
  · exact field 8 (by decide) hp
  · rcases hp with (hp|hp)
    exact field 8 (by decide) hp
    exact field 40 (by decide) hp
  · rcases hp with ((((hp|hp)|hp)|hp)|hp)
    exact field 8 (by decide) hp
    exact field 40 (by decide) hp
    exact field 64 (by decide) hp
    exact cfg (by decide) (by decide) hp
    exact field 40 (by decide) hp
  · rcases hp with (((((hp|hp)|hp)|hp)|hp)|hp)
    exact field 8 (by decide) hp
    exact field 40 (by decide) hp
    exact field 64 (by decide) hp
    exact cfg (by decide) (by decide) hp
    exact field 40 (by decide) hp
    exact field 24 (by decide) hp
  · rcases hp with ((((((hp|hp)|hp)|hp)|hp)|hp)|hp)
    exact field 8 (by decide) hp
    exact field 40 (by decide) hp
    exact field 64 (by decide) hp
    exact cfg (by decide) (by decide) hp
    exact field 40 (by decide) hp
    exact field 24 (by decide) hp
    exact field 56 (by decide) hp
  · rcases hp with ((((((hp|hp)|hp)|hp)|hp)|hp)|hp)
    exact field 8 (by decide) hp
    exact field 40 (by decide) hp
    exact field 64 (by decide) hp
    exact cfg (by decide) (by decide) hp
    exact field 40 (by decide) hp
    exact field 24 (by decide) hp
    exact field 56 (by decide) hp

end Lantern.Proofs.X86_64.SidecarFulu

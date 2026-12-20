import LanternProofs.X86_64.StorePrune.EmptyOps

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem runAbsent (ha : Admitted e m a) (start : (backend e m a).scan 0 s) :
    ∃ t, (backend e m a).done .unknown t ∧ Block e a s t [.absent] 3 ∧ bytes t = bytes s := by
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13,grsi⟩ := start
  obtain ⟨s79,h79,l79,w79,m79⟩ := op79 ha h (True) (by
    exact iff_true_intro gr13)
  have b79 : s79.mem = s.mem := m79
  rw [ite_true] at h79
  obtain ⟨s396,h396,l396,v396,w396,m396⟩ := op396 ha h79
  have b396 : s396.mem = s.mem := ((m396).trans (b79))
  refine ⟨s396,⟨h396,v396⟩,?_,by unfold bytes;rw [b396]⟩
  constructor
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (l79.join l396)
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    exact fun _ h => False.elim (List.not_mem_nil h)
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b396]

theorem runInitialize {f : Nat} (ha : Admitted e m a) (start : (backend e m a).hit f s) :
    ∃ t, (backend e m a).marking f 0 t ∧ Block e a s t [.initialize] 2 ∧ bytes t = bytes s := by
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13⟩ := start
  obtain ⟨s139,h139,l139,v139,w139,m139⟩ := op139 ha h
  have b139 : s139.mem = s.mem := m139
  obtain ⟨s142,h142,l142,v142,w142,m142⟩ := op142 ha h139
  have b142 : s142.mem = s.mem := ((m142).trans (b139))
  refine ⟨s142,⟨h142,
    ((w142 .rbx (by decide)).trans (((w139 .rbx (by decide)).trans (grbx)))),
    ((w142 .r12 (by decide)).trans (((w139 .r12 (by decide)).trans (gr12)))),
    ((w142 .rbp (by decide)).trans (((w139 .rbp (by decide)).trans (grbp)))),
    ((w142 .r14 (by decide)).trans (((w139 .r14 (by decide)).trans (gr14)))),
    ((w142 .r13 (by decide)).trans (((w139 .r13 (by decide)).trans (gr13)))),
    ((w142 .r15 (by decide)).trans (v139)),
    v142⟩,?_,by unfold bytes;rw [b142]⟩
  constructor
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (l139.join l142)
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    exact fun _ h => False.elim (List.not_mem_nil h)
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b142]

end Lantern.Proofs.X86_64.StorePrune

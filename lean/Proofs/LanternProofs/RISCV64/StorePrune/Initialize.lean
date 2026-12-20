import LanternProofs.RISCV64.StorePrune.EmptyOps

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem runAbsent (ha : Admitted e m a) (start : (backend e m a).scan 0 s) :
    ∃ t, (backend e m a).done .unknown t ∧ Block e a s t [.absent] 3 ∧ bytes t = bytes s := by
  obtain ⟨h,g9,g19,g18,g21,g31,g20,g12,g13,g14,g15⟩ := start
  obtain ⟨s94,h94,l94,w94,m94⟩ := op94 ha h (True) (by
    exact iff_true_intro g20)
  have b94 : s94.cpu.mem = s.cpu.mem := m94
  rw [ite_true] at h94
  obtain ⟨s394,h394,l394,w394⟩ := op394 ha h94
  have b394 : s394.cpu.mem = s.cpu.mem := ((w394.mem).trans (b94))
  refine ⟨s394,⟨h394,w394.value⟩,?_,by unfold bytes;rw [b394]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (l94.join l394)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b394]

theorem runInitialize {f : Nat} (ha : Admitted e m a) (start : (backend e m a).hit f s) :
    ∃ t, (backend e m a).marking f 0 t ∧ Block e a s t [.initialize] 2 ∧ bytes t = bytes s := by
  obtain ⟨h,g9,g19,g18,g21,g31,g20⟩ := start
  obtain ⟨s138,h138,l138,w138⟩ := op138 ha h
  have b138 : s138.cpu.mem = s.cpu.mem := w138.mem
  obtain ⟨s140,h140,l140,w140⟩ := op140 ha h138
  have b140 : s140.cpu.mem = s.cpu.mem := ((w140.mem).trans (b138))
  refine ⟨s140,⟨h140,
    ((w140.other 9 (by decide)).trans (((w138.other 9 (by decide)).trans (g9)))),
    ((w140.other 19 (by decide)).trans (((w138.other 19 (by decide)).trans (g19)))),
    ((w140.other 18 (by decide)).trans (((w138.other 18 (by decide)).trans (g18)))),
    ((w140.other 21 (by decide)).trans (((w138.other 21 (by decide)).trans (g21)))),
    ((w140.other 31 (by decide)).trans (((w138.other 31 (by decide)).trans (g31)))),
    ((w140.other 20 (by decide)).trans (((w138.other 20 (by decide)).trans (g20)))),
    ((w140.other 22 (by decide)).trans (w138.value)),
    w140.value⟩,?_,by unfold bytes;rw [b140]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (l138.join l140)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b140]

end Lantern.Proofs.RISCV64.StorePrune

import LanternProofs.RISCV64.StorePrune.TransitionOps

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


theorem runBeginCopy {f : Nat} (ha : Admitted e m a) (start : (backend e m a).marking f a.blocks s) :
    ∃ t, (backend e m a).copying f f t ∧ Block e a s t [.beginCopy] 3 ∧ bytes t = bytes s := by
  obtain ⟨h,g9,g19,g18,g21,g31,g20,g22,g23⟩ := start
  obtain ⟨s142,h142,l142,w142,m142⟩ := op142 ha h (True) (by
    rw [g19,g22];exact iff_true_intro (Nat.le_refl _))
  have b142 : s142.cpu.mem = s.cpu.mem := m142
  rw [ite_true] at h142
  obtain ⟨s210,h210,l210,w210⟩ := op210 ha h142
  have g210v : s210.cpu.reg 22 = addr (f) := by
    rw [w210.value,((w142 20).trans (g20))]
  have b210 : s210.cpu.mem = s.cpu.mem := ((w210.mem).trans (b142))
  refine ⟨s210,⟨h210,
    ((w210.other 9 (by decide)).trans (((w142 9).trans (g9)))),
    ((w210.other 19 (by decide)).trans (((w142 19).trans (g19)))),
    ((w210.other 18 (by decide)).trans (((w142 18).trans (g18)))),
    ((w210.other 21 (by decide)).trans (((w142 21).trans (g21)))),
    ((w210.other 31 (by decide)).trans (((w142 31).trans (g31)))),
    ((w210.other 20 (by decide)).trans (((w142 20).trans (g20)))),
    g210v,
    ((w210.other 23 (by decide)).trans (((w142 23).trans (g23))))⟩,?_,by unfold bytes;rw [b210]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (l142.join l210)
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
  · intro x _;unfold bytes;rw [b210]

theorem runBeginVotes {f : Nat} (ha : Admitted e m a) (he : Entry m a)
    (start : (backend e m a).copying f a.blocks s) (inv : Rows m (bytes s) a f a.blocks) :
    ∃ t, (backend e m a).voting f 0 t ∧ Block e a s t [.beginVotes] 6 ∧ bytes t = bytes s := by
  have hdr (p : Nat) (lim : p+8 ≤ 2224) :
      u64At (bytes s) (a.store+p) = u64At m (a.store+p) := by
    have sz := extent he
    apply wordEq (by unfold Fits;omega)
    intro q hq
    apply inv.outside
    · unfold Within at *;omega
    · unfold Within base at *;rw [show fixed = 2224 by rfl];omega
  have ro : Read a (a.store+280) := headerRead he (by decide) (by decide)
  have rn : Read a (a.store+288) := headerRead he (by decide) (by decide)
  have vo := (hdr 280 (by decide)).trans he.offset
  have vn := (hdr 288 (by decide)).trans he.votes
  unfold bytes at vo vn
  obtain ⟨h,g9,g19,g18,g21,g31,g20,g22,g23⟩ := start
  obtain ⟨s212,h212,l212,w212,m212⟩ := op212 ha h (True) (by
    rw [g19,g22];exact iff_true_intro (Nat.le_refl _))
  have b212 : s212.cpu.mem = s.cpu.mem := m212
  rw [ite_true] at h212
  obtain ⟨s320,h320,l320,w320⟩ := op320 ha h212 rn (by rw [((w212 9).trans (g9))];exact addAddr _ 288)
  have g320v : s320.cpu.reg 6 = addr (a.validators) := by
    rw [w320.value,b212,vn]
  have b320 : s320.cpu.mem = s.cpu.mem := ((w320.mem).trans (b212))
  obtain ⟨s324,h324,l324,w324⟩ := op324 ha h320 ro (by rw [((w320.other 9 (by decide)).trans (((w212 9).trans (g9))))];exact addAddr _ 280)
  have g324v : s324.cpu.reg 5 = addr (a.valOffset) := by
    rw [w324.value,b320,vo]
  have b324 : s324.cpu.mem = s.cpu.mem := ((w324.mem).trans (b320))
  obtain ⟨s328,h328,l328,w328⟩ := op328 ha h324
  have g328v : s328.cpu.reg 5 = addr (a.store+a.valOffset) := by
    rw [w328.value,((w324.other 9 (by decide)).trans (((w320.other 9 (by decide)).trans (((w212 9).trans (g9)))))),g324v,BitVec.add_comm,addAddr]
  have b328 : s328.cpu.mem = s.cpu.mem := ((w328.mem).trans (b324))
  refine ⟨s328,⟨h328,
    ((w328.other 9 (by decide)).trans (((w324.other 9 (by decide)).trans (((w320.other 9 (by decide)).trans (((w212 9).trans (g9)))))))),
    ((w328.other 19 (by decide)).trans (((w324.other 19 (by decide)).trans (((w320.other 19 (by decide)).trans (((w212 19).trans (g19)))))))),
    ((w328.other 18 (by decide)).trans (((w324.other 18 (by decide)).trans (((w320.other 18 (by decide)).trans (((w212 18).trans (g18)))))))),
    ((w328.other 23 (by decide)).trans (((w324.other 23 (by decide)).trans (((w320.other 23 (by decide)).trans (((w212 23).trans (g23)))))))),
    g328v,
    ((w328.other 6 (by decide)).trans (((w324.other 6 (by decide)).trans (g320v))))⟩,?_,by unfold bytes;rw [b328]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (((l212.join l320).join l324).join l328)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact readAllowed ro
      | with_reducible exact readAllowed rn
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b328]

end Lantern.Proofs.RISCV64.StorePrune

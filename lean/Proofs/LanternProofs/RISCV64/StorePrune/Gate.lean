import LanternProofs.RISCV64.StorePrune.Branch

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


theorem runGate (ha : Admitted e m a) (he : Entry m a)
    (start : (backend e m a).start s) :
    ∃ t, (if required a ≤ a.room then (backend e m a).prepare t
        else (backend e m a).done .short t) ∧
      Block e a s t [.capacityTest] 16 ∧ Unchanged m (bytes t) a := by
  obtain ⟨h,g10,g11,mem⟩ := start
  have rc : Read a (a.store+272) := headerRead he (by decide) (by decide)
  have rs := scratchRead he
  have block : u64At (bytes s) (a.store+272) = a.blocks :=
    (mem.header he (by decide)).trans he.count
  have room := mem.room he
  unfold bytes at block room
  obtain ⟨s24,h24,l24,w24⟩ := op24 ha h
  have g24v : s24.cpu.reg 9 = addr (a.store) := by
    rw [w24.value,g10]
  have b24 : s24.cpu.mem = s.cpu.mem := w24.mem
  obtain ⟨s26,h26,l26,w26⟩ := op26 ha h24 rc (by rw [g24v];exact (BitVec.ofNat_add ..).symm)
  have g26v : s26.cpu.reg 19 = addr (a.blocks) := by
    rw [w26.value,b24,block]
  have b26 : s26.cpu.mem = s.cpu.mem := ((w26.mem).trans (b24))
  obtain ⟨s30,h30,l30,w30⟩ := op30 ha h26 rs (by rw [((w26.other 11 (by decide)).trans (((w24.other 11 (by decide)).trans (g11))))];exact BitVec.add_zero _)
  have g30v : s30.cpu.reg 5 = addr (a.room) := by
    rw [w30.value,b26,room]
  have b30 : s30.cpu.mem = s.cpu.mem := ((w30.mem).trans (b26))
  obtain ⟨s34,h34,l34,w34⟩ := op34 ha h30
  have g34v : s34.cpu.reg 6 = addr (8*a.blocks) := by
    rw [w34.value,((w30.other 19 (by decide)).trans (g26v)),prod8]
  have b34 : s34.cpu.mem = s.cpu.mem := ((w34.mem).trans (b30))
  obtain ⟨s38,h38,l38,w38⟩ := op38 ha h34
  have b38 : s38.cpu.mem = s.cpu.mem := ((w38.mem).trans (b34))
  obtain ⟨s42,h42,l42,w42⟩ := op42 ha h38
  have b42 : s42.cpu.mem = s.cpu.mem := ((w42.mem).trans (b38))
  obtain ⟨s44,h44,l44,w44⟩ := op44 ha h42
  have b44 : s44.cpu.mem = s.cpu.mem := ((w44.mem).trans (b42))
  have need : s44.cpu.reg 7 = addr (required a) := by
    rw [w44.value,w42.value,w38.value,w42.other 6 (by decide),w38.other 6 (by decide),g34v,BitVec.add_comm];exact needSum a
  obtain ⟨u,hu,l,r,mu⟩ := op46 ha h44 (a.room < required a) (by
    rw [((w44.other 5 (by decide)).trans (((w42.other 5 (by decide)).trans (((w38.other 5 (by decide)).trans (((w34.other 5 (by decide)).trans (g30v)))))))),need,asNat (counts he).2.2.2,asNat (counts he).2.1])
  have bm : u.cpu.mem = s.cpu.mem := mu.trans b44
  have limit : Block e a s u [.capacityTest] 16 → Unchanged m (bytes u) a := by
    intro _;unfold bytes;rw [bm];exact mem
  by_cases ok : required a ≤ a.room
  · rw [ite_eq_right (Nat.not_lt.mpr ok)] at hu
    simp only [ite_eq_left ok]
    refine ⟨u,⟨hu,((r 9).trans (((w44.other 9 (by decide)).trans (((w42.other 9 (by decide)).trans (((w38.other 9 (by decide)).trans (((w34.other 9 (by decide)).trans (((w30.other 9 (by decide)).trans (((w26.other 9 (by decide)).trans (g24v)))))))))))))),
        ((r 19).trans (((w44.other 19 (by decide)).trans (((w42.other 19 (by decide)).trans (((w38.other 19 (by decide)).trans (((w34.other 19 (by decide)).trans (((w30.other 19 (by decide)).trans (g26v)))))))))))),
        ((r 11).trans (((w44.other 11 (by decide)).trans (((w42.other 11 (by decide)).trans (((w38.other 11 (by decide)).trans (((w34.other 11 (by decide)).trans (((w30.other 11 (by decide)).trans (((w26.other 11 (by decide)).trans (((w24.other 11 (by decide)).trans (g11)))))))))))))))),
        ((r 5).trans (((w44.other 5 (by decide)).trans (((w42.other 5 (by decide)).trans (((w38.other 5 (by decide)).trans (((w34.other 5 (by decide)).trans (g30v)))))))))),
        ((r 6).trans (((w44.other 6 (by decide)).trans (((w42.other 6 (by decide)).trans (((w38.other 6 (by decide)).trans (g34v))))))))⟩,?_⟩
    suffices w : Block e a s u [.capacityTest] 16 from ⟨w,limit w⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left ok];exact (((((((l24.join l26).join l30).join l34).join l38).join l42).join l44).join l)
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left ok]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed rc
        | with_reducible exact readAllowed rs
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left ok,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [bm]
  · rw [ite_eq_left (Nat.lt_of_not_ge ok)] at hu
    simp only [ite_eq_right ok]
    obtain ⟨t,ht,lt,g⟩ := op424 ha hu
    have endMem : t.cpu.mem = s.cpu.mem := g.mem.trans bm
    refine ⟨t,⟨ht,g.value⟩,?_,by unfold bytes;rw [endMem];exact mem⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right ok];exact (((((((l24.join l26).join l30).join l34).join l38).join l42).join l44).join l).join lt
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right ok]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed rc
        | with_reducible exact readAllowed rs
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right ok,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [endMem]

end Lantern.Proofs.RISCV64.StorePrune

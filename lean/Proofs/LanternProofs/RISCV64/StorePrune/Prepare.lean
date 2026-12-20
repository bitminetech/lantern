import LanternProofs.RISCV64.StorePrune.PrepareOps
import LanternProofs.StorePrune.Address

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


theorem runPrepare (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (start : (backend e m a).prepare s) (mem : Unchanged m (bytes s) a) :
    ∃ t, (backend e m a).scan a.blocks t ∧ Block e a s t [.prepare] 20 ∧ bytes t = bytes s := by
  obtain ⟨h,g9,g19,g11,g5,g6⟩ := start
  have rc264 : Read a (a.store+264) := headerRead he (by decide) (by decide)
  have rd264 : u64At (bytes s) (a.store+264) = fixed :=
    (mem.header he (by decide)).trans he.start
  have rc72 : Read a (a.store+72) := headerRead he (by decide) (by decide)
  have rd72 : u64At (bytes s) (a.store+72) = u64At m (a.store+72) :=
    mem.header he (by decide)
  have rc80 : Read a (a.store+80) := headerRead he (by decide) (by decide)
  have rd80 : u64At (bytes s) (a.store+80) = u64At m (a.store+80) :=
    mem.header he (by decide)
  have rc88 : Read a (a.store+88) := headerRead he (by decide) (by decide)
  have rd88 : u64At (bytes s) (a.store+88) = u64At m (a.store+88) :=
    mem.header he (by decide)
  have rc96 : Read a (a.store+96) := headerRead he (by decide) (by decide)
  have rd96 : u64At (bytes s) (a.store+96) = u64At m (a.store+96) :=
    mem.header he (by decide)
  unfold bytes at rd264 rd72 rd80 rd88 rd96
  obtain ⟨s50,h50,l50,w50⟩ := op50 ha h
  have g50v : s50.cpu.reg 5 = addr (boundary a) := by
    rw [w50.value,g5,maskRoom he]
  have b50 : s50.cpu.mem = s.cpu.mem := w50.mem
  obtain ⟨s54,h54,l54,w54⟩ := op54 ha h50
  have g54v : s54.cpu.reg 5 = addr (boundary a - 8*a.blocks) := by
    rw [w54.value,g50v,((w50.other 6 (by decide)).trans (g6)),BitVec.ofNat_sub_ofNat_of_le _ _ (by have := (counts he).2.2.2;unfold required at ok;omega) (by unfold boundary;unfold required at ok;omega)]
  have b54 : s54.cpu.mem = s.cpu.mem := ((w54.mem).trans (b50))
  obtain ⟨s58,h58,l58,w58⟩ := op58 ha h54
  have g58v : s58.cpu.reg 18 = addr (table a) := by
    rw [w58.value,((w54.other 11 (by decide)).trans (((w50.other 11 (by decide)).trans (g11)))),g54v,addAddr,← (tableBounds he ok).2.2.2.2]
  have b58 : s58.cpu.mem = s.cpu.mem := ((w58.mem).trans (b54))
  obtain ⟨s62,h62,l62,w62⟩ := op62 ha h58 rc264 (by rw [((w58.other 9 (by decide)).trans (((w54.other 9 (by decide)).trans (((w50.other 9 (by decide)).trans (g9))))))];exact addAddr _ 264)
  have g62v : s62.cpu.reg 21 = addr (fixed) := by
    rw [w62.value,b58,rd264]
  have b62 : s62.cpu.mem = s.cpu.mem := ((w62.mem).trans (b58))
  obtain ⟨s66,h66,l66,w66⟩ := op66 ha h62
  have g66v : s66.cpu.reg 21 = addr (base a) := by
    rw [w66.value,g62v,((w62.other 9 (by decide)).trans (((w58.other 9 (by decide)).trans (((w54.other 9 (by decide)).trans (((w50.other 9 (by decide)).trans (g9)))))))),BitVec.add_comm,addAddr,base]
  have b66 : s66.cpu.mem = s.cpu.mem := ((w66.mem).trans (b62))
  obtain ⟨s68,h68,l68,w68⟩ := op68 ha h66
  have g68v : s68.cpu.reg 28 = addr (a.store+72) := by
    rw [w68.value,((w66.other 9 (by decide)).trans (((w62.other 9 (by decide)).trans (((w58.other 9 (by decide)).trans (((w54.other 9 (by decide)).trans (((w50.other 9 (by decide)).trans (g9))))))))))];exact addAddr _ 72
  have b68 : s68.cpu.mem = s.cpu.mem := ((w68.mem).trans (b66))
  obtain ⟨s72,h72,l72,w72⟩ := op72 ha h68 rc72 (by rw [g68v];exact addAddr _ 0)
  have g72v : s72.cpu.reg 12 = addr (u64At m (a.store+72)) := by
    rw [w72.value,b68,rd72]
  have b72 : s72.cpu.mem = s.cpu.mem := ((w72.mem).trans (b68))
  obtain ⟨s76,h76,l76,w76⟩ := op76 ha h72 rc80 (by rw [((w72.other 28 (by decide)).trans (g68v))];exact addAddr _ 8)
  have g76v : s76.cpu.reg 13 = addr (u64At m (a.store+80)) := by
    rw [w76.value,b72,rd80]
  have b76 : s76.cpu.mem = s.cpu.mem := ((w76.mem).trans (b72))
  obtain ⟨s80,h80,l80,w80⟩ := op80 ha h76 rc88 (by rw [((w76.other 28 (by decide)).trans (((w72.other 28 (by decide)).trans (g68v))))];exact addAddr _ 16)
  have g80v : s80.cpu.reg 14 = addr (u64At m (a.store+88)) := by
    rw [w80.value,b76,rd88]
  have b80 : s80.cpu.mem = s.cpu.mem := ((w80.mem).trans (b76))
  obtain ⟨s84,h84,l84,w84⟩ := op84 ha h80 rc96 (by rw [((w80.other 28 (by decide)).trans (((w76.other 28 (by decide)).trans (((w72.other 28 (by decide)).trans (g68v))))))];exact addAddr _ 24)
  have g84v : s84.cpu.reg 15 = addr (u64At m (a.store+96)) := by
    rw [w84.value,b80,rd96]
  have b84 : s84.cpu.mem = s.cpu.mem := ((w84.mem).trans (b80))
  obtain ⟨s88,h88,l88,w88⟩ := op88 ha h84
  have b88 : s88.cpu.mem = s.cpu.mem := ((w88.mem).trans (b84))
  have strideReg : s88.cpu.reg 31 = addr (stride a.preset) := by
    rw [w88.value,ha.preset];cases a.preset <;> rfl
  obtain ⟨s92,h92,l92,w92⟩ := op92 ha h88
  have g92v : s92.cpu.reg 20 = addr (a.blocks) := by
    rw [w92.value,((w88.other 19 (by decide)).trans (((w84.other 19 (by decide)).trans (((w80.other 19 (by decide)).trans (((w76.other 19 (by decide)).trans (((w72.other 19 (by decide)).trans (((w68.other 19 (by decide)).trans (((w66.other 19 (by decide)).trans (((w62.other 19 (by decide)).trans (((w58.other 19 (by decide)).trans (((w54.other 19 (by decide)).trans (((w50.other 19 (by decide)).trans (g19))))))))))))))))))))))]
  have b92 : s92.cpu.mem = s.cpu.mem := ((w92.mem).trans (b88))
  refine ⟨s92,⟨h92,
    ((w92.other 9 (by decide)).trans (((w88.other 9 (by decide)).trans (((w84.other 9 (by decide)).trans (((w80.other 9 (by decide)).trans (((w76.other 9 (by decide)).trans (((w72.other 9 (by decide)).trans (((w68.other 9 (by decide)).trans (((w66.other 9 (by decide)).trans (((w62.other 9 (by decide)).trans (((w58.other 9 (by decide)).trans (((w54.other 9 (by decide)).trans (((w50.other 9 (by decide)).trans (g9)))))))))))))))))))))))),
    ((w92.other 19 (by decide)).trans (((w88.other 19 (by decide)).trans (((w84.other 19 (by decide)).trans (((w80.other 19 (by decide)).trans (((w76.other 19 (by decide)).trans (((w72.other 19 (by decide)).trans (((w68.other 19 (by decide)).trans (((w66.other 19 (by decide)).trans (((w62.other 19 (by decide)).trans (((w58.other 19 (by decide)).trans (((w54.other 19 (by decide)).trans (((w50.other 19 (by decide)).trans (g19)))))))))))))))))))))))),
    ((w92.other 18 (by decide)).trans (((w88.other 18 (by decide)).trans (((w84.other 18 (by decide)).trans (((w80.other 18 (by decide)).trans (((w76.other 18 (by decide)).trans (((w72.other 18 (by decide)).trans (((w68.other 18 (by decide)).trans (((w66.other 18 (by decide)).trans (((w62.other 18 (by decide)).trans (g58v)))))))))))))))))),
    ((w92.other 21 (by decide)).trans (((w88.other 21 (by decide)).trans (((w84.other 21 (by decide)).trans (((w80.other 21 (by decide)).trans (((w76.other 21 (by decide)).trans (((w72.other 21 (by decide)).trans (((w68.other 21 (by decide)).trans (g66v)))))))))))))),
    ((w92.other 31 (by decide)).trans (strideReg)),
    g92v,
    ((w92.other 12 (by decide)).trans (((w88.other 12 (by decide)).trans (((w84.other 12 (by decide)).trans (((w80.other 12 (by decide)).trans (((w76.other 12 (by decide)).trans (g72v)))))))))),
    ((w92.other 13 (by decide)).trans (((w88.other 13 (by decide)).trans (((w84.other 13 (by decide)).trans (((w80.other 13 (by decide)).trans (g76v)))))))),
    ((w92.other 14 (by decide)).trans (((w88.other 14 (by decide)).trans (((w84.other 14 (by decide)).trans (g80v)))))),
    ((w92.other 15 (by decide)).trans (((w88.other 15 (by decide)).trans (g84v))))⟩,?_,by unfold bytes;rw [b92]⟩
  constructor
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact (((((((((((l50.join l54).join l58).join l62).join l66).join l68).join l72).join l76).join l80).join l84).join l88).join l92)
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    apply localSafe
    all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact readAllowed rc264
      | with_reducible exact readAllowed rc72
      | with_reducible exact readAllowed rc80
      | with_reducible exact readAllowed rc88
      | with_reducible exact readAllowed rc96
  · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b92]

end Lantern.Proofs.RISCV64.StorePrune

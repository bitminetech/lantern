import LanternProofs.X86_64.StorePrune.PrepareOps
import LanternProofs.StorePrune.Address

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


theorem runPrepare (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (start : (backend e m a).prepare s) (mem : Unchanged m (bytes s) a) :
    ∃ t, (backend e m a).scan a.blocks t ∧ Block e a s t [.prepare] 20 ∧ bytes t = bytes s := by
  obtain ⟨h,grbx,gr12,grsi,grax⟩ := start
  have rc264 : Read a (a.store+264) := headerRead he (by decide) (by decide)
  have rd264 : u64At (bytes s) (a.store+264) = fixed :=
    (mem.header he (by decide)).trans he.start
  unfold bytes at rd264
  obtain ⟨s44,h44,l44,v44,w44,m44⟩ := op44 ha h
  have g44v : s44.regs.get .rax = addr (boundary a) := by
    rw [v44,grax,maskRoom he]
  have b44 : s44.mem = s.mem := m44
  obtain ⟨s48,h48,l48,v48,w48,m48⟩ := op48 ha h44
  have g48v : s48.regs.get .rbp = addr (a.scratch + boundary a) := by
    rw [v48,((w44 .rsi (by decide)).trans (grsi)),g44v,addAddr]
  have b48 : s48.mem = s.mem := ((m48).trans (b44))
  obtain ⟨s52,h52,l52,v52,w52,m52⟩ := op52 ha h48
  have g52v : s52.regs.get .rcx = addr (a.blocks) := by
    rw [v52,((w48 .r12 (by decide)).trans (((w44 .r12 (by decide)).trans (gr12))))]
  have b52 : s52.mem = s.mem := ((m52).trans (b48))
  obtain ⟨s55,h55,l55,v55,w55,m55⟩ := op55 ha h52
  have g55v : s55.regs.get .rcx = addr (8*a.blocks) := by
    rw [v55,g52v,prod8]
  have b55 : s55.mem = s.mem := ((m55).trans (b52))
  obtain ⟨s59,h59,l59,v59,w59,m59⟩ := op59 ha h55
  have g59v : s59.regs.get .rbp = addr (table a) := by
    rw [v59,((w55 .rbp (by decide)).trans (((w52 .rbp (by decide)).trans (g48v)))),g55v,← addAddr,tableSum he ok]
  have b59 : s59.mem = s.mem := ((m59).trans (b55))
  obtain ⟨s62,h62,l62,v62,w62,m62⟩ := op62 ha h59 rc264 (by rw [((w59 .rbx (by decide)).trans (((w55 .rbx (by decide)).trans (((w52 .rbx (by decide)).trans (((w48 .rbx (by decide)).trans (((w44 .rbx (by decide)).trans (grbx))))))))))];exact addAddr _ 264)
  have g62v : s62.regs.get .r14 = addr (fixed) := by
    rw [v62,b59,rd264]
  have b62 : s62.mem = s.mem := ((m62).trans (b59))
  obtain ⟨s69,h69,l69,v69,w69,m69⟩ := op69 ha h62
  have g69v : s69.regs.get .r14 = addr (base a) := by
    rw [v69,g62v,((w62 .rbx (by decide)).trans (((w59 .rbx (by decide)).trans (((w55 .rbx (by decide)).trans (((w52 .rbx (by decide)).trans (((w48 .rbx (by decide)).trans (((w44 .rbx (by decide)).trans (grbx)))))))))))),BitVec.add_comm,addAddr,base]
  have b69 : s69.mem = s.mem := ((m69).trans (b62))
  obtain ⟨s72,h72,l72,v72,w72,m72⟩ := op72 ha h69
  have g72v : s72.regs.get .rsi = addr (a.store+72) := by
    rw [v72,((w69 .rbx (by decide)).trans (((w62 .rbx (by decide)).trans (((w59 .rbx (by decide)).trans (((w55 .rbx (by decide)).trans (((w52 .rbx (by decide)).trans (((w48 .rbx (by decide)).trans (((w44 .rbx (by decide)).trans (grbx))))))))))))))];exact addAddr _ 72
  have b72 : s72.mem = s.mem := ((m72).trans (b69))
  obtain ⟨s76,h76,l76,v76,w76,m76⟩ := op76 ha h72
  have g76v : s76.regs.get .r13 = addr (a.blocks) := by
    rw [v76,((w72 .r12 (by decide)).trans (((w69 .r12 (by decide)).trans (((w62 .r12 (by decide)).trans (((w59 .r12 (by decide)).trans (((w55 .r12 (by decide)).trans (((w52 .r12 (by decide)).trans (((w48 .r12 (by decide)).trans (((w44 .r12 (by decide)).trans (gr12))))))))))))))))]
  have b76 : s76.mem = s.mem := ((m76).trans (b72))
  refine ⟨s76,⟨h76,
    ((w76 .rbx (by decide)).trans (((w72 .rbx (by decide)).trans (((w69 .rbx (by decide)).trans (((w62 .rbx (by decide)).trans (((w59 .rbx (by decide)).trans (((w55 .rbx (by decide)).trans (((w52 .rbx (by decide)).trans (((w48 .rbx (by decide)).trans (((w44 .rbx (by decide)).trans (grbx)))))))))))))))))),
    ((w76 .r12 (by decide)).trans (((w72 .r12 (by decide)).trans (((w69 .r12 (by decide)).trans (((w62 .r12 (by decide)).trans (((w59 .r12 (by decide)).trans (((w55 .r12 (by decide)).trans (((w52 .r12 (by decide)).trans (((w48 .r12 (by decide)).trans (((w44 .r12 (by decide)).trans (gr12)))))))))))))))))),
    ((w76 .rbp (by decide)).trans (((w72 .rbp (by decide)).trans (((w69 .rbp (by decide)).trans (((w62 .rbp (by decide)).trans (g59v)))))))),
    ((w76 .r14 (by decide)).trans (((w72 .r14 (by decide)).trans (g69v)))),
    g76v,
    ((w76 .rsi (by decide)).trans (g72v))⟩,?_,by unfold bytes;rw [b76]⟩
  constructor
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact ((((((((l44.join l48).join l52).join l55).join l59).join l62).join l69).join l72).join l76)
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | with_reducible exact readAllowed rc264
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b76]

end Lantern.Proofs.X86_64.StorePrune

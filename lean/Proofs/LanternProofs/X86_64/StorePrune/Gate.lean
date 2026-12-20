import LanternProofs.X86_64.StorePrune.Branch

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


theorem runGate (ha : Admitted e m a) (he : Entry m a)
    (start : (backend e m a).start s) :
    ∃ t, (if required a ≤ a.room then (backend e m a).prepare t
        else (backend e m a).done .short t) ∧
      Block e a s t [.capacityTest] 16 ∧ Unchanged m (bytes t) a := by
  obtain ⟨h,grdi,grsi,mem⟩ := start
  have rc : Read a (a.store+272) := headerRead he (by decide) (by decide)
  have rs := scratchRead he
  have block : u64At (bytes s) (a.store+272) = a.blocks :=
    (mem.header he (by decide)).trans he.count
  have room := mem.room he
  unfold bytes at block room
  obtain ⟨s14,h14,l14,v14,w14,m14⟩ := op14 ha h
  have g14v : s14.regs.get .rbx = addr (a.store) := by
    rw [v14,grdi]
  have b14 : s14.mem = s.mem := m14
  obtain ⟨s17,h17,l17,v17,w17,m17⟩ := op17 ha h14 rc (by rw [g14v];exact (BitVec.ofNat_add ..).symm)
  have g17v : s17.regs.get .r12 = addr (a.blocks) := by
    rw [v17,b14,block]
  have b17 : s17.mem = s.mem := ((m17).trans (b14))
  obtain ⟨s24,h24,l24,v24,w24,m24⟩ := op24 ha h17 rs ((w17 .rsi (by decide)).trans (((w14 .rsi (by decide)).trans (grsi))))
  have g24v : s24.regs.get .rax = addr (a.room) := by
    rw [v24,b17,room]
  have b24 : s24.mem = s.mem := ((m24).trans (b17))
  obtain ⟨s27,h27,l27,v27,w27,m27⟩ := op27 ha h24
  have b27 : s27.mem = s.mem := ((m27).trans (b24))
  have need : s27.regs.get .rcx = addr (required a) := by
    rw [v27,((w24 .r12 (by decide)).trans (g17v)),← needSum]
    congr 1
    rw [Nat.mul_comm];exact (BitVec.ofNat_mul a.blocks 8).symm
  obtain ⟨u,hu,l,r,mu⟩ := op35 ha h27 (a.room < required a) (by
    rw [((w27 .rax (by decide)).trans (g24v)),need,asNat (counts he).2.2.2,asNat (counts he).2.1])
  have bm : u.mem = s.mem := mu.trans b27
  have limit : Block e a s u [.capacityTest] 16 → Unchanged m (bytes u) a := by
    intro _;unfold bytes;rw [bm];exact mem
  by_cases ok : required a ≤ a.room
  · rw [ite_eq_right (Nat.not_lt.mpr ok)] at hu
    simp only [ite_eq_left ok]
    refine ⟨u,⟨hu,((congrArg (fun x : Regs => x.get .rbx) r).trans (((w27 .rbx (by decide)).trans (((w24 .rbx (by decide)).trans (((w17 .rbx (by decide)).trans (g14v)))))))),
        ((congrArg (fun x : Regs => x.get .r12) r).trans (((w27 .r12 (by decide)).trans (((w24 .r12 (by decide)).trans (g17v)))))),
        ((congrArg (fun x : Regs => x.get .rsi) r).trans (((w27 .rsi (by decide)).trans (((w24 .rsi (by decide)).trans (((w17 .rsi (by decide)).trans (((w14 .rsi (by decide)).trans (grsi)))))))))),
        ((congrArg (fun x : Regs => x.get .rax) r).trans (((w27 .rax (by decide)).trans (g24v))))⟩,?_⟩
    suffices w : Block e a s u [.capacityTest] 16 from ⟨w,limit w⟩
    constructor
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left ok];exact ((((l14.join l17).join l24).join l27).join l)
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left ok]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed rc
        | with_reducible exact readAllowed rs
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left ok,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [bm]
  · rw [ite_eq_left (Nat.lt_of_not_ge ok)] at hu
    simp only [ite_eq_right ok]
    obtain ⟨t,ht,lt,val,_,mt⟩ := op416 ha hu
    have endMem : t.mem = s.mem := mt.trans bm
    refine ⟨t,⟨ht,val⟩,?_,by unfold bytes;rw [endMem];exact mem⟩
    constructor
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right ok];exact ((((l14.join l17).join l24).join l27).join l).join lt
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right ok]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed rc
        | with_reducible exact readAllowed rs
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right ok,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [endMem]

end Lantern.Proofs.X86_64.StorePrune

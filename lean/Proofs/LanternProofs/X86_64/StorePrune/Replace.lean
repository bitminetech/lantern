import LanternProofs.X86_64.StorePrune.Positions
import LanternProofs.StorePrune.Relocation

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


theorem runReplace {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (hj : j < a.blocks) (live : keep m a f i) (start : Fixed e m a f i j s) :
    ∃ t c, (backend e m a).copying f (i+1) t ∧ Piece e a s t ([entry e 307 i307, entry e 311 i311, entry e 318 i318, entry e 321 i321]) ([wr (row a j+80) 8, wr (row a j+264) 8]) 4 ∧
      Stored (bytes s) c (row a j+80) 8 (parentIndex m a f i) ∧
      Stored c (bytes t) (row a j+264) 8 (payloadIndex m a f i) := by
  obtain ⟨pl,yl⟩ := indexBound he hi live
  have rp : Write a (row a j+80) := nodeWrite he ok hj (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have ry : Write a (row a j+264) := nodeWrite he ok hj (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13,gr15,gr8,gr9,grdx,gr10⟩ := start
  obtain ⟨s307,h307,l307,w307,wp⟩ := op307 ha h rp (by rw [gr9];exact addAddr _ 80) pl grdx
  obtain ⟨s311,h311,l311,w311,wy⟩ := op311 ha h307 ry (by rw [((congrArg (fun x : Regs => x.get .r9) w307).trans (gr9))];exact addAddr _ 264) yl ((congrArg (fun x : Regs => x.get .r10) w307).trans (gr10))
  obtain ⟨s318,h318,l318,v318,w318,m318⟩ := op318 ha h311
  have g318v : s318.regs.get .r15 = addr (i+1) := by
    rw [v318,((congrArg (fun x : Regs => x.get .r15) w311).trans (((congrArg (fun x : Regs => x.get .r15) w307).trans (gr15)))),incAddr]
  have b318 : s318.mem = s311.mem := m318
  obtain ⟨s321,h321,l321,w321,m321⟩ := op321 ha h318
  have b321 : s321.mem = s311.mem := ((m321).trans (b318))
  have stored : Stored (bytes s307) (bytes s321) (row a j+264) 8 (payloadIndex m a f i) := by
    unfold bytes;rw [b321];exact wy
  refine ⟨s321,bytes s307,⟨h321,
    ((congrArg (fun x : Regs => x.get .rbx) w321).trans (((w318 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w311).trans (((congrArg (fun x : Regs => x.get .rbx) w307).trans (grbx)))))))),
    ((congrArg (fun x : Regs => x.get .r12) w321).trans (((w318 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w311).trans (((congrArg (fun x : Regs => x.get .r12) w307).trans (gr12)))))))),
    ((congrArg (fun x : Regs => x.get .rbp) w321).trans (((w318 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w311).trans (((congrArg (fun x : Regs => x.get .rbp) w307).trans (grbp)))))))),
    ((congrArg (fun x : Regs => x.get .r14) w321).trans (((w318 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w311).trans (((congrArg (fun x : Regs => x.get .r14) w307).trans (gr14)))))))),
    ((congrArg (fun x : Regs => x.get .r13) w321).trans (((w318 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w311).trans (((congrArg (fun x : Regs => x.get .r13) w307).trans (gr13)))))))),
    ((congrArg (fun x : Regs => x.get .r15) w321).trans (g318v)),
    ((congrArg (fun x : Regs => x.get .r8) w321).trans (((w318 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w311).trans (((congrArg (fun x : Regs => x.get .r8) w307).trans (gr8))))))))⟩,?_,wp,stored⟩
  constructor
  · exact (l307.join (l311.join (l318.join l321)))
  ·
    simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | with_reducible exact writeAllowed rp
      | with_reducible exact writeAllowed ry
  · simp only [List.cons_append,List.nil_append,List.append_nil,List.length_cons,List.length_nil];decide
  · exact fun q hq => (keepBytes ry stored q hq).trans (keepBytes rp wp q hq)

end Lantern.Proofs.X86_64.StorePrune

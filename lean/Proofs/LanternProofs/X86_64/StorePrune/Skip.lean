import LanternProofs.X86_64.StorePrune.MarkOps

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


theorem runSkip {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (start : (backend e m a).copying f i s)
    (inv : Rows m (bytes s) a f i) (dead : keep m a f i = false) :
    ∃ t, (backend e m a).copying f (i+1) t ∧ Block e a s t [.skip i] 469 ∧ bytes t = bytes s := by
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13,gr15,gr8⟩ := start
  obtain ⟨s216,h216,l216,w216,m216⟩ := op216 ha h (False) (by
    rw [gr12,gr15,asNat (blocksFit he),asNat (Nat.lt_trans hi (blocksFit he))];exact iff_false_intro (Nat.not_le.mpr hi))
  have b216 : s216.mem = s.mem := m216
  rw [ite_false] at h216
  have read := (cellWrite he ok hi).toRead
  have val := inv.entries i hi
  simp only [remap,ite_eq_left hi,dead,Bool.false_eq_true,ite_false] at val
  unfold bytes at val
  obtain ⟨s221,h221,l221,v221,w221,m221⟩ := op221 ha h216 read (by rw [((congrArg (fun x : Regs => x.get .rbp) w216).trans (grbp)),((congrArg (fun x : Regs => x.get .r15) w216).trans (gr15))];exact cellAddr _ _)
  have g221v : s221.regs.get .rax = addr (missing) := by
    rw [v221,b216,val]
  have b221 : s221.mem = s.mem := ((m221).trans (b216))
  obtain ⟨s226,h226,l226,w226,m226⟩ := op226 ha h221 (True) (by
    rw [g221v];exact iff_true_intro rfl)
  have b226 : s226.mem = s.mem := ((m226).trans (b221))
  rw [ite_true] at h226
  obtain ⟨s318,h318,l318,v318,w318,m318⟩ := op318 ha h226
  have g318v : s318.regs.get .r15 = addr (i+1) := by
    rw [v318,((congrArg (fun x : Regs => x.get .r15) w226).trans (((w221 .r15 (by decide)).trans (((congrArg (fun x : Regs => x.get .r15) w216).trans (gr15)))))),incAddr]
  have b318 : s318.mem = s.mem := ((m318).trans (b226))
  obtain ⟨s321,h321,l321,w321,m321⟩ := op321 ha h318
  have b321 : s321.mem = s.mem := ((m321).trans (b318))
  refine ⟨s321,⟨h321,
    ((congrArg (fun x : Regs => x.get .rbx) w321).trans (((w318 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w226).trans (((w221 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w216).trans (grbx)))))))))),
    ((congrArg (fun x : Regs => x.get .r12) w321).trans (((w318 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w226).trans (((w221 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w216).trans (gr12)))))))))),
    ((congrArg (fun x : Regs => x.get .rbp) w321).trans (((w318 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w226).trans (((w221 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w216).trans (grbp)))))))))),
    ((congrArg (fun x : Regs => x.get .r14) w321).trans (((w318 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w226).trans (((w221 .r14 (by decide)).trans (((congrArg (fun x : Regs => x.get .r14) w216).trans (gr14)))))))))),
    ((congrArg (fun x : Regs => x.get .r13) w321).trans (((w318 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w226).trans (((w221 .r13 (by decide)).trans (((congrArg (fun x : Regs => x.get .r13) w216).trans (gr13)))))))))),
    ((congrArg (fun x : Regs => x.get .r15) w321).trans (g318v)),
    ((congrArg (fun x : Regs => x.get .r8) w321).trans (((w318 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w226).trans (((w221 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w216).trans (gr8))))))))))⟩,?_,by unfold bytes;rw [b321]⟩
  constructor
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append];exact ((((l216.join l221).join l226).join l318).join l321)
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append]
    simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
    repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | with_reducible exact readAllowed read
  · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b321]

end Lantern.Proofs.X86_64.StorePrune

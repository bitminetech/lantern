import LanternProofs.X86_64.StorePrune.VoteOps
import LanternProofs.StorePrune.Numbers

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


theorem runVote {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.validators) (start : (backend e m a).voting f i s) (inv : Votes m (bytes s) a f i) :
    ∃ t, (backend e m a).voting f (i+1) t ∧ Block e a s t [.vote i (latest m a i)] 16 ∧
      if latest m a i < a.blocks then
        Stored (bytes s) (bytes t) (voter a i+8) 8 (remap m a f (latest m a i))
      else bytes t = bytes s := by
  have v := voterWrite he ok hi
  have cur := Votes.read he inv hi
  change u64At (bytes s) (voter a i+8) = latest m a i at cur
  unfold bytes at cur
  have lt : latest m a i < 2^64 := GetCurrentStoreEpoch.u64At_lt _ _
  obtain ⟨h,grbx,gr12,grbp,gr8,grsi,grcx⟩ := start
  obtain ⟨s340,h340,l340,w340,m340⟩ := op340 ha h (False) (by
    rw [grcx];exact iff_false_intro (voteLeft he hi))
  have b340 : s340.mem = s.mem := m340
  rw [ite_false] at h340
  obtain ⟨s345,h345,l345,v345,w345,m345⟩ := op345 ha h340 v.toRead (by rw [((congrArg (fun x : Regs => x.get .rsi) w340).trans (grsi))];exact addAddr _ 8)
  have g345v : s345.regs.get .rax = addr (latest m a i) := by
    rw [v345,b340,cur]
  have b345 : s345.mem = s.mem := ((m345).trans (b340))
  obtain ⟨s349,h349,l349,w349,m349⟩ := op349 ha h345 (a.blocks ≤ latest m a i) (by
    rw [((w345 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w340).trans (gr12)))),g345v,asNat (blocksFit he),asNat lt])
  have b349 : s349.mem = s.mem := ((m349).trans (b345))
  have kr12_s349 := ((congrArg (fun x : Regs => x.get .r12) w349).trans (((w345 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w340).trans (gr12))))))
  have krsi_s349 := ((congrArg (fun x : Regs => x.get .rsi) w349).trans (((w345 .rsi (by decide)).trans (((congrArg (fun x : Regs => x.get .rsi) w340).trans (grsi))))))
  have krcx_s349 := ((congrArg (fun x : Regs => x.get .rcx) w349).trans (((w345 .rcx (by decide)).trans (((congrArg (fun x : Regs => x.get .rcx) w340).trans (grcx))))))
  have krbp_s349 := ((congrArg (fun x : Regs => x.get .rbp) w349).trans (((w345 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w340).trans (grbp))))))
  have krax_s349 := ((congrArg (fun x : Regs => x.get .rax) w349).trans (g345v))
  by_cases valid : latest m a i < a.blocks
  · rw [ite_eq_right (Nat.not_le.mpr valid)] at h349
    have cellR := (cellWrite he ok valid).toRead
    have val := inv.entries _ valid
    unfold bytes at val
    obtain ⟨s354,h354,l354,v354,w354,m354⟩ := op354 ha h349 cellR (by rw [krbp_s349,krax_s349];exact cellAddr _ _)
    have g354v : s354.regs.get .rax = addr (remap m a f (latest m a i)) := by
      rw [v354,b349,val]
    have b354 : s354.mem = s.mem := ((m354).trans (b349))
    obtain ⟨s359,h359,l359,w359,write⟩ := op359 ha h354 v (by rw [((w354 .rsi (by decide)).trans (krsi_s349))];exact addAddr _ 8) (remapFit (f:=f) he valid) g354v
    unfold bytes at write;rw [b354] at write
    obtain ⟨s363,h363,l363,v363,w363,m363⟩ := op363 ha h359
    have g363v : s363.regs.get .rsi = addr (voter a (i+1)) := by
      rw [v363,((congrArg (fun x : Regs => x.get .rsi) w359).trans (((w354 .rsi (by decide)).trans (krsi_s349)))),voterNext]
    have b363 : s363.mem = s359.mem := m363
    obtain ⟨s367,h367,l367,v367,w367,m367⟩ := op367 ha h363
    have g367v : s367.regs.get .rcx = addr (a.validators-(i+1)) := by
      rw [v367,((w363 .rcx (by decide)).trans (((congrArg (fun x : Regs => x.get .rcx) w359).trans (((w354 .rcx (by decide)).trans (krcx_s349)))))),voteDec hi]
    have b367 : s367.mem = s359.mem := ((m367).trans (b363))
    obtain ⟨s370,h370,l370,w370,m370⟩ := op370 ha h367
    have b370 : s370.mem = s359.mem := ((m370).trans (b367))
    have wrote : Stored (bytes s) (bytes s370) (voter a i+8) 8 (remap m a f (latest m a i)) := by
      unfold bytes;rw [b370];exact write
    simp only [ite_eq_left valid]
    refine ⟨s370,⟨h370,
      ((congrArg (fun x : Regs => x.get .rbx) w370).trans (((w367 .rbx (by decide)).trans (((w363 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w359).trans (((w354 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w349).trans (((w345 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w340).trans (grbx)))))))))))))))),
      ((congrArg (fun x : Regs => x.get .r12) w370).trans (((w367 .r12 (by decide)).trans (((w363 .r12 (by decide)).trans (((congrArg (fun x : Regs => x.get .r12) w359).trans (((w354 .r12 (by decide)).trans (kr12_s349)))))))))),
      ((congrArg (fun x : Regs => x.get .rbp) w370).trans (((w367 .rbp (by decide)).trans (((w363 .rbp (by decide)).trans (((congrArg (fun x : Regs => x.get .rbp) w359).trans (((w354 .rbp (by decide)).trans (krbp_s349)))))))))),
      ((congrArg (fun x : Regs => x.get .r8) w370).trans (((w367 .r8 (by decide)).trans (((w363 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w359).trans (((w354 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w349).trans (((w345 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w340).trans (gr8)))))))))))))))),
      ((congrArg (fun x : Regs => x.get .rsi) w370).trans (((w367 .rsi (by decide)).trans (g363v)))),
      ((congrArg (fun x : Regs => x.get .rcx) w370).trans (g367v))⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left valid];exact (((((((l340.join l345).join l349).join l354).join l359).join l363).join l367).join l370)
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left valid]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed v.toRead
        | with_reducible exact readAllowed cellR
        | with_reducible exact writeAllowed v
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left valid,List.length_cons,List.length_nil];decide
    · exact keepBytes v wrote
  · rw [ite_eq_left (Nat.le_of_not_lt valid)] at h349
    obtain ⟨s363,h363,l363,v363,w363,m363⟩ := op363 ha h349
    have g363v : s363.regs.get .rsi = addr (voter a (i+1)) := by
      rw [v363,krsi_s349,voterNext]
    have b363 : s363.mem = s.mem := ((m363).trans (b349))
    obtain ⟨s367,h367,l367,v367,w367,m367⟩ := op367 ha h363
    have g367v : s367.regs.get .rcx = addr (a.validators-(i+1)) := by
      rw [v367,((w363 .rcx (by decide)).trans (krcx_s349)),voteDec hi]
    have b367 : s367.mem = s.mem := ((m367).trans (b363))
    obtain ⟨s370,h370,l370,w370,m370⟩ := op370 ha h367
    have b370 : s370.mem = s.mem := ((m370).trans (b367))
    simp only [ite_eq_right valid]
    refine ⟨s370,⟨h370,
      ((congrArg (fun x : Regs => x.get .rbx) w370).trans (((w367 .rbx (by decide)).trans (((w363 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w349).trans (((w345 .rbx (by decide)).trans (((congrArg (fun x : Regs => x.get .rbx) w340).trans (grbx)))))))))))),
      ((congrArg (fun x : Regs => x.get .r12) w370).trans (((w367 .r12 (by decide)).trans (((w363 .r12 (by decide)).trans (kr12_s349)))))),
      ((congrArg (fun x : Regs => x.get .rbp) w370).trans (((w367 .rbp (by decide)).trans (((w363 .rbp (by decide)).trans (krbp_s349)))))),
      ((congrArg (fun x : Regs => x.get .r8) w370).trans (((w367 .r8 (by decide)).trans (((w363 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w349).trans (((w345 .r8 (by decide)).trans (((congrArg (fun x : Regs => x.get .r8) w340).trans (gr8)))))))))))),
      ((congrArg (fun x : Regs => x.get .rsi) w370).trans (((w367 .rsi (by decide)).trans (g363v)))),
      ((congrArg (fun x : Regs => x.get .rcx) w370).trans (g367v))⟩,?_,by unfold bytes;rw [b370]⟩
    constructor
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right valid];exact (((((l340.join l345).join l349).join l363).join l367).join l370)
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right valid]
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed v.toRead
    · simp only [tapeLog,chunkLog,tapeData,chunkData,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right valid,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b370]

end Lantern.Proofs.X86_64.StorePrune

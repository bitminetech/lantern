import LanternProofs.RISCV64.StorePrune.VoteOps
import LanternProofs.StorePrune.Numbers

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
  obtain ⟨h,g9,g19,g18,g23,g5,g6⟩ := start
  obtain ⟨s330,h330,l330,w330,m330⟩ := op330 ha h (False) (by
    rw [g6];exact iff_false_intro (voteLeft he hi))
  have b330 : s330.cpu.mem = s.cpu.mem := m330
  rw [ite_false] at h330
  obtain ⟨s334,h334,l334,w334⟩ := op334 ha h330 v.toRead (by rw [((w330 5).trans (g5))];exact addAddr _ 8)
  have g334v : s334.cpu.reg 7 = addr (latest m a i) := by
    rw [w334.value,b330,cur]
  have b334 : s334.cpu.mem = s.cpu.mem := ((w334.mem).trans (b330))
  obtain ⟨s338,h338,l338,w338,m338⟩ := op338 ha h334 (a.blocks ≤ latest m a i) (by
    rw [((w334.other 19 (by decide)).trans (((w330 19).trans (g19)))),g334v,asNat (blocksFit he),asNat lt])
  have b338 : s338.cpu.mem = s.cpu.mem := ((m338).trans (b334))
  have k19_s338 := ((w338 19).trans (((w334.other 19 (by decide)).trans (((w330 19).trans (g19))))))
  have k5_s338 := ((w338 5).trans (((w334.other 5 (by decide)).trans (((w330 5).trans (g5))))))
  have k6_s338 := ((w338 6).trans (((w334.other 6 (by decide)).trans (((w330 6).trans (g6))))))
  have k18_s338 := ((w338 18).trans (((w334.other 18 (by decide)).trans (((w330 18).trans (g18))))))
  by_cases valid : latest m a i < a.blocks
  · rw [ite_eq_right (Nat.not_le.mpr valid)] at h338
    have cellR := (cellWrite he ok valid).toRead
    have val := inv.entries _ valid
    unfold bytes at val
    obtain ⟨s342,h342,l342,w342⟩ := op342 ha h338
    have g342v : s342.cpu.reg 7 = addr (8*latest m a i) := by
      rw [w342.value,((w338 7).trans (g334v)),prod8]
    have b342 : s342.cpu.mem = s.cpu.mem := ((w342.mem).trans (b338))
    obtain ⟨s344,h344,l344,w344⟩ := op344 ha h342
    have g344v : s344.cpu.reg 7 = addr (cell a (latest m a i)) := by
      rw [w344.value,g342v,((w342.other 18 (by decide)).trans (k18_s338)),cellAdd]
    have b344 : s344.cpu.mem = s.cpu.mem := ((w344.mem).trans (b342))
    obtain ⟨s346,h346,l346,w346⟩ := op346 ha h344 cellR (by rw [g344v];exact addAddr _ 0)
    have g346v : s346.cpu.reg 7 = addr (remap m a f (latest m a i)) := by
      rw [w346.value,b344,val]
    have b346 : s346.cpu.mem = s.cpu.mem := ((w346.mem).trans (b344))
    obtain ⟨s350,h350,l350,w350,write⟩ := op350 ha h346 v (by rw [((w346.other 5 (by decide)).trans (((w344.other 5 (by decide)).trans (((w342.other 5 (by decide)).trans (k5_s338))))))];exact addAddr _ 8) (remapFit (f:=f) he valid) g346v
    unfold bytes at write;rw [b346] at write
    obtain ⟨s354,h354,l354,w354⟩ := op354 ha h350
    have g354v : s354.cpu.reg 5 = addr (voter a (i+1)) := by
      rw [w354.value,((w350 5).trans (((w346.other 5 (by decide)).trans (((w344.other 5 (by decide)).trans (((w342.other 5 (by decide)).trans (k5_s338)))))))),voterNext]
    have b354 : s354.cpu.mem = s350.cpu.mem := w354.mem
    obtain ⟨s358,h358,l358,w358⟩ := op358 ha h354
    have g358v : s358.cpu.reg 6 = addr (a.validators-(i+1)) := by
      rw [w358.value,((w354.other 6 (by decide)).trans (((w350 6).trans (((w346.other 6 (by decide)).trans (((w344.other 6 (by decide)).trans (((w342.other 6 (by decide)).trans (k6_s338)))))))))),voteDec hi]
    have b358 : s358.cpu.mem = s350.cpu.mem := ((w358.mem).trans (b354))
    obtain ⟨s360,h360,l360,w360,m360⟩ := op360 ha h358
    have b360 : s360.cpu.mem = s350.cpu.mem := ((m360).trans (b358))
    have wrote : Stored (bytes s) (bytes s360) (voter a i+8) 8 (remap m a f (latest m a i)) := by
      unfold bytes;rw [b360];exact write
    simp only [ite_eq_left valid]
    refine ⟨s360,⟨h360,
      ((w360 9).trans (((w358.other 9 (by decide)).trans (((w354.other 9 (by decide)).trans (((w350 9).trans (((w346.other 9 (by decide)).trans (((w344.other 9 (by decide)).trans (((w342.other 9 (by decide)).trans (((w338 9).trans (((w334.other 9 (by decide)).trans (((w330 9).trans (g9)))))))))))))))))))),
      ((w360 19).trans (((w358.other 19 (by decide)).trans (((w354.other 19 (by decide)).trans (((w350 19).trans (((w346.other 19 (by decide)).trans (((w344.other 19 (by decide)).trans (((w342.other 19 (by decide)).trans (k19_s338)))))))))))))),
      ((w360 18).trans (((w358.other 18 (by decide)).trans (((w354.other 18 (by decide)).trans (((w350 18).trans (((w346.other 18 (by decide)).trans (((w344.other 18 (by decide)).trans (((w342.other 18 (by decide)).trans (k18_s338)))))))))))))),
      ((w360 23).trans (((w358.other 23 (by decide)).trans (((w354.other 23 (by decide)).trans (((w350 23).trans (((w346.other 23 (by decide)).trans (((w344.other 23 (by decide)).trans (((w342.other 23 (by decide)).trans (((w338 23).trans (((w334.other 23 (by decide)).trans (((w330 23).trans (g23)))))))))))))))))))),
      ((w360 5).trans (((w358.other 5 (by decide)).trans (g354v)))),
      ((w360 6).trans (g358v))⟩,?_,wrote⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left valid];exact (((((((((l330.join l334).join l338).join l342).join l344).join l346).join l350).join l354).join l358).join l360)
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left valid]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed v.toRead
        | with_reducible exact readAllowed cellR
        | with_reducible exact writeAllowed v
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_left valid,List.length_cons,List.length_nil];decide
    · exact keepBytes v wrote
  · rw [ite_eq_left (Nat.le_of_not_lt valid)] at h338
    obtain ⟨s354,h354,l354,w354⟩ := op354 ha h338
    have g354v : s354.cpu.reg 5 = addr (voter a (i+1)) := by
      rw [w354.value,k5_s338,voterNext]
    have b354 : s354.cpu.mem = s.cpu.mem := ((w354.mem).trans (b338))
    obtain ⟨s358,h358,l358,w358⟩ := op358 ha h354
    have g358v : s358.cpu.reg 6 = addr (a.validators-(i+1)) := by
      rw [w358.value,((w354.other 6 (by decide)).trans (k6_s338)),voteDec hi]
    have b358 : s358.cpu.mem = s.cpu.mem := ((w358.mem).trans (b354))
    obtain ⟨s360,h360,l360,w360,m360⟩ := op360 ha h358
    have b360 : s360.cpu.mem = s.cpu.mem := ((m360).trans (b358))
    simp only [ite_eq_right valid]
    refine ⟨s360,⟨h360,
      ((w360 9).trans (((w358.other 9 (by decide)).trans (((w354.other 9 (by decide)).trans (((w338 9).trans (((w334.other 9 (by decide)).trans (((w330 9).trans (g9)))))))))))),
      ((w360 19).trans (((w358.other 19 (by decide)).trans (((w354.other 19 (by decide)).trans (k19_s338)))))),
      ((w360 18).trans (((w358.other 18 (by decide)).trans (((w354.other 18 (by decide)).trans (k18_s338)))))),
      ((w360 23).trans (((w358.other 23 (by decide)).trans (((w354.other 23 (by decide)).trans (((w338 23).trans (((w334.other 23 (by decide)).trans (((w330 23).trans (g23)))))))))))),
      ((w360 5).trans (((w358.other 5 (by decide)).trans (g354v)))),
      ((w360 6).trans (g358v))⟩,?_,by unfold bytes;rw [b360]⟩
    constructor
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right valid];exact (((((l330.join l334).join l338).join l354).join l358).join l360)
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right valid]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed v.toRead
    · simp only [tapeLog,chunkLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,ite_eq_right valid,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b360]

end Lantern.Proofs.RISCV64.StorePrune

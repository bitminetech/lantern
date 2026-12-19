import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.RISCV64.WeighJustificationAndFinalization.PublishPrevious

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}


variable {path : Tape}

theorem finishCommit4 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 4) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e a.preset 444 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaCommit4 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCommit4 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  have small := srcOK nz
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_16,v1_17⟩ := runCommit4 ha he nz (pub.old (finalIndex a+4) (by omega) (by unfold order;split <;> omega)) h keep g10 g11 g12 g14 g16 g17
  have pub1 := Progress.advance he pub 15 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishWriteBits ha he pub1 agree h1 k1 v1_10 v1_12 v1_14 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishCommit3 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 3) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e a.preset 436 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaCommit3 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCommit3 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  have small := srcOK nz
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_16,v1_17⟩ := runCommit3 ha he nz (pub.old (finalIndex a+3) (by omega) (by unfold order;split <;> omega)) h keep g10 g11 g12 g14 g16 g17
  have pub1 := Progress.advance he pub 14 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCommit4 ha he pub1 agree nz h1 k1 v1_10 v1_11 v1_12 v1_14 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishCommit2 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 2) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e a.preset 428 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaCommit2 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCommit2 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  have small := srcOK nz
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_16,v1_17⟩ := runCommit2 ha he nz (pub.old (finalIndex a+2) (by omega) (by unfold order;split <;> omega)) h keep g10 g11 g12 g14 g16 g17
  have pub1 := Progress.advance he pub 13 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCommit3 ha he pub1 agree nz h1 k1 v1_10 v1_11 v1_12 v1_14 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishCommit1 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 1) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e a.preset 420 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaCommit1 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCommit1 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  have small := srcOK nz
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_16,v1_17⟩ := runCommit1 ha he nz (pub.old (finalIndex a+1) (by omega) (by unfold order;split <;> omega)) h keep g10 g11 g12 g14 g16 g17
  have pub1 := Progress.advance he pub 12 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCommit2 ha he pub1 agree nz h1 k1 v1_10 v1_11 v1_12 v1_14 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishCommit0 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 0) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e a.preset 412 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaCommit0 a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaCommit0 a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  have small := srcOK nz
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_16,v1_17⟩ := runCommit0 ha he nz (pub.old (finalIndex a+0) (by omega) (by unfold order;split <;> omega)) h keep g10 g11 g12 g14 g16 g17
  have pub1 := Progress.advance he pub 11 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCommit1 ha he pub1 agree nz h1 k1 v1_10 v1_11 v1_12 v1_14 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

theorem finishFinal (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem 0) (agree : ref a = .ok (updated a))
    (h : Ready e a.preset 408 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (returnAt (viaFinal a).1) v t ∧
      Segment e u s v t (eventsLog e a ((viaFinal a).2)) ∧
      Unchanged m a t.mem ∧
      Held e t ∧
      Result m a (t.reg 10).toNat t.mem := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_14,v1_16,v1_17⟩ := runFinal ha he h keep g10 g11 g12 g14 g15 g16 g17
  have pub1 : Progress m a s1.mem 0 := by rw [b1];exact pub
  by_cases c1 : source a = 0
  · rw [ite_eq_left c1] at h1
    rw [viaFinal,ite_eq_left c1]
    obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishWriteBits ha he (pub1.unchangedFinal c1) agree h1 k1 v1_10 v1_12 v1_14 v1_16 v1_17
    exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaFinal,ite_eq_right c1]
  obtain ⟨u2,s2,h2,p2,b2,k2,res⟩ := finishCommit0 ha he pub1 agree c1 h1 k1 v1_10 v1_11 v1_12 v1_14 v1_16 v1_17
  exact ⟨u2,s2,h2,p1.join p2,b2,k2,res⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

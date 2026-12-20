import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Correspond

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

variable {d : Setup} {b : Lantern.Reference.Memory} {l k : Log}

open lantern_get_seed (fnDataBytes)

theorem refilter (ha : Admitted e m a) (s : Cpu) (sp : s.regs.get .rsp = addr (frame e-8))
    (l : Log) (w : Bool) :
    fnDataBytes e.env w (obs s l) =
      (fnDataBytes (seedEnv e.layout e.pr s e.authority).toEnv w (obs s l)).filter
        (fun p => !decide (stack e.env p) && !decide (code e.env p)) := by
  let c := (seedEnv e.layout e.pr s e.authority).toEnv
  have sub := (childStack ha c sp (by change 736 ≤ _;exact Nat.le_refl _)).inside
  have eq : (fun p => !decide (stack e.env p) && !decide (code e.env p)) =
      (fun p => (!decide (stack e.env p) && !decide (code e.env p)) &&
        (!decide (stack c p) && !decide (code c p))) := by
    funext p
    by_cases h : stack e.env p
    · simp [h]
    have u : ¬stack c p := fun v => h (sub _ v)
    have g : code c p ↔ code e.env p := Iff.rfl
    simp [u,h,g]
  unfold fnDataBytes
  rw [List.filter_filter]
  exact congrArg (fun f => List.filter f _) eq

theorem relatedSeed (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    {c1 c2 s1 s2 f1 f2 : Cpu}
    (x : SeedVisit e m a c1 s1 f1 l) (y : SeedVisit d b a c2 s2 f2 k) :
    Paired e d s1 s2 l k := by
  have in1 := seedEntry (b := s1.mem.read) he (room ha he)
  have in2 := seedEntry (b := s2.mem.read) hf (room hb hf)
  have ad2 := y.receipt.admitted
  rw [← eq.areaEq] at in2 ad2
  have sp := x.receipt.child.sp.trans (by rw [eq.frameEq];exact y.receipt.child.sp.symm : _ = s2.regs.get .rsp)
  have eph : SameBytes s2.mem.read s1.mem.read a.epoch 8 := by
    intro j hj
    rw [x.before.epoch (space ha) he j hj,y.before.epoch (space hb) hf j hj,data.epoch j hj]

  have rd : ∀ p, GetSeed.readable s1.mem.read (seedArgs a (area e)) p → s1.mem.read p = s2.mem.read p := by
    have atPoint {t n : Nat} (h : SameBytes s2.mem.read s1.mem.read t n)
        {p : Val} (hp : Within t n p) : s1.mem.read p = s2.mem.read p := by
      unfold Within at hp
      have ep : addr (t + (p.toNat - t)) = p := by rw [Nat.add_sub_of_le hp.1];simp [addr]
      simpa only [ep] using h (p.toNat-t) (by omega)
    intro p hp
    rcases hp with h|h|h
    · apply atPoint (t := a.state) (n := a.extent) _ h
      intro j hj
      rw [x.before.state (space ha) he j hj,y.before.state (space hb) hf j hj,data.state j hj]
    · exact atPoint eph h
    · apply atPoint (t := area e+32) (n := 4) _ h
      intro j hj
      have z := y.input
      rw [← eq.areaEq] at z
      have dom : readLE s1.mem.read (area e+32) 4 = readLE s2.mem.read (area e+32) 4 :=
        x.input.trans z.symm
      have same : byteAt s1.mem.read (area e+32+j) = byteAt s2.mem.read (area e+32+j) := by
        rw [← GetSeed.byteAt_eq_readLE_shift _ _ 4 j hj,← GetSeed.byteAt_eq_readLE_shift _ _ 4 j hj,dom]
      exact congrArg UInt8.toBitVec same

  obtain ⟨pc,rd₀,wr,cl⟩ := lantern_get_seed.pairedTrace in1 in2 x.receipt.admitted ad2
    (by change e.layout.base = d.layout.base;rw [eq.base])
    (by change e.layout.size = d.layout.size;rw [eq.base])
    (by change e.layout.seedOffset = d.layout.seedOffset;rw [eq.base]) rfl sp
    (by change e.layout.shortOffset = d.layout.shortOffset;rw [eq.base])
    rd
    x.receipt.execution x.receipt.closed y.receipt.execution y.receipt.closed
  refine ⟨pc,fun w => ?_,cl⟩
  rw [refilter ha s1 x.receipt.child.sp,refilter hb s2 y.receipt.child.sp]
  have filters := funext eq.filter
  rw [filters]
  cases w
  · exact congrArg (List.filter _) rd₀
  · exact congrArg (List.filter _) wr

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

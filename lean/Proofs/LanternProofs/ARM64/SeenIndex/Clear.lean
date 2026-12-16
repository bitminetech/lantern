import LanternProofs.ARM64.SeenIndex.Wipe

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}


variable {l : Layout} {T : Index}

def clearLog (e : Env) (l : Layout) (i : Nat) : Nat → List Event
  | 0 => [quiet e 4,quiet e 5]
  | n+1 => quiet e 4 :: quiet e 5 :: (wipeLog e l i ++ clearLog e l (i+1) n)

theorem clearAll (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (sum : i+n = l.slots) (b : Clear e a l i s 4)
    (c : Cleared m l s.mem.read8 0 i) :
    ∃ t, Clear e a l l.slots t 9 ∧ Installed m l t.mem.read8 empty ∧
      Path e s t (clearLog e l i n) := by
  have hv : Valid l a := eq.symm ▸ he.valid
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at sum
    subst i
    obtain ⟨t,h,mem,p⟩ := test4 hv ha (Nat.le_refl _) b
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact ⟨t,h,by rw [mem];exact c.empty,p⟩
  | succ n ih =>
    have hi : i < l.slots := by omega
    obtain ⟨s',h,mem,p⟩ := test4 hv ha (Nat.le_of_lt hi) b
    rw [ite_eq_left hi] at h
    obtain ⟨s'',hv',cv,q⟩ := wipe hv ha hi h (by rw [mem];exact c)
    obtain ⟨t,b',c',z⟩ := ih (by omega) hv' cv
    refine ⟨_,b',c',?_⟩
    intro f log run
    simp only [clearLog,List.cons_append,List.append_assoc]
    exact p _ _ (q _ _ (z _ _ run))

end Lantern.ARM64.SeenIndex

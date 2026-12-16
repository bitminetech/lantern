import LanternProofs.X86_64.SeenIndex.Wipe

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

variable {l : Layout} {T : Index}

def clearLog (e : Env) : Nat → Log
  | 0 => [(e.base+addr 14,op14),(e.base+addr 17,op17)]
  | n+1 => (e.base+addr 14,op14) :: (e.base+addr 17,op17) :: (wipeLog e ++ clearLog e n)
def clearData (l : Layout) : Nat → List DataAccess
  | 0 => []
  | n+1 => wipeData l n ++ clearData l n

theorem clearAll (hv : Valid l a) (ha : admitted e m a)
    (hi : i ≤ l.slots) (b : Clear e a l i s 14) (c : Cleared m l s.mem.read i l.slots) :
    ∃ t, Clear e a l 0 t 32 ∧ Installed m l t.mem.read empty ∧
      Path e m a s t (clearLog e i) (clearData l i) := by
  induction i generalizing s with
  | zero =>
    obtain ⟨t,h,mem,p⟩ := test14 ha (by decide) b
    rw [ite_eq_left rfl] at h
    exact ⟨t,h,by rw [mem];exact c.empty,p⟩
  | succ i ih =>
    obtain ⟨u,h,mem,p⟩ := test14 ha (Nat.lt_of_le_of_lt hi hv.slotsLt) b
    rw [ite_eq_right (Nat.succ_ne_zero i)] at h
    obtain ⟨v,hv',cv,q⟩ := wipe hv ha hi h (by rw [mem];exact c)
    obtain ⟨t,b',c',z⟩ := ih (by omega) hv' cv
    refine ⟨_,b',c',?_⟩
    intro log data run
    simp only [clearLog,clearData,List.append_assoc,List.cons_append]
    exact p _ _ (q _ _ (z _ _ run))

end Lantern.X86_64.SeenIndex

import LanternProofs.E1QtyStores
import LanternProofs.ARM64.lantern_e1_qty.Round

namespace Lantern.Proofs.ARM64.lantern_e1_qty

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Qty
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def loopEvents (e : Env) (a : Args) : Nat → Nat → Nat → List Event
  | 0, _, _ => []
  | k+1, j, v => roundEvents e a j v ++ loopEvents e a k (j+1) (v/16)

theorem spread (he : Entry m a) (ha : admitted e m a)
    (k : Nat) {j v : Nat} {xs : List UInt8} (room : k+j ≤ 16) (hv : v < 2^64)
    (len : digits v = k) (hx : xs.length = j)
    (pos : At e s 3) (val : get s 9 = addr v)
    (count : get s 11 = addr (cursor j)) (ptr : get s 12 = addr (port a j))

    (data : Suffix a s.mem.read8 xs) (fr : Framed m a s.mem.read8) :
    ∃ t, At e t 13 ∧ get t 11 = addr (cursor (j+k)) ∧
      get t 12 = addr (port a (j+k)) ∧
      Suffix a t.mem.read8 (octets v ++ xs) ∧ Framed m a t.mem.read8 ∧
      Fragment e s t (loopEvents e a k j v) := by
  induction k generalizing s j v xs with
  | zero => rw [digitsEq] at len;omega
  | succ k ih =>
    obtain ⟨t,p,vl,c,o,st,w⟩ :=
      oneRound (j := j) he ha pos (by omega) hv val count ptr  fr
    obtain ⟨d,f⟩ := st.push he (by omega) hx data fr
    rw [digitsEq] at len
    rw [octetsEq,List.append_assoc,List.singleton_append]
    by_cases h : v/16 = 0
    · rw [ite_eq_left h] at len p ⊢
      have hz : k = 0 := by omega
      subst k
      refine ⟨t,p,c,o,d,f,?_⟩
      simpa only [loopEvents,List.append_nil] using w
    · rw [ite_eq_right h] at len p ⊢
      obtain ⟨u,done,cu,ou,du,fu,wu⟩ := ih (v := v/16) (j := j+1)
        (xs := UInt8.ofNat (digit v) :: xs) (by omega) (by omega) (by omega)
        (by rw [List.length_cons,hx]) p vl c o  d f
      rw [show j+(k+1) = j+1+k by omega]
      exact ⟨u,done,cu,ou,du,fu,fragmentAppend w wu⟩

end Lantern.Proofs.ARM64.lantern_e1_qty

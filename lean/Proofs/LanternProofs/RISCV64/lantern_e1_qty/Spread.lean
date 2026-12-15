import LanternProofs.E1QtyStores
import LanternProofs.RISCV64.lantern_e1_qty.Round

namespace Lantern.Proofs.RISCV64.lantern_e1_qty

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1Qty


open EthLib.Base.ByteOrder

def loopEvents (e : Env) (a : Args) : Nat → Nat → Nat → List Event
  | 0, _, _ => []
  | k+1, j, v => roundEvents e a j v ++ loopEvents e a k (j+1) (v/16)

theorem spread (he : Entry ref a) (ha : admitted e ref a)
    (k : Nat) {j v : Nat} {xs : List UInt8} (room : k+j ≤ 16) (hv : v < 2^64)
    (len : digits v = k) (hx : xs.length = j)
    (pos : At e b s 4) (val : get s 5 = addr v)
    (count : get s 7 = addr (cursor j)) (ptr : get s 28 = addr (port a j))
    (ten : get s 29 = 10)
    (data : Suffix a s.mem xs) (fr : Framed ref a s.mem) :
    ∃ n t, At e n t 13 ∧ get t 7 = addr (cursor (j+k)) ∧
      get t 28 = addr (port a (j+k)) ∧
      Suffix a t.mem (octets v ++ xs) ∧ Framed ref a t.mem ∧
      Fragment e b s n t (loopEvents e a k j v) := by
  induction k generalizing b s j v xs with
  | zero => rw [digitsEq] at len;omega
  | succ k ih =>
    obtain ⟨n,t,p,vl,c,o,tn,st,w⟩ :=
      oneRound (j := j) he ha pos (by omega) hv val count ptr ten fr
    obtain ⟨d,f⟩ := st.push he (by omega) hx data fr
    rw [digitsEq] at len
    rw [octetsEq,List.append_assoc,List.singleton_append]
    by_cases h : v/16 = 0
    · rw [ite_eq_left h] at len p ⊢
      have hz : k = 0 := by omega
      subst k
      refine ⟨n,t,p,c,o,d,f,?_⟩
      simpa only [loopEvents,List.append_nil] using w
    · rw [ite_eq_right h] at len p ⊢
      obtain ⟨q,u,done,cu,ou,du,fu,wu⟩ := ih (v := v/16) (j := j+1)
        (xs := UInt8.ofNat (digit v) :: xs) (by omega) (by omega) (by omega)
        (by rw [List.length_cons,hx]) p vl c o tn d f
      rw [show j+(k+1) = j+1+k by omega]
      exact ⟨q,u,done,cu,ou,du,fu,fragmentAppend w wu⟩

end Lantern.Proofs.RISCV64.lantern_e1_qty

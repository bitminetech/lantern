import LanternProofs.E1QtyStores
import LanternProofs.X86_64.lantern_e1_qty.Round

namespace Lantern.Proofs.X86_64.lantern_e1_qty

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Qty
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def loopRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => roundRows v ++ loopRows k (v/16)

def loopWrites (a : Args) : Nat → Nat → List DataAccess
  | 0, _ => []
  | k+1, j => byteAccess (port a j) :: loopWrites a k (j+1)

theorem spread (he : Entry m a) (ha : admitted e m a)
    (k : Nat) {j v : Nat} {xs : List UInt8} (room : k+j ≤ 16) (hv : v < 2^64)
    (len : digits v = k) (hx : xs.length = j)
    (pos : At e s 16) (val : get s .rax = addr v)
    (count : get s .r8 = addr (cursor j)) (ptr : get s .rcx = addr (port a j))

    (data : Suffix a s.mem.read xs) (fr : Framed m a s.mem.read) :
    ∃ t, At e t 53 ∧ get t .r8 = addr (cursor (j+k)) ∧
      get t .rcx = addr (port a (j+k)) ∧
      Suffix a t.mem.read (octets v ++ xs) ∧ Framed m a t.mem.read ∧
      Fragment e s t (loopRows k v) (loopWrites a k j) := by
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
      simpa only [loopRows,loopWrites,List.append_nil] using w
    · rw [ite_eq_right h] at len p ⊢
      obtain ⟨u,done,cu,ou,du,fu,wu⟩ := ih (v := v/16) (j := j+1)
        (xs := UInt8.ofNat (digit v) :: xs) (by omega) (by omega) (by omega)
        (by rw [List.length_cons,hx]) p vl c o  d f
      rw [show j+(k+1) = j+1+k by omega]
      exact ⟨u,done,cu,ou,du,fu,w.append wu⟩

end Lantern.Proofs.X86_64.lantern_e1_qty

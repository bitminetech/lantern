import LanternProofs.RlpUint256Stores
import LanternProofs.RISCV64.lantern_rlp_uint256.Round

namespace Lantern.Proofs.RISCV64.lantern_rlp_uint256

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpUint256


open EthLib.Base.ByteOrder

def loopEvents (e : Env) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | k+1, j => roundEvents e a j ++ loopEvents e a k (j+1)

theorem spread (he : Entry ref a) (ha : admitted e ref a)
    (k : Nat) {j v b0 : Nat} {xs : List UInt8} (room : k+j ≤ 32)
    (partVal : v = value ref a / 256^j) (hx : xs.length = j)
    (pos : At e b s (if k = 0 then 24 else 16))
    (input : get s 29 = addr (a.view+j)) (left : get s 30 = addr k)
    (tag0 : get s 6 = addr b0)
    (count : get s 7 = addr (cursor j)) (ptr : get s 28 = addr (port a j))
    (suffix : Suffix a s.mem xs) (fr : Framed ref a s.mem) :
    ∃ n t, At e n t 24 ∧ get t 6 = addr (b0+k) ∧
      get t 7 = addr (cursor (j+k)) ∧ get t 28 = addr (port a (j+k)) ∧
      Suffix a t.mem (toBE.go k v xs) ∧ Framed ref a t.mem ∧
      Fragment e b s n t (loopEvents e a k j) := by
  induction k generalizing b s j v b0 xs with
  | zero =>
    refine ⟨b,s,pos,tag0,count,ptr,suffix,fr,?_⟩
    exact fun _ _ _ h => h
  | succ k ih =>
    obtain ⟨n,t,p,hi',hl',hb,hc,hp,store,walk⟩ := oneRound he ha (j := j) (k := k) (b0 := b0) pos
      (by omega) input left tag0 count ptr fr
    rw [← partVal] at store
    obtain ⟨data,frame⟩ := store.push he (by omega) hx suffix fr
    have next : v/256 = value ref a / 256^(j+1) := by
      rw [partVal,Nat.div_div_eq_div_mul,Nat.pow_succ]
    obtain ⟨u,out,done,tag',count',ptr',data',fr',walk'⟩ := ih (j := j+1) (v := v/256)
      (b0 := b0+1) (xs := UInt8.ofNat v :: xs) (by omega) next (by simp [hx])
      p hi' hl' hb hc hp data frame
    rw [show b0+(k+1) = b0+1+k by omega,show j+(k+1) = j+1+k by omega,toBE.go]
    exact ⟨u,out,done,tag',count',ptr',data',fr',fragmentAppend walk walk'⟩

end Lantern.Proofs.RISCV64.lantern_rlp_uint256

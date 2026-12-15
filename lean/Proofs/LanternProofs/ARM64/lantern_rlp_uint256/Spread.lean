import LanternProofs.RlpUint256Stores
import LanternProofs.ARM64.lantern_rlp_uint256.Round

namespace Lantern.Proofs.ARM64.lantern_rlp_uint256

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint256
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def loopEvents (e : Env) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | k+1, j => roundEvents e a j ++ loopEvents e a k (j+1)

theorem spread (he : Entry m a) (ha : admitted e m a)
    (k : Nat) {j v b0 : Nat} {xs : List UInt8} (room : k+j ≤ 32)
    (partVal : v = value m a / 256^j) (hx : xs.length = j)
    (pos : At e s (if k = 0 then 26 else 18))
    (input : get s 13 = addr (a.view+j)) (left : get s 14 = addr k)
    (tag0 : get s 10 = addr b0)
    (count : get s 11 = addr (cursor j)) (ptr : get s 12 = addr (port a j))
    (suffix : Suffix a s.mem.read8 xs) (fr : Framed m a s.mem.read8) :
    ∃ t, At e t 26 ∧ get t 10 = addr (b0+k) ∧
      get t 11 = addr (cursor (j+k)) ∧ get t 12 = addr (port a (j+k)) ∧
      Suffix a t.mem.read8 (toBE.go k v xs) ∧ Framed m a t.mem.read8 ∧
      Fragment e s t (loopEvents e a k j) := by
  induction k generalizing s j v b0 xs with
  | zero =>
    refine ⟨s,pos,tag0,count,ptr,suffix,fr,?_⟩
    exact fragmentEmpty e s
  | succ k ih =>
    obtain ⟨t,p,hi',hl',hb,hc,hp,store,walk⟩ := oneRound he ha (j := j) (k := k) (b0 := b0) pos
      (by omega) input left tag0 count ptr fr
    rw [← partVal] at store
    obtain ⟨data,frame⟩ := store.push he (by omega) hx suffix fr
    have next : v/256 = value m a / 256^(j+1) := by
      rw [partVal,Nat.div_div_eq_div_mul,Nat.pow_succ]
    obtain ⟨out,done,tag',count',ptr',data',fr',walk'⟩ := ih (j := j+1) (v := v/256)
      (b0 := b0+1) (xs := UInt8.ofNat v :: xs) (by omega) next (by simp [hx])
      p hi' hl' hb hc hp data frame
    rw [show b0+(k+1) = b0+1+k by omega,show j+(k+1) = j+1+k by omega,toBE.go]
    exact ⟨out,done,tag',count',ptr',data',fr',fragmentAppend walk walk'⟩

end Lantern.Proofs.ARM64.lantern_rlp_uint256

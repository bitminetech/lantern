import LanternProofs.RlpUint256Stores
import LanternProofs.X86_64.lantern_rlp_uint256.Round

namespace Lantern.Proofs.X86_64.lantern_rlp_uint256

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint256
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def loopRows : Nat → List Nat
  | 0 => []
  | k+1 => roundRows ++ loopRows k

def loopAccess (a : Args) : Nat → Nat → List DataAccess
  | 0, _ => []
  | k+1, j => readAt a j :: byteAccess (port a j) :: loopAccess a k (j+1)

theorem spread (he : Entry m a) (ha : admitted e m a)
    (k : Nat) {j v b0 : Nat} {xs : List UInt8} (room : k+j ≤ 32)
    (partVal : v = value m a / 256^j) (hx : xs.length = j)
    (pos : At e s (if k = 0 then 107 else 79))
    (input : get s .r9 = addr (a.view+j)) (left : get s .r10 = addr k)
    (tag0 : get s .rdx = addr b0)
    (count : get s .r8 = addr (cursor j)) (ptr : get s .rcx = addr (port a j))
    (suffix : Suffix a s.mem.read xs) (fr : Framed m a s.mem.read) :
    ∃ t, At e t 107 ∧ get t .rdx = addr (b0+k) ∧
      get t .r8 = addr (cursor (j+k)) ∧ get t .rcx = addr (port a (j+k)) ∧
      Suffix a t.mem.read (toBE.go k v xs) ∧ Framed m a t.mem.read ∧
      Fragment e s t (loopRows k) (loopAccess a k j) := by
  induction k generalizing s j v b0 xs with
  | zero =>
    refine ⟨s,pos,tag0,count,ptr,suffix,fr,?_⟩
    exact ⟨.nil _,rfl,by simp [loopRows,path,observe],by simp [loopRows,path]⟩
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
    exact ⟨out,done,tag',count',ptr',data',fr',walk.append walk'⟩

end Lantern.Proofs.X86_64.lantern_rlp_uint256

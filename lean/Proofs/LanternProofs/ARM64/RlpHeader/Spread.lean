import LanternProofs.RlpHeaderStores
import LanternProofs.ARM64.RlpHeader.Round

namespace Lantern.Proofs.ARM64.RlpHeader

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def loopEvents (e : Env) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | k+1, j => roundEvents e a j ++ loopEvents e a k (j+1)

theorem spread (he : Entry m a) (ha : admitted forward e m a)
    (k : Nat) {j v b0 : Nat} {xs : List UInt8} (room : k+j ≤ 8) (hv : v < 2^64)
    (width : byteLength v = k) (hx : xs.length = j)
    (pos : At e s (if k = 0 then 15 else 9))
    (val : get s 9 = addr v) (tag0 : get s 10 = addr b0)
    (count : get s 11 = addr (cursor forward j)) (ptr : get s 12 = addr (port a j))
    (suffix : Suffix a s.mem.read8 xs) (fr : Framed m a s.mem.read8) :
    ∃ t, At e t 15 ∧ get t 10 = addr (b0+k) ∧
      get t 11 = addr (cursor forward (j+k)) ∧ get t 12 = addr (port a (j+k)) ∧
      Suffix a t.mem.read8 (toBE.go k v xs) ∧ Framed m a t.mem.read8 ∧
      Fragment e s t (loopEvents e a k j) := by
  induction k generalizing s j v b0 xs with
  | zero =>
    refine ⟨s,pos,tag0,count,ptr,suffix,fr,?_⟩
    exact fragmentEmpty e s
  | succ k ih =>
    obtain ⟨t,p,hv',hb,hc,hp,store,walk⟩ := oneRound he ha (j := j) (v := v) (b0 := b0) pos
      (by omega) hv val tag0 count ptr fr
    obtain ⟨data,frame⟩ := store.push he (by omega) hx suffix fr
    have w' := quotient width
    have iff0 : v/256 = 0 ↔ k = 0 := by
      constructor
      · intro h;rw [h,byteLength_zero] at w';exact w'.symm
      · intro h
        apply Classical.byContradiction
        intro hn
        have := byteLength_pos hn
        omega
    simp only [iff0] at p
    obtain ⟨out,done,tag',count',ptr',data',fr',walk'⟩ := ih (j := j+1) (v := v/256)
      (b0 := b0+1) (xs := UInt8.ofNat v :: xs) (by omega) (by omega) w' (by simp [hx])
      p hv' hb hc hp data frame
    rw [show b0+(k+1) = b0+1+k by omega,show j+(k+1) = j+1+k by omega,toBE.go]
    exact ⟨out,done,tag',count',ptr',data',fr',fragmentAppend walk walk'⟩

end Lantern.Proofs.ARM64.RlpHeader

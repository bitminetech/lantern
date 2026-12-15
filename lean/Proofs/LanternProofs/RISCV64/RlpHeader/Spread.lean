import LanternProofs.RlpHeaderStores
import LanternProofs.RISCV64.RlpHeader.Round

namespace Lantern.Proofs.RISCV64.RlpHeader

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpHeader


open EthLib.Base.ByteOrder

def loopEvents (e : Env) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | k+1, j => roundEvents e a j ++ loopEvents e a k (j+1)

theorem spread (he : Entry ref a) (ha : admitted forward e ref a)
    (k : Nat) {j v b0 : Nat} {xs : List UInt8} (room : k+j ≤ 8) (hv : v < 2^64)
    (width : byteLength v = k) (hx : xs.length = j)
    (pos : At forward e b s (if k = 0 then 15 else 9))
    (val : get s 5 = addr v) (tag0 : get s 6 = addr b0)
    (count : get s 7 = addr (cursor forward j)) (ptr : get s 28 = addr (port a j))
    (suffix : Suffix a s.mem xs) (fr : Framed ref a s.mem) :
    ∃ n t, At forward e n t 15 ∧ get t 6 = addr (b0+k) ∧
      get t 7 = addr (cursor forward (j+k)) ∧ get t 28 = addr (port a (j+k)) ∧
      Suffix a t.mem (toBE.go k v xs) ∧ Framed ref a t.mem ∧
      Fragment e b s n t (loopEvents e a k j) := by
  induction k generalizing b s j v b0 xs with
  | zero =>
    refine ⟨b,s,pos,tag0,count,ptr,suffix,fr,?_⟩
    exact fun _ _ _ h => h
  | succ k ih =>
    obtain ⟨n,t,p,hv',hb,hc,hp,store,walk⟩ := oneRound he ha (j := j) (v := v) (b0 := b0) pos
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
    obtain ⟨u,out,done,tag',count',ptr',data',fr',walk'⟩ := ih (j := j+1) (v := v/256)
      (b0 := b0+1) (xs := UInt8.ofNat v :: xs) (by omega) (by omega) w' (by simp [hx])
      p hv' hb hc hp data frame
    rw [show b0+(k+1) = b0+1+k by omega,show j+(k+1) = j+1+k by omega,toBE.go]
    exact ⟨u,out,done,tag',count',ptr',data',fr',fragmentAppend walk walk'⟩

end Lantern.Proofs.RISCV64.RlpHeader

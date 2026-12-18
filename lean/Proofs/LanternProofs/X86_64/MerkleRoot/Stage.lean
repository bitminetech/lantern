import LanternProofs.MerkleRootRound
import LanternProofs.X86_64.MerkleRoot.Scalar2
import LanternProofs.X86_64.MerkleRoot.Scalar3
import LanternProofs.X86_64.MerkleRoot.Pick

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def Source (e : Env) (a : Args) (p : Nat) : Prop :=
  (Fits p 32 ∧ ∀ q, Within p 32 q → Readable a q) ∨ p = low e+136 ∨ p = low e+168

theorem Source.fit (ha : admitted e m a) (h : Source e a p) : Fits p 32 := by
  rcases h with h|rfl|rfl
  · exact h.1
  · exact lowFit ha (by decide)
  · exact lowFit ha (by decide)

theorem Source.safe (ha : admitted e m a) (h : Source e a p) (q : Val) (hq : Within p 32 q) :
    ¬Within (buf e+24) 72 q ∧ (Readable a q ∨ stack e q) := by
  rcases h with h|rfl|rfl
  · have rd := h.2 q hq
    exact ⟨fun bad => (ha.2.1.stackApart q
      (inStack ha (localByte ha (i := 64) (n := 72) (by decide) bad))).2.1 rd,.inl rd⟩
  · exact ⟨by unfold buf Within at *;omega,.inr (inStack ha (localByte ha (by decide) hq))⟩
  · exact ⟨by unfold buf Within at *;omega,.inr (inStack ha (localByte ha (by decide) hq))⟩

variable {x y : Nat} {z : Memory}

structure Copying (e : Env) (a : Args) (z : Memory) (s : Cpu) (x y i n : Nat) : Prop where
  ready : Ready e a s i
  first : s.regs.get .rdi = addr x
  second : s.regs.get .rsi = addr y
  partialPair : Staged z s.mem.read (buf e) x y n

theorem copied (ha : admitted e m a) (src : Source e a p) (staged : Staged z s.mem.read (buf e) x y n)
    (hi : k+8 ≤ 32) :
    s.mem.readSize .q (addr (p+k)) = addr (u64At z (p+k)) := by
  have fit : Fits (p+k) 8 := by have := src.fit ha;unfold Fits at *;omega
  rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit]
  exact congrArg addr (wordEq fit fun q hq => staged.frame q (src.safe ha q (by unfold Within at *;omega)).1)

end Lantern.X86_64.MerkleRoot

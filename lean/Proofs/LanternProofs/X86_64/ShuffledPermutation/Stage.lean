import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Seed

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




variable {v x j : Nat}
theorem lowAligned (ha : admitted e m a) : low e % 16 = 8 := by
  have := room ha
  have := ha.2.1.aligned
  unfold low;omega

structure Destination (e : Env) (a : Args) (p : Nat) : Prop where
  fit : Fits p 32
  align : p % 8 = 0
  sep : Apart (buf e) 40 p 32 ∧ Apart (buf e+72) 8 p 32
  kind : ∀ q, Within p 32 q → (Within (buf e+40) 32 q) ∨
    (Within a.work a.workBytes q ∧ ¬Within a.work 8 q)

theorem pivotDest (ha : admitted e m a) : Destination e a (buf e+40) := by
  have := lowAligned ha
  have := lowFit ha (i := 0) (n := 176) (by decide)
  unfold Fits at *
  constructor
  · unfold buf Fits;omega
  · unfold buf;omega
  · unfold buf Apart;omega
  · intro q hq;exact .inl hq

theorem digestDest (ha : admitted e m a) (l : Layout m a n) (hk : k < buckets n) :
    Destination e a (digest a k) := by
  have range (q) (z : Within (digest a k) 32 q) := l.digestRange hk z
  have fit := l.digestFit hk
  have lw := lowFit ha (i := 0) (n := 176) (by decide)
  have sep : Apart (low e) 176 (digest a k) 32 := by
    by_contra no
    let j := max (low e) (digest a k)
    have lim : j < 2^64 := by unfold j;unfold Fits at *;omega
    have pos : (addr j).toNat = j := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt lim)
    have both : Within (low e) 176 (addr j) ∧ Within (digest a k) 32 (addr j) := by
      unfold Within;rw [pos];unfold j;unfold Apart at no;omega
    exact (ha.2.1.stackApart _ (inStack ha (localByte ha (i := 0) (n := 176) (by decide) both.1))).2.2 (.inl (range _ both.2))
  refine ⟨fit,?_,?_,fun q z => .inr ⟨range _ z,?_⟩⟩
  · have := l.entry.workAlign;unfold digest;omega
  · unfold Apart at *;unfold buf;omega
  · unfold digest Within at *;omega

def site (n : Nat) := if n = 33 then 217 else 297
def front (e : Env) (n : Nat) := if n = 33 then [entry e 217 i217] else [entry e 297 i297]
def back (n : Nat) := site n + 5
def link (e : Env) (n : Nat) := origin e + addr (back n)
def frontAcc (e : Env) := [wr (low e) 8]
def movesAcc (e : Env) := [wr (low e+72) 8,wr (low e+112) 8]

structure Staged (e : Env) (m : Memory) (a : Args) (s : Cpu) (x j n v p : Nat) : Prop
    extends Round e m a s (site n) x j where
  valid : n = 33 ∨ n = 37
  suffix : u64At s.mem.read (buf e+32) = v
  size : u64At s.mem.read (buf e+72) = n
  first : s.regs.get .rdi = addr (buf e)
  lengthArg : s.regs.get .rsi = addr (buf e+72)
  outArg : s.regs.get .rdx = addr p

theorem preserveSeed {p : Nat} {b f : Memory}
    (fit : Fits p 32) (eq : ∀ q, Within p 32 q → f q = b q) :
    seedAt f p = seedAt b p :=
  rootExt (fun _ hj => congrArg UInt8.ofBitVec (eq _ (inside fit hj)))


end Lantern.X86_64.ShuffledPermutation

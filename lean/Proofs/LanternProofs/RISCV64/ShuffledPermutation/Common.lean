import LanternProofs.RISCV64.ShuffledPermutation.Seed

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


abbrev buf (e : Env) := low e

structure Destination (e : Env) (a : Args) (p : Nat) : Prop where
  fit : Fits p 32
  align : p % 8 = 0
  sep : Apart (buf e) 40 p 32 ∧ Apart (buf e+72) 8 p 32
  kind : ∀ q, Within p 32 q → (Within (buf e+40) 32 q) ∨
    (Within a.work a.workBytes q ∧ ¬Within a.work 8 q)

theorem pivotDest (ha : admitted e m a) : Destination e a (buf e+40) := by
  have := lowAligned ha
  have := lowFit ha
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
  have lw := lowFit ha
  have sep : Apart (low e) 176 (digest a k) 32 := by
    by_contra no
    let j := max (low e) (digest a k)
    have lim : j < 2^64 := by unfold j;unfold Fits at *;omega
    have pos : (addr j).toNat = j := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt lim)
    have both : Within (low e) 176 (addr j) ∧ Within (digest a k) 32 (addr j) := by
      unfold Within;rw [pos];unfold j;unfold Apart at no;omega
    exact (ha.2.stackApart _ (localByte ha (i := 0) (n := 176) (by decide) both.1)).2.2 (.inl (range _ both.2))
  refine ⟨fit,?_,?_,fun q z => .inr ⟨range _ z,?_⟩⟩
  · have := l.entry.workAlign;unfold digest;omega
  · unfold Apart at *;unfold buf;omega
  · unfold digest Within at *;omega

def back (n : Nat) := if n = 33 then 244 else 304
def linkEvent (e : Env) (i : Nat) : Event := ⟨start e + addr i,addr (low e),[],some e.base⟩
def setupEvents (e : Env) (i : Nat) :=
  [quiet e i,quiet e (i+4),quiet e (i+8),linkEvent e (i+12)]

structure Call (e : Env) (a : Args) (n p : Nat) (v : SailMachine) (s : CPU) : Prop where
  pc : s.pc = e.base
  sp : s.reg 2 = addr (low e)
  live : Live e a.preset v s
  first : s.reg 10 = addr (low e)
  count : s.reg 11 = addr (low e+72)
  out : s.reg 12 = addr p
  ra : s.reg 1 = start e + addr (back n)

end Lantern.Proofs.RISCV64.ShuffledPermutation

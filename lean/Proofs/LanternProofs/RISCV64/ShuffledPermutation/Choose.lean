import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Byte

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


open EthLib.Consensus.Shuffle
open Lantern.Reference.ShuffledIndex (candidate candidateValue candidateBound position positionBound bitLocation indexValue)
variable {x : Nat}


variable {seed : Seed}

def chooseLog (e : Env) (a : Args) (k x n p : Nat) (seed : Seed) (j : Nat) :=
  let pos := position x n p
  firstLoad e a k ++ flipEvents e (p+n-x) n ++ largerEvents e x (candidate x n p) ++
    byteEvents e a pos ++ pickEvents e (bitAt (bucketBits seed j (pos/256)) pos)

theorem choose (l : Layout m a n) (ha : admitted e m a) (h : Round e m a u s 320 n j)
    (hk : k < n) (ptr : s.reg 31 = addr (slot a k)) (pv : s.reg 23 = addr (pivot seed j n))
    (lt : x < n) (val : u64At s.mem (slot a k) = x)
    (dg : Digests a s.mem seed j (buckets n)) :
    ∃ v t, Round e m a v t 384 n j ∧ Segment e u s v t (chooseLog e a k x n (pivot seed j n) seed j) ∧
      t.reg 6 = addr (indexRound seed n j x) ∧ t.mem = s.mem ∧
      ∀ d, d = 5 ∨ d = 23 ∨ d = 31 → t.reg d = s.reg d := by
  let p := pivot seed j n
  have pl : p < n := Nat.mod_lt _ (by omega)
  obtain ⟨_,_,h1,p1,v1,f1,m1,r1⟩ := loadIndex l ha h hk ptr pv lt val
  obtain ⟨_,_,h2,p2,f2,m2,r2⟩ := flipStep h1 lt pl l.limit f1
  obtain ⟨_,_,h3,p3,pos,m3,r3⟩ := larger h2 lt l.limit ((r2 _ (by decide)).trans v1) f2
  have hp := positionBound (p := p) lt
  obtain ⟨_,_,h4,p4,bit,m4,r4⟩ := loadBit l ha h3 hp pos
  rw [m3,m2,m1,dg.get hp] at bit
  obtain ⟨_,_,h5,p5,y,m5,r5⟩ := selectIndex h4
    ((r4 _ (by decide) (by decide)).trans ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans v1)))
    ((r4 _ (by decide) (by decide)).trans ((r3 _ (by decide)).trans f2))
    (bitAt (bucketBits seed j (position x n p/256)) (position x n p)) (by rw [bit];exact matchBit _ _)
  refine ⟨_,_,h5,(((p1.join p2).join p3).join p4).join p5,y,by rw [m5,m4,m3,m2,m1],?_⟩
  intro d hd
  rcases hd with rfl|rfl|rfl <;> rw [r5 _ (by decide),r4 _ (by decide) (by decide),
    r3 _ (by decide),r2 _ (by decide),r1 _ (by decide)]

end Lantern.Proofs.RISCV64.ShuffledPermutation

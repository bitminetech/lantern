import LanternProofs.RISCV64.SeenAddBits.Advance

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenAddBits
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 130,quiet e 132]
  | i,n+1 => [quiet e 102,quiet e 104] ++
    (if i < span a then [quiet e 108,rb e 112 (a.bits + i)] else []) ++
    tailLog e m a i ++ loopLog e m a (i+1) n

theorem loop (he : Entry m a) (ha : admitted e m a) (len : i+n = 256)
    (b : Cursor e m a i (if i < 256 then 102 else 130) u s) :
    Runs e m a u s (loopLog e m a i n) := by
  induction n generalizing i s u with
  | zero =>
    have eq : i = 256 := by omega
    subst i
    exact exitRun he ha b
  | succ n ih =>
    have hi : i < 256 := by omega
    rw [ite_eq_left hi] at b
    obtain ⟨v,t,c,z,start⟩ := clear b
    obtain ⟨w,q,c,z,test⟩ := testByte he hi c z
    by_cases small : i < span a
    · simp only [small,↓reduceIte] at c;rw [loopLog];simp only [small,↓reduceIte]
      obtain ⟨_,_, c,v,fetch⟩ := fetchByte he ha small c
      obtain ⟨_,_,d,step⟩ := advance he ha hi c v
      have walk := ih (i := i+1) (by omega) d
      exact start.pre (test.pre (fetch _ (step _ (walk))))
    · simp only [small,↓reduceIte] at c;rw [loopLog];simp only [small,↓reduceIte]
      have v : (q.reg 28).setWidth 8 = payload m a i := by rw [z,payload,ite_eq_right small];rfl
      obtain ⟨_,_,d,step⟩ := advance he ha hi c v
      have walk := ih (i := i+1) (by omega) d
      exact start.pre (test.pre (step _ (walk)))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  introLog e a ++ (copyLog e m a ++ (spanLog e ++ loopLog e m a 0 256))

attribute [local irreducible] loopLog in
theorem execute (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.sail e.cpu (footprint e m a) := by
  obtain ⟨_,_, b,introPath⟩ := prepare he ha
  obtain ⟨_,_, c,v,headerPath⟩ := copyAll he ha b
  obtain ⟨_,_, d,spanPath⟩ := prepareSpan he c v
  have walk := loop he ha (i := 0) (n := 256) (by decide) d
  exact introPath _ (headerPath _ (spanPath _ (walk)))

end Lantern.Proofs.RISCV64.SeenAddBits

import LanternProofs.RISCV64.SeenSuperset.Bits

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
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
variable {ans : Nat} {xs : List Nat}

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (v : Nat) : Nat → List Nat → List Event
  | _,[] => [quiet e 10] ++ emptyLog e a
  | i,k::xs => [quiet e 10] ++ (compareLog e m a i ++
      ((if Matches m a i then spanLog e a ++ byteLog e m a i (if xs = [] then v else 0) 0 k else []) ++
      (if xs = [] ∧ v = 1 then foundLog e a else advanceLog e ++ loopLog e m a v (i+1) xs)))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) (xs : List Nat) (v : Nat) :=
  introLog e a ++ loopLog e m a v 0 xs

theorem tailZero (h : Scan m a i xs ans) : (if xs = [] then ans else 0) = 0 ∧ ¬(xs = [] ∧ ans = 1) := by
  cases h <;> simp

attribute [local irreducible] u64At readLE same Matches ref in
theorem loop (he : Entry m a) (ha : admitted e m a)
    (p : Scan m a i xs ans) (eq : ref m a = ans) (b : Row e a m i 10 u s) :
    Runs e m a u s (loopLog e m a ans i xs) := by
  induction p generalizing u s with
  | done =>
    obtain ⟨wr,r,hr,f⟩ := test he (Nat.le_refl _) b
    simp only [↓reduceIte] at hr
    exact f.pre (emptyRun he ha hr eq)
  | skip hi hm next ih =>
    obtain ⟨wr,r,hr,f⟩ := test he (Nat.le_of_lt hi) b
    simp only [Nat.ne_of_lt hi,↓reduceIte] at hr
    obtain ⟨wt,t,ht,g⟩ := compareRun he ha hi hr
    simp only [hm,↓reduceIte] at ht
    obtain ⟨wz,z,hz,l⟩ := advance hi ht
    have endRun := ih eq hz
    simp only [loopLog,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    exact f.pre (g _ (l _ (endRun)))
  | fail hi hm chk next ih =>
    obtain ⟨wr,r,hr,f⟩ := test he (Nat.le_of_lt hi) b
    simp only [Nat.ne_of_lt hi,↓reduceIte] at hr
    obtain ⟨wt,t,ht,g⟩ := compareRun he ha hi hr
    simp only [hm,↓reduceIte] at ht
    obtain ⟨wq,q,hq,d⟩ := prepareSpan he ha hi hm ht
    obtain ⟨wy,y,hy,c⟩ := testBits he ha hi hm chk hq
    obtain ⟨wz,z,hz,l⟩ := advance hi hy
    have endRun := ih eq hz
    simp only [loopLog,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    exact f.pre (g _ (d _ (c _ (l _ (endRun)))))
  | hit hi hm chk =>
    obtain ⟨wr,r,hr,f⟩ := test he (Nat.le_of_lt hi) b
    simp only [Nat.ne_of_lt hi,↓reduceIte] at hr
    obtain ⟨wt,t,ht,g⟩ := compareRun he ha hi hr
    simp only [hm,↓reduceIte] at ht
    obtain ⟨wq,q,hq,d⟩ := prepareSpan he ha hi hm ht
    obtain ⟨wy,y,hy,c⟩ := testBits he ha hi hm chk hq
    have endRun := foundRun he ha hy eq
    simp only [loopLog,hm,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    exact f.pre (g _ (d _ (c _ (endRun))))

theorem execution (he : Entry m a) (ha : admitted e m a) (p : Scan m a 0 xs ans) :
    Runs e m a e.sail e.cpu (footprint e m a xs ans) := by
  obtain ⟨wr,r,hr,g⟩ := prepare he ha
  exact g _ (loop he ha p (p.result he) hr)

end Lantern.Proofs.RISCV64.SeenSuperset

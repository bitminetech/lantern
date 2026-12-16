import LanternProofs.RISCV64.SeenSuperset.Exit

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

def byteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i v : Nat) : Nat → Nat → List Event
  | j,0 => [quiet e 122] ++ (if v = 1 then [] else checkLog e m a i j)
  | j,k+1 => [quiet e 122] ++ checkLog e m a i j ++ [quiet e 154,quiet e 156] ++ byteLog e m a i v (j+1) k

theorem testBits (he : Entry m a) (ha : admitted e m a) (hi : i < count m a) (hm : Matches m a i)
    (p : Check m a i j k ans) (b : ByteRow e a m i j 122 u s) :
    ∃ w t, Row e a m i (if ans = 1 then 174 else 158) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (byteLog e m a i ans j k ++ l) := by
  induction p generalizing u s with
  | done =>
    obtain ⟨wr,r,hr,f⟩ := testByte he hi hm (Nat.le_refl _) b
    simp only [Nat.lt_irrefl,↓reduceIte] at hr
    exact ⟨wr,r,hr.toRow,fun _ run => f.pre run⟩
  | fail hj hz =>
    obtain ⟨wr,r,hr,f⟩ := testByte he hi hm (Nat.le_of_lt hj) b
    simp only [hj,↓reduceIte] at hr
    obtain ⟨wt,t,ht,g⟩ := checkByte he ha hi hm hj hr
    simp only [hz,↓reduceIte] at ht
    exact ⟨wt,t,ht.toRow,fun _ walk => f.pre (g _ walk)⟩
  | @more j k v hj hz _ ih =>
    obtain ⟨wr,r,hr,f⟩ := testByte he hi hm (Nat.le_of_lt hj) b
    simp only [hj,↓reduceIte] at hr
    obtain ⟨wt,t,ht,g⟩ := checkByte he ha hi hm hj hr
    simp only [hz,↓reduceIte] at ht
    obtain ⟨wq,q,hq,h⟩ := nextByte ht
    obtain ⟨wz,z,hb,d⟩ := ih hq
    refine ⟨wz,z,hb,?_⟩
    simp only [byteLog,List.append_assoc]
    intro _ walk
    exact f.pre (g _ (h _ (d _ (walk))))

end Lantern.Proofs.RISCV64.SeenSuperset

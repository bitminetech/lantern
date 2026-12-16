import LanternProofs.ARM64.SeenSuperset.Exit

namespace Lantern.ARM64.SeenSuperset

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenSuperset
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}

variable {ans : Nat} {xs : List Nat}

def byteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i v : Nat) : Nat → Nat → List Event
  | j,0 => [quiet e 40,quiet e 41] ++ (if v = 1 then [] else checkLog e m a i j)
  | j,k+1 => [quiet e 40,quiet e 41] ++ checkLog e m a i j ++ [quiet e 47,quiet e 48] ++ byteLog e m a i v (j+1) k

theorem testBits (he : Entry m a) (ha : admitted e m a) (hi : i < count m a) (hm : Matches m a i)
    (p : Check m a i j k ans) (b : ByteRow e m a i j s 40) :
    ∃ t, Row e m a i t (if ans = 1 then 55 else 49) ∧
      Path e s t (byteLog e m a i ans j k) := by
  induction p generalizing s with
  | done =>
    obtain ⟨r,hr,f⟩ := testByte he hi hm ha (Nat.le_refl _) b
    simp only [Nat.lt_irrefl,↓reduceIte] at hr
    exact ⟨r,hr.toRow,f⟩
  | fail hj hz =>
    obtain ⟨r,hr,f⟩ := testByte he hi hm ha (Nat.le_of_lt hj) b
    simp only [hj,↓reduceIte] at hr
    obtain ⟨t,ht,_,_,g⟩ := checkByte he ha hi hm hj hr
    simp only [hz,↓reduceIte] at ht
    exact ⟨t,ht,fun _ _ walk => f _ _ (g _ _ walk)⟩
  | @more j k v hj hz _ ih =>
    obtain ⟨r,hr,f⟩ := testByte he hi hm ha (Nat.le_of_lt hj) b
    simp only [hj,↓reduceIte] at hr
    obtain ⟨t,ht,lim,num,g⟩ := checkByte he ha hi hm hj hr
    simp only [hz,↓reduceIte] at ht
    obtain ⟨q,hq,h⟩ := nextByte ha ht lim num
    obtain ⟨z,hb,d⟩ := ih hq
    refine ⟨z,hb,?_⟩
    simp only [byteLog,List.append_assoc]
    intro _ _ walk
    exact f _ _ (g _ _ (h _ _ (d _ _ (walk))))

end Lantern.ARM64.SeenSuperset

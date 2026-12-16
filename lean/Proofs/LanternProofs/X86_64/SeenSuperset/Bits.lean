import LanternProofs.X86_64.SeenSuperset.Exit

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
variable {ans : Nat} {xs : List Nat}

def byteData (m : Memory) (a : Args) (i v : Nat) : Nat → Nat → List DataAccess
  | j,0 => if v = 1 then [] else checkData m a i j
  | j,k+1 => checkData m a i j ++ byteData m a i v (j+1) k

def byteLog (e : Env) (m : Memory) (a : Args) (i v : Nat) : Nat → Nat → Log
  | _j,0 => testLog e ++ (if v = 1 then [] else checkLog e)
  | j,k+1 => testLog e ++ checkLog e ++ nextLog e ++ byteLog e m a i v (j+1) k

theorem testBits (he : Entry m a) (ha : admitted e m a) (hi : i < count m a) (hm : Matches m a i)
    (p : Check m a i j k ans) (b : ByteRow e a m i j s 112) :
    ∃ t, Row e a m i t (if ans = 1 then 161 else 136) ∧
      Path e m a s t (byteLog e m a i ans j k) (byteData m a i ans j k) := by
  induction p generalizing s with
  | done =>
    obtain ⟨r,hr,f⟩ := testByte he ha hi hm (Nat.le_refl _) b
    simp only [Nat.lt_irrefl,↓reduceIte] at hr
    exact ⟨r,hr.toRow,f⟩
  | fail hj hz =>
    obtain ⟨r,hr,f⟩ := testByte he ha hi hm (Nat.le_of_lt hj) b
    simp only [hj,↓reduceIte] at hr
    obtain ⟨t,ht,g⟩ := checkByte ha hr
    simp only [hz,↓reduceIte] at ht
    exact ⟨t,ht.toRow,fun _ _ walk => f _ _ (g _ _ walk)⟩
  | @more j k v hj hz _ ih =>
    obtain ⟨r,hr,f⟩ := testByte he ha hi hm (Nat.le_of_lt hj) b
    simp only [hj,↓reduceIte] at hr
    obtain ⟨t,ht,g⟩ := checkByte ha hr
    simp only [hz,↓reduceIte] at ht
    obtain ⟨q,hq,h⟩ := nextByte ha ht
    obtain ⟨z,hb,d⟩ := ih hq
    refine ⟨z,hb,?_⟩
    simp only [byteLog,byteData,List.append_assoc]
    intro _ _ walk
    exact f _ _ (g _ _ (h _ _ (d _ _ (walk))))

end Lantern.X86_64.SeenSuperset

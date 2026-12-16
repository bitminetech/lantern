import LanternProofs.X86_64.SeenSuperset.Bits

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

def loopLog (e : Env) (m : Memory) (a : Args) (v : Nat) : Nat → List Nat → Log
  | _,[] => [(e.base+addr 11,op11),(e.base+addr 14,op14)] ++ emptyLog e
  | i,k::xs => [(e.base+addr 11,op11),(e.base+addr 14,op14)] ++ (compareLog e m a i ++
      ((if Matches m a i then spanLog e ++ byteLog e m a i (if xs = [] then v else 0) 0 k else []) ++
      (if xs = [] ∧ v = 1 then foundLog e else advanceLog e ++ loopLog e m a v (i+1) xs)))

def footprint (e : Env) (m : Memory) (a : Args) (xs : List Nat) (v : Nat) :=
  introLog e ++ loopLog e m a v 0 xs

theorem tailZero (h : Scan m a i xs ans) : (if xs = [] then ans else 0) = 0 ∧ ¬(xs = [] ∧ ans = 1) := by
  cases h <;> simp

def loopData (e : Env) (m : Memory) (a : Args) (v : Nat) : Nat → List Nat → List DataAccess
  | _,[] => publishData e a
  | i,k::xs => compareData m a i ++
      ((if Matches m a i then spanData a ++ byteData m a i (if xs = [] then v else 0) 0 k else []) ++
      (if xs = [] ∧ v = 1 then publishData e a else loopData e m a v (i+1) xs))

def footprintData (e : Env) (m : Memory) (a : Args) (xs : List Nat) (v : Nat) :=
  introData a ++ loopData e m a v 0 xs

attribute [local irreducible] u64At readLE same Matches ref in
theorem loop (he : Entry m a) (ha : admitted e m a)
    (p : Scan m a i xs ans) (eq : ref m a = ans) (b : Row e a m i s 11) :
    Runs e m a s (loopLog e m a ans i xs) (loopData e m a ans i xs) := by
  induction p generalizing s with
  | done =>
    obtain ⟨r,hr,f⟩ := test he ha (Nat.le_refl _) b
    simp only [↓reduceIte] at hr
    exact f _ _ (emptyRun he ha hr eq)
  | skip hi hm next ih =>
    obtain ⟨r,hr,f⟩ := test he ha (Nat.le_of_lt hi) b
    simp only [Nat.ne_of_lt hi,↓reduceIte] at hr
    obtain ⟨t,ht,g⟩ := compareRun he ha hi hr
    simp only [hm,↓reduceIte] at ht
    obtain ⟨z,hz,l⟩ := advance ha hi ht
    have endRun := ih eq hz
    simp only [loopLog,loopData,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    exact f _ _ (g _ _ (l _ _ (endRun)))
  | fail hi hm chk next ih =>
    obtain ⟨r,hr,f⟩ := test he ha (Nat.le_of_lt hi) b
    simp only [Nat.ne_of_lt hi,↓reduceIte] at hr
    obtain ⟨t,ht,g⟩ := compareRun he ha hi hr
    simp only [hm,↓reduceIte] at ht
    obtain ⟨q,hq,d⟩ := prepareSpan he ha hi hm ht
    obtain ⟨y,hy,c⟩ := testBits he ha hi hm chk hq
    obtain ⟨z,hz,l⟩ := advance ha hi hy
    have endRun := ih eq hz
    simp only [loopLog,loopData,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    exact f _ _ (g _ _ (d _ _ (c _ _ (l _ _ (endRun)))))
  | hit hi hm chk =>
    obtain ⟨r,hr,f⟩ := test he ha (Nat.le_of_lt hi) b
    simp only [Nat.ne_of_lt hi,↓reduceIte] at hr
    obtain ⟨t,ht,g⟩ := compareRun he ha hi hr
    simp only [hm,↓reduceIte] at ht
    obtain ⟨q,hq,d⟩ := prepareSpan he ha hi hm ht
    obtain ⟨y,hy,c⟩ := testBits he ha hi hm chk hq
    have endRun := foundRun he ha hy eq
    simp only [loopLog,loopData,hm,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    exact f _ _ (g _ _ (d _ _ (c _ _ (endRun))))

theorem execution (he : Entry m a) (ha : admitted e m a) (p : Scan m a 0 xs ans) :
    Runs e m a e.cpu (footprint e m a xs ans) (footprintData e m a xs ans) := by
  obtain ⟨r,hr,g⟩ := prepare he ha
  exact g _ _ (loop he ha p (p.result he) hr)

end Lantern.X86_64.SeenSuperset

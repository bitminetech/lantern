import LanternProofs.ARM64.SeenSuperset.Bits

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

theorem Path.pre {u : State} {l r : List Event} (p : Path e s u l) (run : Runs e m a u r) :
    Runs e m a s (l ++ r) := by
  obtain ⟨f,w,ret,ok⟩ := run
  exact ⟨f,p _ _ w,ret,ok⟩

theorem fragPre {u : State} {ev : Event} {r : List Event}
    (p : Fragment e s u ev) (run : Runs e m a u r) : Runs e m a s (ev::r) := by
  obtain ⟨f,w,ret,ok⟩ := run
  exact ⟨f,p _ _ w,ret,ok⟩

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (v : Nat) : Nat → List Nat → List Event
  | _,[] => [quiet e 3] ++ emptyLog e a
  | i,k::xs => [quiet e 3] ++ (compareLog e m a i ++
      ((if Matches m a i then spanLog e a ++ byteLog e m a i (if xs = [] then v else 0) 0 k else []) ++
      (if xs = [] ∧ v = 1 then foundLog e a else advanceLog e ++ loopLog e m a v (i+1) xs)))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) (xs : List Nat) (v : Nat) :=
  introLog e a ++ loopLog e m a v 0 xs

theorem tailZero (h : Scan m a i xs ans) : (if xs = [] then ans else 0) = 0 ∧ ¬(xs = [] ∧ ans = 1) := by
  cases h <;> simp

attribute [local irreducible] u64At readLE same Matches ref in
theorem loop (he : Entry m a) (ha : admitted e m a)
    (p : Scan m a i xs ans) (eq : ref m a = ans) (b : Row e m a i s 3) :
    Runs e m a s (loopLog e m a ans i xs) := by
  induction p generalizing s with
  | done =>
    obtain ⟨r,hr,f⟩ := test he ha (Nat.le_refl _) b
    simp only [↓reduceIte] at hr
    exact fragPre f (emptyRun he ha hr eq)
  | skip hi hm next ih =>
    obtain ⟨r,hr,f⟩ := test he ha (Nat.le_of_lt hi) b
    simp only [Nat.ne_of_lt hi,↓reduceIte] at hr
    obtain ⟨t,ht,g⟩ := compareRun he ha hi hr
    simp only [hm,↓reduceIte] at ht
    obtain ⟨z,hz,l⟩ := advance ha hi ht
    have endRun := ih eq hz
    simp only [loopLog,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    exact fragPre f (g.pre (l.pre (endRun)))
  | fail hi hm chk next ih =>
    obtain ⟨r,hr,f⟩ := test he ha (Nat.le_of_lt hi) b
    simp only [Nat.ne_of_lt hi,↓reduceIte] at hr
    obtain ⟨t,ht,g⟩ := compareRun he ha hi hr
    simp only [hm,↓reduceIte] at ht
    obtain ⟨q,hq,d⟩ := prepareSpan he ha hi hm ht
    obtain ⟨y,hy,c⟩ := testBits he ha hi hm chk hq
    obtain ⟨z,hz,l⟩ := advance ha hi hy
    have endRun := ih eq hz
    simp only [loopLog,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    exact fragPre f (g.pre (d.pre (c.pre (l.pre (endRun)))))
  | hit hi hm chk =>
    obtain ⟨r,hr,f⟩ := test he ha (Nat.le_of_lt hi) b
    simp only [Nat.ne_of_lt hi,↓reduceIte] at hr
    obtain ⟨t,ht,g⟩ := compareRun he ha hi hr
    simp only [hm,↓reduceIte] at ht
    obtain ⟨q,hq,d⟩ := prepareSpan he ha hi hm ht
    obtain ⟨y,hy,c⟩ := testBits he ha hi hm chk hq
    have endRun := foundRun he ha hy eq
    simp only [loopLog,hm,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    exact fragPre f (g.pre (d.pre (c.pre (endRun))))

theorem execution (he : Entry m a) (ha : admitted e m a) (p : Scan m a 0 xs ans) :
    Runs e m a e.state (footprint e m a xs ans) := by
  obtain ⟨r,hr,g⟩ := prepare he ha
  exact g.pre (loop he ha p (p.result he) hr)

end Lantern.ARM64.SeenSuperset

import LanternProofs.ARM64.SeenFindKey.Exit

namespace Lantern.ARM64.SeenFindKey

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenProbe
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


def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Lantern.Reference.Address) :
    Nat → List Event
  | 0 => probeLog e m a h ++
      if pos m a h = 0 then emptyLog e a else compareLog e m a h ++ foundLog e a
  | n+1 => probeLog e m a h ++ (compareLog e m a h ++
      (advanceLog e ++ loopLog e m a (SeenProbe.next m a h) n))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) :=
  introLog e a ++ loopLog e m a (start m a) n

theorem Path.pre {u : State} {l r : List Event} (p : Path e s u l) (run : Runs e m a u r) :
    Runs e m a s (l ++ r) := by
  obtain ⟨f,w,ret,ok⟩ := run
  exact ⟨f,p _ _ w,ret,ok⟩

theorem loop (he : Entry .find m a) (ha : admitted e m a)
    {last : Lantern.Reference.Address} {ans : Nat} (p : Seek .find m a h n last ans)
    (eq : lookup m a = ans) (b : Row e m a h s 17) :
    Runs e m a s (loopLog e m a h n) := by
  induction p generalizing s with
  | @empty h z =>
    obtain ⟨_,H,_,f⟩ := probe he ha b
    simp only [loopLog,z,↓reduceIte] at H ⊢
    exact f.pre (emptyRun he ha H eq)
  | @found h _ hn hit =>
    obtain ⟨_,H,v,f⟩ := probe he ha b
    simp only [loopLog,hn,↓reduceIte] at H ⊢
    obtain ⟨_,J,g⟩ := compareRun he ha hn H v
    rw [ite_eq_left hit] at J
    exact f.pre (g.pre (foundRun he ha J eq))
  | @more h n t ans hn ne _ ih =>
    obtain ⟨_,H,v,f⟩ := probe he ha b
    rw [ite_eq_right hn] at H
    obtain ⟨_,J,g⟩ := compareRun he ha hn H v
    rw [ite_eq_right (ne rfl)] at J
    obtain ⟨_,K,d⟩ := advance (h := h) ha J
    exact f.pre (g.pre (d.pre (ih eq K)))

theorem execution (he : Entry .find m a) (ha : admitted e m a)
    {last : Lantern.Reference.Address} {ans : Nat} (p : Seek .find m a (start m a) n last ans) :
    Runs e m a e.state (footprint e m a n) := by
  obtain ⟨_,H,f⟩ := prepare he ha
  exact f.pre (loop he ha p (p.find he) H)

end Lantern.ARM64.SeenFindKey

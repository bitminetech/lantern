import LanternProofs.ARM64.SeenAddKey.Append

namespace Lantern.ARM64.SeenAddKey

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


theorem Path.pre {u : State} {l r : List Event} (p : Path e s u l) (run : Runs e m a u r) :
    Runs e m a s (l ++ r) := by
  obtain ⟨f,w,ret,ok⟩ := run
  exact ⟨f,p _ _ w,ret,ok⟩

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Lantern.Reference.Address) :
    Nat → List Event
  | 0 => probeLog e m a h ++ appendLog e m a h
  | n+1 => probeLog e m a h ++ (advanceLog e ++ loopLog e m a (SeenProbe.next m a h) n)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) :=
  introLog e a ++ loopLog e m a (start m a) n

theorem loop (he : Entry .add m a) (ha : admitted e m a)
    {last : Lantern.Reference.Address} {ans len : Nat} (p : Seek .add m a (start m a) len last ans)
    (tail : Seek .add m a h n last ans) (b : Row e m a h s 14) :
    Runs e m a s (loopLog e m a h n) := by
  induction tail generalizing s with
  | @empty h z =>
    obtain ⟨_,H,ptr,f⟩ := probe he ha b
    rw [ite_eq_left z] at H
    exact f.pre (appendRun he ha p H)
  | found bad => contradiction
  | @more h n last ans hn _ _ ih =>
    obtain ⟨_,H,_,f⟩ := probe he ha b
    rw [ite_eq_right hn] at H
    obtain ⟨_,K,d⟩ := advance (h := h) ha H
    exact f.pre (d.pre (ih p K))

theorem execution (he : Entry .add m a) (ha : admitted e m a)
    {last : Lantern.Reference.Address} {ans : Nat} (p : Seek .add m a (start m a) n last ans) :
    Runs e m a e.state (footprint e m a n) := by
  obtain ⟨_,H,f⟩ := prepare he ha
  exact f.pre (loop he ha p p H)

end Lantern.ARM64.SeenAddKey

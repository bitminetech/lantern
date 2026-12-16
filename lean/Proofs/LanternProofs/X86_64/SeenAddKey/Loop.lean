import LanternProofs.X86_64.SeenAddKey.Append

namespace Lantern.X86_64.SeenAddKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def advanceLog (e : Env) := [(e.base+addr 71,op71),(e.base+addr 74,op74)]

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Lantern.Reference.Address) :
    Nat → Log
  | 0 => probeLog e ++ appendLog e
  | n+1 => probeLog e ++ (advanceLog e ++ loopLog e m a (SeenProbe.next m a h) n)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) :=
  introLog e ++ loopLog e m a (start m a) n

def loopData (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Lantern.Reference.Address) :
    Nat → List DataAccess
  | 0 => probeData m a h ++ appendData e m a h
  | n+1 => probeData m a h ++ (loopData e m a (SeenProbe.next m a h) n)

def footprintData (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) :=
  introData a ++ loopData e m a (start m a) n

theorem loop (he : Entry .add m a) (ha : admitted e m a)
    {last : Lantern.Reference.Address} {ans len : Nat} (p : Seek .add m a (start m a) len last ans)
    (tail : Seek .add m a h n last ans) (b : Row e a m h s 60) :
    Runs e m a s (loopLog e m a h n) (loopData e m a h n) := by
  induction tail generalizing s with
  | @empty h z =>
    obtain ⟨_,H,ptr,f⟩ := probe he ha b
    rw [ite_eq_left z] at H
    exact f _ _ (appendRun he ha p H)
  | found bad => contradiction
  | @more h n last ans hn _ _ ih =>
    obtain ⟨_,H,_,f⟩ := probe he ha b
    rw [ite_eq_right hn] at H
    obtain ⟨_,K,d⟩ := advance (h := h) ha H
    exact f _ _ (d _ _ (ih p K))

theorem execution (he : Entry .add m a) (ha : admitted e m a)
    {last : Lantern.Reference.Address} {ans : Nat} (p : Seek .add m a (start m a) n last ans) :
    Runs e m a e.cpu (footprint e m a n) (footprintData e m a n) := by
  obtain ⟨_,H,f⟩ := prepare he ha
  exact f _ _ (loop he ha p p H)

end Lantern.X86_64.SeenAddKey

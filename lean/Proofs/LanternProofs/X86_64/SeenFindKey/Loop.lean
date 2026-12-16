import LanternProofs.X86_64.SeenFindKey.Exit

namespace Lantern.X86_64.SeenFindKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Lantern.Reference.Address) :
    Nat → Log
  | 0 => probeLog e ++
      if pos m a h = 0 then emptyLog e else compareLog e m a h ++ foundLog e
  | n+1 => probeLog e ++ (compareLog e m a h ++
      (advanceLog e ++ loopLog e m a (SeenProbe.next m a h) n))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) :=
  introLog e ++ loopLog e m a (start m a) n

def loopData (e : Env) (m : Memory) (a : Args) (h : Lantern.Reference.Address) : Nat → List DataAccess
  | 0 => probeData m a h ++
      if pos m a h = 0 then publishData e a else compareData m a h ++ publishData e a
  | n+1 => probeData m a h ++ (compareData m a h ++ loopData e m a (SeenProbe.next m a h) n)

def footprintData (e : Env) (m : Memory) (a : Args) (n : Nat) :=
  introData a ++ loopData e m a (start m a) n

theorem loop (he : Entry .find m a) (ha : admitted e m a)
    {last : Lantern.Reference.Address} {ans : Nat} (p : Seek .find m a h n last ans)
    (eq : lookup m a = ans) (b : Row e a m h s 60) :
    Runs e m a s (loopLog e m a h n) (loopData e m a h n) := by
  induction p generalizing s with
  | @empty h z =>
    obtain ⟨_,H,_,f⟩ := probe he ha b
    simp only [loopLog,loopData,z,↓reduceIte] at H ⊢
    exact f _ _ (emptyRun he ha H eq)
  | @found h _ hn hit =>
    obtain ⟨_,H,v,f⟩ := probe he ha b
    simp only [loopLog,loopData,hn,↓reduceIte] at H ⊢
    obtain ⟨_,J,g⟩ := compareRun he ha hn H v
    rw [ite_eq_left hit] at J
    exact f _ _ (g _ _ (foundRun he ha J eq))
  | @more h n t ans hn ne _ ih =>
    obtain ⟨_,H,v,f⟩ := probe he ha b
    rw [ite_eq_right hn] at H
    obtain ⟨_,J,g⟩ := compareRun he ha hn H v
    rw [ite_eq_right (ne rfl)] at J
    obtain ⟨_,K,d⟩ := advance (h := h) ha J
    exact f _ _ (g _ _ (d _ _ (ih eq K)))

theorem execution (he : Entry .find m a) (ha : admitted e m a)
    {last : Lantern.Reference.Address} {ans : Nat} (p : Seek .find m a (start m a) n last ans) :
    Runs e m a e.cpu (footprint e m a n) (footprintData e m a n) := by
  obtain ⟨_,H,f⟩ := prepare he ha
  exact f _ _ (loop he ha p (p.find he) H)

end Lantern.X86_64.SeenFindKey

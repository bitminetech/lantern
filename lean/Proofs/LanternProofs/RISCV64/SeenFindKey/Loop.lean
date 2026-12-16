import LanternProofs.RISCV64.SeenFindKey.Publish

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenFindKey

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenProbe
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

def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Lantern.Reference.Address) :
    Nat → List Event
  | 0 => probeLog e m a h ++
      if pos m a h = 0 then emptyLog e a else compareLog e m a h ++ foundLog e a
  | n+1 => probeLog e m a h ++ (compareLog e m a h ++
      (advanceLog e ++ loopLog e m a (SeenProbe.next m a h) n))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) :=
  introLog e a ++ loopLog e m a (start m a) n

theorem loop (he : Entry .find m a) (ha : admitted e m a)
    {last : Lantern.Reference.Address} {ans : Nat} (p : Seek .find m a h n last ans)
    (eq : lookup m a = ans) (b : Row e a m h 58 u s) :
    Runs e m a u s (loopLog e m a h n) := by
  induction p generalizing u s with
  | @empty h z =>
    obtain ⟨_, _,H,_,f⟩ := probe he ha b
    simp only [loopLog,z,↓reduceIte] at H ⊢
    exact f _ (emptyRun he ha H eq)
  | @found h _ hn hit =>
    obtain ⟨_, _,H,v,f⟩ := probe he ha b
    simp only [loopLog,hn,↓reduceIte] at H ⊢
    obtain ⟨_, _,J,g⟩ := compareRun he ha hn H v
    rw [ite_eq_left hit] at J
    exact f _ (g _ (foundRun he ha J eq))
  | @more h n t ans hn ne _ ih =>
    obtain ⟨_, _,H,v,f⟩ := probe he ha b
    rw [ite_eq_right hn] at H
    obtain ⟨_, _,J,g⟩ := compareRun he ha hn H v
    rw [ite_eq_right (ne rfl)] at J
    obtain ⟨_, _,K,d⟩ := advance (h := h) J
    exact f _ (g _ (d _ (ih eq K)))

theorem execution (he : Entry .find m a) (ha : admitted e m a)
    {last : Lantern.Reference.Address} {ans : Nat} (p : Seek .find m a (start m a) n last ans) :
    Runs e m a e.sail e.cpu (footprint e m a n) := by
  obtain ⟨_, _,H,f⟩ := prepare he ha
  exact f _ (loop he ha p (p.find he) H)

end Lantern.Proofs.RISCV64.SeenFindKey

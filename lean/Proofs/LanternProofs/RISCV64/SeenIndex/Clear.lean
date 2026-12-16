import LanternProofs.RISCV64.SeenIndex.Wipe

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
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

variable {l : Layout} {T : Index}

def clearLog (e : Env) (l : Layout) (i : Nat) : Nat → List Event
  | 0 => [quiet e 8]
  | n+1 => quiet e 8 :: (wipeLog e l i ++ clearLog e l (i+1) n)

theorem clearAll (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (sum : i+n = l.slots) (b : Clear e a l i u s 8)
    (c : Cleared m l s.mem 0 i) :
    ∃ v t, Clear e a l l.slots v t 26 ∧ Installed m l t.mem empty ∧
      Path e m a u s v t (clearLog e l i n) := by
  have hv : Valid l a := eq.symm ▸ he.valid
  induction n generalizing i u s with
  | zero =>
    rw [Nat.add_zero] at sum
    subst i
    obtain ⟨v,t,h,mem,p⟩ := test8 hv (Nat.le_refl _) b
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact ⟨v,t,h,by rw [mem];exact c.empty,fun _ run => p.pre run⟩
  | succ n ih =>
    have hi : i < l.slots := by omega
    obtain ⟨v,s',h,mem,p⟩ := test8 hv (Nat.le_of_lt hi) b
    rw [ite_eq_left hi] at h
    obtain ⟨w,s'',hv',cv,q⟩ := wipe he ha eq hi h (by rw [mem];exact c)
    obtain ⟨w2,t,b',c',z⟩ := ih (by omega) hv' cv
    refine ⟨_,_,b',c',?_⟩
    intro log run
    simp only [clearLog,List.cons_append,List.append_assoc]
    exact p.pre (q _ (z _ run))

end Lantern.Proofs.RISCV64.SeenIndex

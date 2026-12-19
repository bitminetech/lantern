import LanternProofs.RISCV64.AddValidatorToRegistry.Tail
import LanternProofs.RISCV64.AddValidatorToRegistry.Small
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.RISCV64.AddValidatorToRegistry.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.AddValidatorToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry hiding shift
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Profile}

theorem finish (ha : admitted e m a) (h : Ready e (profile a) i u s) (keep : Held e s)
    (last : i = 420) :
    ∃ f : Final, Walk u s f.sail f.cpu [quiet e i] ∧
      Returned e f ∧ SystemRegistersAgree u f.sail ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  have link : s.reg 1 = e.cpu.reg 1 := keep 1 (by simp) (by decide)
  have al : (s.reg 1).toNat % 2 = 0 := by rw [link];exact ha.2.raEven
  have rt : Retired u s return32 := StateCopySize.retireEnd _ _ h.agree h.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have dec : Dec32 (profile a) u i return32 := by
    subst i;exact decode420 _ _ h.board
  have step := step32 h.agree h.board h.code i (by omega) (by omega) h.pc _
    (by subst i;generalize profile a = pr;cases pr <;> decide) dec ret
  have run : Walk u s fin (effect s return32) [quiet e i] := by
    have obs : quiet e i = event s return32 := (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last rfl step rfl ag
  refine ⟨⟨fin,effect s return32⟩,run,⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,sys,rfl,rfl⟩
  intro j hj
  change s.reg _ = _
  by_cases hh : j = 2
  · subst j;exact h.sp
  exact keep j (List.mem_cons_of_mem 1 hj) hh


def Complete (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) (l : List Event) :=
  ∃ f : Final, Walk u s f.sail f.cpu l ∧ Returned e f ∧ SystemRegistersAgree u f.sail ∧
    result m a (f.cpu.reg 10).toNat f.cpu.mem

theorem prepend {l r : List Event} (p : Segment e u s v t l) (q : Complete e m a v t r) :
    Complete e m a u s (l++r) := by
  obtain ⟨f,w,o,sys,z⟩ := q
  exact ⟨f,p.1 w,o,p.2.trans sys,z⟩

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

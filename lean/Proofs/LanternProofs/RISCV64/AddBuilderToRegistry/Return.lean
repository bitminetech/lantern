import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Safe

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

theorem finish (ha : admitted e m a) (h : Ready e a.preset i u s) (keep : Held e s)
    (last : i = 360 ∨ i = 368) :
    ∃ f : Final, Walk u s f.sail f.cpu [quiet e i] ∧
      (Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1) ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  have link : s.reg 1 = e.cpu.reg 1 := keep 1 (by simp) (by decide)
  have al : (s.reg 1).toNat % 2 = 0 := by rw [link];exact ha.2.raEven
  have rt : Retired u s return32 := StateCopySize.retireEnd _ _ h.agree h.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have dec : Dec32 a.preset u i return32 := by
    rcases last with rfl|rfl
    · exact decode360 _ _ h.board
    · exact decode368 _ _ h.board
  have step := step32 h.agree h.board h.code i (by omega) (by omega) h.pc _
    (by rcases last with rfl|rfl <;> generalize a.preset = pr <;> cases pr <;> decide) dec ret
  have run : Walk u s fin (effect s return32) [quiet e i] := by
    have obs : quiet e i = event s return32 := (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last step rfl sys ag
  refine ⟨⟨fin,effect s return32⟩,run,⟨⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,link⟩,rfl,rfl⟩
  intro j hj
  change s.reg _ = _
  by_cases hh : j = 2
  · subst j;exact h.sp
  exact keep j (List.mem_cons_of_mem 1 hj) hh

theorem lastAt (m : Reference.Memory) (a : Args) :
    returnAt m a = 360 ∨ returnAt m a = 368 := by
  unfold returnAt;split <;> simp

def trace (e : Env) (m : Reference.Memory) (a : Args) :=
  routeLog e m a ++ [quiet e (returnAt m a)]
theorem length (e : Env) (m : Reference.Memory) (a : Args) : (trace e m a).length ≤ 112+12*a.count := by
  have h := limit e m a 0 a.count
  simp only [trace,routeLog,initLog,List.length_append,List.length_cons,List.length_nil]
  omega

theorem safe (ha : admitted e m a) (he : Entry m a) : Safe e a (trace e m a) := by
  refine (safeRoute ha he).join ?_
  apply localSafe ha <;> simp [quiet,row,atSP,calls]



end Lantern.Proofs.RISCV64.AddBuilderToRegistry

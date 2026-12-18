import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Guard
import LanternProofs.RISCV64.ShuffledPermutation.PopBad
import LanternProofs.RISCV64.ShuffledPermutation.PopShort
import LanternProofs.RISCV64.ShuffledPermutation.PopOK

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

def Completed (e : Env) (m : Reference.Memory) (a : Args) (f : Final) :=
  Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ result m a (f.cpu.reg 10).toNat f.cpu.mem ∧
    ∀ q, ¬Writable a q → ¬stack e q → f.cpu.mem q = m q


def Frame (e : Env) (a : Args) (m b : Reference.Memory) :=
  ∀ q, ¬Writable a q → ¬stack e q → b q = m q

structure Output (e : Env) (m : Reference.Memory) (a : Args) (s : CPU) (n : Nat) : Prop where
  saved : Saved e s.mem
  frame : Frame e a m s.mem
  held : Held e s
  heads : Headers a s.mem n

def doneEvents (e : Env) := [quiet e 408] ++ popOK e

theorem complete {s408 : CPU} (l : Layout m a n) (ha : admitted e m a) (h408 : Ready e a.preset 408 u s408)
    (h : Output e m a s408 n) (arr : Table a s408.mem (seedAt m a.seed) n (rounds a.preset) 0) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s408 f.sail f.cpu (doneEvents e) ∧
      Completed e m a f := by
  obtain ⟨u412,s412,h412,w408,z408⟩ := writeReg h408 (by decide) (by decide) (addi 10 0 0) (by cases a.preset <;> decide) (decode408 a.preset _ h408.board)
    (lantern_store_size.retireAddi _ _ h408.agree h408.board 10 0 0) rfl 10 (by decide) (s408.reg 0) (by change cpuPut (cpuAdvance s408 4) 10 (s408.reg 0 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h408.pc,h408.sp,rfl,rfl⟩)

  obtain ⟨f,w,ret,ra,mem,status⟩ := finishOK ha h412 (h.held.put z408 (by decide)) (z408.mem.symm ▸ h.saved)
  refine ⟨_,w408.1 w,ret,ra,?_,?_⟩
  · rw [status,z408.value,mem,z408.mem];exact success l h.heads arr
  · rw [mem,z408.mem];exact h.frame

def rejectBadEvents (e : Env) := [quiet e 464] ++ popBad e

theorem rejectBad (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 464 k)
    (bad : ¬total m a ≤ 2^40) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (rejectBadEvents e) ∧
      Completed e m a f := by
  let s464 := s
  have h464 : Ready e a.preset 464 u s464 := h.toReady
  obtain ⟨u468,s468,h468,w464,z464⟩ := writeReg h464 (by decide) (by decide) (addi 10 0 5) (by cases a.preset <;> decide) (decode464 a.preset _ h464.board)
    (lantern_store_size.retireAddi _ _ h464.agree h464.board 10 0 5) rfl 10 (by decide) ((5#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h464.pc,h464.sp,rfl,rfl⟩)
  obtain ⟨f,w,ret,ra,mem,status⟩ := finishBad ha h468 (h.held.put z464 (by decide)) (z464.mem.symm ▸ h.saved)
  have eq := mem.trans z464.mem
  refine ⟨_,w464.1 w,ret,ra,?_,fun q _ ns => by rw [eq,h.original q ns]⟩
  rw [status,z464.value,eq]
  exact failure he (fun q hw => h.original q (fun sk => (ha.2.stackApart q sk).2.2 hw)) (.inl ⟨rfl,bad⟩)

def rejectShortEvents (e : Env) := [quiet e 520] ++ popShort e

theorem rejectShort (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 520 k)
    (bad : total m a ≤ 2^40 ∧ ¬Enough a (total m a)) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (rejectShortEvents e) ∧
      Completed e m a f := by
  let s520 := s
  have h520 : Ready e a.preset 520 u s520 := h.toReady
  obtain ⟨u524,s524,h524,w520,z520⟩ := writeReg h520 (by decide) (by decide) (addi 10 0 1) (by cases a.preset <;> decide) (decode520 a.preset _ h520.board)
    (lantern_store_size.retireAddi _ _ h520.agree h520.board 10 0 1) rfl 10 (by decide) ((1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h520.pc,h520.sp,rfl,rfl⟩)
  obtain ⟨f,w,ret,ra,mem,status⟩ := finishShort ha h524 (h.held.put z520 (by decide)) (z520.mem.symm ▸ h.saved)
  have eq := mem.trans z520.mem
  refine ⟨_,w520.1 w,ret,ra,?_,fun q _ ns => by rw [eq,h.original q ns]⟩
  rw [status,z520.value,eq]
  exact failure he (fun q hw => h.original q (fun sk => (ha.2.stackApart q sk).2.2 hw)) (.inr ⟨rfl,bad⟩)

end Lantern.Proofs.RISCV64.ShuffledPermutation

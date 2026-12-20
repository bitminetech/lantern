import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.PrepareOps


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

structure Anchor (e : Setup) (a : Args) (s : CPU) : Prop where
  sp : s.reg 2 = addr (frame e)
  state : s.reg 9 = addr a.state
  ep : s.reg 18 = addr a.epoch
  cache : s.reg 22 = addr a.cache
  out : s.reg 20 = addr a.out
  k3 : s.reg 3 = e.cpu.reg 3
  k4 : s.reg 4 = e.cpu.reg 4
  k8 : s.reg 8 = e.cpu.reg 8
  k27 : s.reg 27 = e.cpu.reg 27

theorem Anchor.next (h : Anchor e a s) (r : Preserved e s t) : Anchor e a t :=
  ⟨(r 2 (by decide)).trans h.sp,
    (r 9 (by decide)).trans h.state,
    (r 18 (by decide)).trans h.ep,
    (r 22 (by decide)).trans h.cache,
    (r 20 (by decide)).trans h.out,
    (r 3 (by decide)).trans h.k3,
    (r 4 (by decide)).trans h.k4,
    (r 8 (by decide)).trans h.k8,
    (r 27 (by decide)).trans h.k27⟩

theorem Saved.trans {b₀ : CPU} (h : Saved e s t) (k : Saved e t b₀) : Saved e s b₀ :=
  fun j hj => (k j hj).trans (h j hj)

theorem Saved.refl (e : Setup) (s : CPU) : Saved e s s := fun _ _ => rfl

theorem prod8 (x : Nat) : addr x <<< (3 : Nat) = addr (8*x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_mul_mod,
    Nat.mul_comm 8]

theorem strideResult (a : Args) : addr a.capacity * 8 + 152 = addr (stride a) := by
  unfold stride
  rw [Nat.mul_comm 8,Nat.add_comm 152,addr,addr,BitVec.ofNat_add,BitVec.ofNat_mul];rfl

theorem strideShift (a : Args) : (addr a.capacity <<< (3 : Nat)) + 152 = addr (stride a) := by
  rw [prod8,← show addr 152 = 152 from rfl,← BitVec.ofNat_add]
  unfold stride
  apply congrArg addr;omega


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

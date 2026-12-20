import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.StackOps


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

open StateCopySize (advanceAt)
def entryEvent (e : Setup) : Event := ⟨start e,addr (top e),[],none⟩

theorem allocate (ha : Admitted e m a) :
    ∃ v t, Ready e 2 v t ∧ Segment e e.sail e.cpu v t [entryEvent e] ∧
      Snapshot e m t.mem 0 0 ∧ t.reg 2 = addr (frame e) ∧ ∀ k, k ≠ 2 → t.reg k = e.cpu.reg k := by
  have h := Ready.initial ha
  have pc : e.cpu.pc = start e := by rw [h.pc];simp [addr]
  have sp : e.cpu.reg 2 = addr (top e) := by unfold top addr;rw [BitVec.ofNat_toNat];rfl
  have act : cpuStep e.cpu i0 = cpuPut (cpuAdvance e.cpu 2) 2 (addr (frame e)) := by
    change cpuPut (cpuAdvance e.cpu 2) 2 (e.cpu.reg 2 + (43#6 +++ 0#4).signExtend 64) = _
    rw [returnTop ha,addr,addr,BitVec.ofNat_add]
    apply congrArg (cpuPut _ _)
    rw [show (43#6 +++ 0#4).signExtend 64 = -336#64 by decide];bv_omega
  obtain ⟨v,t,ht,l,r⟩ := write16 ha h (by decide) (by cases e.pr <;> decide) (by cases e.pr <;> decide)
    i0 (by cases e.pr <;> simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode0 _ _ _ h.board) (retire0 h) rfl 2 (by decide) _ act
    (y := entryEvent e) (Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩)
  refine ⟨_,_,ht,l,⟨?_,fun j _ hj => False.elim (Nat.not_lt_zero j hj)⟩,r.value,r.other⟩
  rw [r.mem];exact fun p _ => ha.entry.memory p

theorem saveSlot (ha : Admitted e m a) (h : Ready e i u s) (sp : s.reg 2 = addr (frame e))
    (snap : Snapshot e m s.mem 0 j) (lt : j < 11)
    (even : i % 2 = 0) (lim : i+2 ≤ length e.pr) (room : i+4 ≤ fetchExtent e.pr ∨ i%4 = 2)
    (imm : BitVec 6) (g : Reg) (off : (imm +++ 0#3).zeroExtend 64 = addr (240+8*j))
    (val : s.reg g = savedWord e j)
    (wide : isRVC (half e.pr (deltas e.layout e.pr) i) = true)
    (dec : Dec16 e.pr (deltas e.layout e.pr) u i (.Make_instruction_C (.C_SDSP (imm,.Regidx g)))) :
    ∃ v t, Ready e (i+2) v t ∧ Segment e u s v t [rwEvent e i true (slot e j) 8] ∧
      Snapshot e m t.mem 0 (j+1) ∧ ∀ k, t.reg k = s.reg k := by
  have fit := slotFit ha lt
  have ptr : s.reg 2 + (imm +++ 0#3).zeroExtend 64 = addr (slot e j) := by
    rw [sp,off,← BitVec.ofNat_add];unfold slot addr;rw [Nat.add_assoc]
  obtain ⟨win,al,_⟩ := span fit (framePerm ha (by unfold slot;omega) (by unfold slot;omega))
    (by decide) (by have := frameAligned ha;unfold slot;omega) ptr
  let b := store64Mem s.mem (addr (slot e j)) (s.reg g)
  have w : Stored s.mem b (slot e j) 8 (savedWord e j).toNat :=
    ⟨(u64At_store64Mem _ _ _ fit).trans (congrArg BitVec.toNat val),store64Mem_outside _ _ _ fit⟩
  have eq : cpuStep s (.Make_instruction_C (.C_SDSP (imm,.Regidx g))) =
      {cpuAdvance s 2 with mem := b} := by
    change {cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2 + (imm +++ 0#3).zeroExtend 64) (s.reg g)} = _
    rw [ptr]
  obtain ⟨v,l,z⟩ := execute16 ha h even lim room _ wide dec (retire_sdsp h imm g win al) rfl eq
    (storeCode ha h w (frameSafe ha (by unfold slot;omega) (by unfold slot;omega))) _
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩)
  exact ⟨_,_,⟨l,advanceAt h.pc 2⟩,z,snap.add ha w lt,fun _ => rfl⟩


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

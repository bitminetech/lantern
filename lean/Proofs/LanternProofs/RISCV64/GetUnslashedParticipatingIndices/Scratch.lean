import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)

def scratchLog (e : Env) (a : Args) : List Event := [
    quiet e 32,
    quiet e 36,
    rwEvent e 40 false (a.scratch) 8,
    quiet e 44]


theorem runScratch (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem)
    (h : Ready e a.preset 32 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.bitPtr))
    (g12 : s.reg 12 = addr (a.epochPtr))
    (g13 : s.reg 13 = addr (a.scratch))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g6 : s.reg 6 = addr (field a))
    (g5 : s.reg 5 = addr (extent a)) :
    ∃ v t, Ready e a.preset (if a.capacity < need a then 220 else 48) v t ∧
      Segment e u s v t (scratchLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.bitPtr) ∧
      t.reg 12 = addr (a.epochPtr) ∧
      t.reg 13 = addr (a.scratch) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 6 = addr (field a) := by
  let s32 := s
  have h32 : Ready e a.preset 32 u s32 := h
  have k32 : Held e s32 := keep
  have b32 : s32.mem = s.mem := rfl
  obtain ⟨u36,s36,h36,p32,z32⟩ := writeReg h32 (by decide) (by decide) (high 7 256)
    (by generalize a.preset = pr; cases pr <;> decide) (decode32 a.preset _ h32.board) (lantern_validator_room.retireGpr h32.agree h32.board 4 _ 7 _ (run_UTYPE_LUI _ 256 7)) rfl 7 (by decide)
    (((256 : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have x32 : s36.reg 7 = addr (1048576) := by rw [z32.value];cases a.preset <;> rfl
  have m32 := z32.mem
  have k36 := k32.put z32 (by unfold Guard;decide)
  have b36 : s36.mem = s.mem := by rw [m32]
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by decide) (by decide) (alu 5 5 7 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode36 a.preset _ h36.board) (lantern_store_size.retireAdd _ _ h36.agree h36.board 5 5 7) rfl 5 (by decide)
    (s36.reg 5 + s36.reg 7) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have x36 : s40.reg 5 = addr (need a) := by rw [z36.value,z32.other 5 (by decide),g5,x32];exact (BitVec.ofNat_add (extent a) (1048576)).symm
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : s40.mem = s.mem := by rw [m36];exact b36
  obtain ⟨u44,s44,h44,p40,z40⟩ := load8 h40 (by decide) (by decide)
    7 (by decide) 13 0 (by generalize a.preset = pr; cases pr <;> decide) (decode40 a.preset _ h40.board) (a.scratch) (scratchSpan he).fit (scratchSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((scratchSpan he).rd q hq))
    (by rw [z36.other 13 (by decide),z32.other 13 (by decide),g13];exact BitVec.add_zero _)
  have x40 : s44.reg 7 = addr (a.capacity) :=
    z40.value.trans (congrArg addr (show readLE s40.mem (a.scratch) 8 = a.capacity from by rw [b40];exact (read.read he (scratchSpan he).toInput).trans he.size))
  have m40 := z40.mem
  have k44 := k40.put z40 (by unfold Guard;decide)
  have b44 : s44.mem = s.mem := by rw [m40];exact b40
  obtain ⟨u48,s48,h48,p44,m44,r44⟩ := jump44 h44 (a.capacity < need a) (by rw [x40,z40.other 5 (by decide),x36,addrVal he.capacityLt,addrVal (sizeLt he)])
  have k48 : Held e s48 := fun d hd ne => (r44 _).trans (k44 d hd ne)
  have b48 : s48.mem = s.mem := by rw [m44];exact b44
  exact ⟨_,
    _,
    h48,
    (((p32.join p36).join p40).join p44),
    b48,
    k48,
    (by rw [r44 10, z40.other 10 (by decide), z36.other 10 (by decide), z32.other 10 (by decide), g10]),
    (by rw [r44 11, z40.other 11 (by decide), z36.other 11 (by decide), z32.other 11 (by decide), g11]),
    (by rw [r44 12, z40.other 12 (by decide), z36.other 12 (by decide), z32.other 12 (by decide), g12]),
    (by rw [r44 13, z40.other 13 (by decide), z36.other 13 (by decide), z32.other 13 (by decide), g13]),
    (by rw [r44 14, z40.other 14 (by decide), z36.other 14 (by decide), z32.other 14 (by decide), g14]),
    (by rw [r44 15, z40.other 15 (by decide), z36.other 15 (by decide), z32.other 15 (by decide), g15]),
    (by rw [r44 6, z40.other 6 (by decide), z36.other 6 (by decide), z32.other 6 (by decide), g6])⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

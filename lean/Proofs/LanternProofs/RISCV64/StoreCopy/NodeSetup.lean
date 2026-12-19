import LanternProofs.StoreResizeArithmetic
import LanternProofs.RISCV64.StoreCopy.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def nodesetupLog (e : Env) (a : Args) : List Event := [
    rwEvent e 192 false (a.store+264) 8,
    quiet e 196,
    rwEvent e 200 false (a.store+272) 8,
    quiet e 204]


theorem runNodeSetup (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem)
    (h : Ready e a.preset 192 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g12 : s.reg 12 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (offsetOf a))
    (g5 : s.reg 5 = addr (nodeStride a.preset))
    (g30 : s.reg 30 = addr (32))
    (g17 : s.reg 17 = addr (a.out+2224)) :
    ∃ v t, Ready e a.preset 208 v t ∧
      Segment e u s v t (nodesetupLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.store) ∧
      t.reg 12 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (offsetOf a) ∧
      t.reg 5 = addr (nodeStride a.preset) ∧
      t.reg 30 = addr (32) ∧
      t.reg 17 = addr (a.out+2224) ∧
      t.reg 11 = addr (blocksAt a) ∧
      t.reg 13 = addr (live a) := by
  let s192 := s
  have h192 : Ready e a.preset 192 u s192 := h
  have k192 : Held e s192 := keep
  have b192 : s192.mem = s.mem := rfl
  obtain ⟨u196,s196,h196,p192,z192⟩ := load8 h192 (by decide) (by decide)
    11 (by decide) 10 264 (by generalize a.preset = pr; cases pr <;> decide) (decode192 a.preset _ h192.board) (a.store+264) (storeSpan he (off:=264) (by decide) (by decide)).fit (storeSpan he (off:=264) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((storeSpan he (off:=264) (by decide) (by decide)).rd q hq))
    (by rw [g10];apply plusAddr (y:=264);omega)
  have x192 : s196.reg 11 = addr (a.blockOffset) :=
    z192.value.trans (congrArg addr (show readLE s192.mem (a.store+264) 8 = a.blockOffset from by rw [b192];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.blockOffset))
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : s196.mem = s.mem := by rw [m192]
  obtain ⟨u200,s200,h200,p196,z196⟩ := writeReg h196 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode196 a.preset _ h196.board) (lantern_store_size.retireAdd _ _ h196.agree h196.board 11 10 11) rfl 11 (by decide)
    (s196.reg 10 + s196.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h196.pc,h196.sp,rfl,rfl⟩)
  have x196 : s200.reg 11 = addr (blocksAt a) := by rw [z196.value,z192.other 10 (by decide),g10,x192];exact plusAddr _ _ _ rfl
  have m196 := z196.mem
  have k200 := k196.put z196 (by unfold Guard;decide)
  have b200 : s200.mem = s.mem := by rw [m196];exact b196
  obtain ⟨u204,s204,h204,p200,z200⟩ := load8 h200 (by decide) (by decide)
    14 (by decide) 10 272 (by generalize a.preset = pr; cases pr <;> decide) (decode200 a.preset _ h200.board) (a.store+272) (storeSpan he (off:=272) (by decide) (by decide)).fit (storeSpan he (off:=272) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((storeSpan he (off:=272) (by decide) (by decide)).rd q hq))
    (by rw [z196.other 10 (by decide),z192.other 10 (by decide),g10];apply plusAddr (y:=272);omega)
  have x200 : s204.reg 14 = addr (a.blocks) :=
    z200.value.trans (congrArg addr (show readLE s200.mem (a.store+272) 8 = a.blocks from by rw [b200];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.blocks))
  have m200 := z200.mem
  have k204 := k200.put z200 (by unfold Guard;decide)
  have b204 : s204.mem = s.mem := by rw [m200];exact b200
  obtain ⟨u208,s208,h208,p204,z204⟩ := writeReg h204 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 5,.Regidx 14,.Regidx 13,lantern_store_size.mulOp)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode204 a.preset _ h204.board) (lantern_validator_room.retireGpr h204.agree h204.board 4 _ 13 _ (exec_MUL _ _ (h204.agree.regs.next _) 5 14 13 lantern_store_size.mulOp)) rfl 13 (by decide)
    (mult_to_bits_half (l := 64) .Signed .Signed (s204.reg 14) (s204.reg 5) .Low) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  have x204 : s208.reg 13 = addr (live a) := by rw [z204.value,mult_signed_low,x200,z200.other 5 (by decide),z196.other 5 (by decide),z192.other 5 (by decide),g5,addrVal (by have := bounds he;omega : a.blocks < 2^64),addrVal (strideLt a)];apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat];rfl
  have m204 := z204.mem
  have k208 := k204.put z204 (by unfold Guard;decide)
  have b208 : s208.mem = s.mem := by rw [m204];exact b204
  exact ⟨_,
    _,
    h208,
    (((p192.join p196).join p200).join p204),
    b208,
    k208,
    (by rw [z204.other 10 (by decide), z200.other 10 (by decide), z196.other 10 (by decide), z192.other 10 (by decide), g10]),
    (by rw [z204.other 12 (by decide), z200.other 12 (by decide), z196.other 12 (by decide), z192.other 12 (by decide), g12]),
    (by rw [z204.other 15 (by decide), z200.other 15 (by decide), z196.other 15 (by decide), z192.other 15 (by decide), g15]),
    (by rw [z204.other 16 (by decide), z200.other 16 (by decide), z196.other 16 (by decide), z192.other 16 (by decide), g16]),
    (by rw [z204.other 5 (by decide), z200.other 5 (by decide), z196.other 5 (by decide), z192.other 5 (by decide), g5]),
    (by rw [z204.other 30 (by decide), z200.other 30 (by decide), z196.other 30 (by decide), z192.other 30 (by decide), g30]),
    (by rw [z204.other 17 (by decide), z200.other 17 (by decide), z196.other 17 (by decide), z192.other 17 (by decide), g17]),
    (by rw [z204.other 11 (by decide), z200.other 11 (by decide), x196]),
    x204⟩

end Lantern.Proofs.RISCV64.StoreCopy

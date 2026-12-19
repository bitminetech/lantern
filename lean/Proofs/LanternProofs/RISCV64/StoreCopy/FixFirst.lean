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
def fixfirstLog (e : Env) (a : Args) : List Event := [
    quiet e 172,
    quiet e 176,
    rwEvent e 180 true (a.out+264) 8]


theorem runFixFirst (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e a.preset 172 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g12 : s.reg 12 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (offsetOf a))
    (g5 : s.reg 5 = addr (nodeStride a.preset))
    (g30 : s.reg 30 = addr (32))
    (g17 : s.reg 17 = addr (a.out+2224)) :
    ∃ v t, Ready e a.preset 184 v t ∧
      Segment e u s v t (fixfirstLog e a) ∧
      Wrote s.mem t.mem (a.out+264) 8 (2224) ∧
      Held e t ∧
      t.reg 10 = addr (a.store) ∧
      t.reg 12 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (offsetOf a) ∧
      t.reg 5 = addr (nodeStride a.preset) ∧
      t.reg 30 = addr (32) ∧
      t.reg 17 = addr (a.out+2224) := by
  let s172 := s
  have h172 : Ready e a.preset 172 u s172 := h
  have k172 : Held e s172 := keep
  have b172 : s172.mem = s.mem := rfl
  obtain ⟨u176,s176,h176,p172,z172⟩ := writeReg h172 (by decide) (by decide) (addi 14 0 1112)
    (by generalize a.preset = pr; cases pr <;> decide) (decode172 a.preset _ h172.board) (lantern_store_size.retireAddi _ _ h172.agree h172.board 14 0 1112) rfl 14 (by decide)
    (s172.reg 0 + (1112 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  have x172 : s176.reg 14 = addr (1112) := by rw [z172.value,show s172.reg 0 = 0 from rfl];rfl
  have m172 := z172.mem
  have k176 := k172.put z172 (by unfold Guard;decide)
  have b176 : s176.mem = s.mem := by rw [m172]
  obtain ⟨u180,s180,h180,p176,z176⟩ := writeReg h176 (by decide) (by decide) (addi 14 14 1112)
    (by generalize a.preset = pr; cases pr <;> decide) (decode176 a.preset _ h176.board) (lantern_store_size.retireAddi _ _ h176.agree h176.board 14 14 1112) rfl 14 (by decide)
    (s176.reg 14 + (1112 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  have x176 : s180.reg 14 = addr (2224) := by rw [z176.value,x172];exact plusAddr _ 1112 _ rfl
  have m176 := z176.mem
  have k180 := k176.put z176 (by unfold Guard;decide)
  have b180 : s180.mem = s.mem := by rw [m176];exact b176
  obtain ⟨u184,s184,h184,p180,r180,wr180⟩ := storeOutput ha h180 (by decide) (by decide)
    14 12 264 (by generalize a.preset = pr; cases pr <;> decide) (decode180 a.preset _ h180.board)
    (outSpan he en (off:=264) (by decide) (by decide) (by decide)).fit ((outSpan he en (off:=264) (by decide) (by decide) (by decide)).aligned) (by rw [z176.other 12 (by decide),z172.other 12 (by decide),g12];apply plusAddr (y:=264);omega)
    (outSpan he en (off:=264) (by decide) (by decide) (by decide)).wr (x:=2224) x176 (by decide)
  have k184 : Held e s184 := fun d hd ne => (r180 _).trans (k180 d hd ne)
  rw [b180] at wr180
  have b184 := wr180
  exact ⟨_,
    _,
    h184,
    ((p172.join p176).join p180),
    b184,
    k184,
    (by rw [r180 10, z176.other 10 (by decide), z172.other 10 (by decide), g10]),
    (by rw [r180 12, z176.other 12 (by decide), z172.other 12 (by decide), g12]),
    (by rw [r180 15, z176.other 15 (by decide), z172.other 15 (by decide), g15]),
    (by rw [r180 16, z176.other 16 (by decide), z172.other 16 (by decide), g16]),
    (by rw [r180 5, z176.other 5 (by decide), z172.other 5 (by decide), g5]),
    (by rw [r180 30, z176.other 30 (by decide), z172.other 30 (by decide), g30]),
    (by rw [r180 17, z176.other 17 (by decide), z172.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.StoreCopy

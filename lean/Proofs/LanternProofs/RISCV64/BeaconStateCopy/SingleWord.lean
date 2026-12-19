import LanternProofs.StateRelocationChunk
import LanternProofs.RISCV64.BeaconStateCopy.Byte

noncomputable section
namespace Lantern.Proofs.RISCV64.BeaconStateCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Part} {rs : List Part}


theorem singleWord (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+8 ≤ len) (al : idx%8 = 0)
    (h : Live e m a 232 u s) (rs : s.reg 15 = addr (src + idx)) (rd : s.reg 16 = addr (dst + idx)) :
    ∃ v t, Live e m a 240 v t ∧ Segment e u s v t [
rwEvent e 232 false (src+(idx+0)),
      rwEvent e 236 true (dst+(idx+0))] ∧
      Moved s.mem t.mem (src + idx) (dst + idx) 8 ∧
      ∀ j : Reg, j ≠ 28 → j ≠ 29 → j ≠ 30 → j ≠ 31 → t.reg j = s.reg j := by
  have h232 := h
  have mv0 := Moved.empty s.mem (src + idx) (dst + idx)
  have sa := v.sourceAligned
  have da := v.destAligned
  have st : Stable m a s.mem := h.memory
  have span232 := source (p:=src+(idx+0)) (n:=8) v he (by omega) (by omega)
  have loc232 : s.reg 15 + (0 : BitVec 12).signExtend 64 = addr (src+(idx+0)) := by
    rw [rs];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  obtain ⟨u236,s236,h236,p232,v232,k232,m232⟩ := loadInputSpan ha he h232
    (by decide) (by decide) 28 15 0 (by decide) (tailWide (by decide) (by decide))
    (decode232 _ _ h232.ready.board) span232 (by omega) loc232 _ (st.read he span232.fits span232.inside).symm
  have b236 : s236.mem = s.mem := by rw [m232]
  have span236 := dest (p:=dst+(idx+0)) (n:=8) v he (by omega) (by omega)
  have loc236 : s236.reg 16 + (0 : BitVec 12).signExtend 64 = addr (dst+(idx+0)) := by
    rw [k232 16 (by decide),rd];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  have val236 : s236.reg 28 = addr (u64At s.mem (src+(idx+0))) := by
    rw [v232]
  obtain ⟨u240,s240,h240,p236,k236,wr236⟩ := storeData ha h236
    (by decide) (by decide) 28 16 0 (tailWide (by decide) (by decide)) (decode236 _ _ h236.ready.board)
    span236 (by omega) loc236 _ (SaturatingSub.u64At_lt ..) val236
  rw [b236] at wr236
  have mv8 := wordMore he v (i:=idx) (n:=0) (by omega) mv0 wr236
  refine ⟨_,_,h240,(p232.join p236),mv8,?_⟩
  intro j a0 a1 a2 a3
  rw [k236 j,k232 j a0]

end Lantern.Proofs.RISCV64.BeaconStateCopy

import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
def amountLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 96 false (record a (src a idx)+80) 8,
    rwEvent e 100 false (field a+16) 8,
    quiet e 104,
    quiet e 108,
    quiet e 112,
    quiet e 116,
    quiet e 120,
    rwEvent e 124 false (cell a (src a idx)) 8,
    quiet e 128]


theorem runAmount (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs)
    (hi : idx < a.count)
    (h : Ready e a.mode 96 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (src a idx))
    (g5 : s.reg 5 = addr (record a (src a idx)))
    (g15 : s.reg 15 = addr (dst a idx)) :
    ∃ v t, Ready e a.mode (if effective a idx ≤ bal xs (src a idx) then 136 else 132) v t ∧
      Segment e u s v t (amountLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (cell a (src a idx)) ∧
      t.reg 15 = addr (cell a (dst a idx)) ∧
      t.reg 16 = addr (bal xs (src a idx)) ∧
      t.reg 5 = addr (effective a idx) := by
  let s96 := s
  have h96 : Ready e a.mode 96 u s96 := h
  have k96 : Held e s96 := keep
  have b96 : s96.mem = s.mem := rfl
  obtain ⟨u100,s100,h100,p96,z96⟩ := load8 h96 (by decide) (by decide)
    5 (by decide) 5 80 (by generalize a.mode = pr; cases pr <;> decide) (decode96 a.mode _ h96.board) (record a (src a idx)+80) (itemAligned he hi (off:=80) (by decide) (by decide)).fit (itemAligned he hi (off:=80) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemAligned he hi (off:=80) (by decide) (by decide)).rd q hq))
    (by rw [g5];exact (BitVec.ofNat_add (record a (src a idx)) 80).symm)
  have x96 : s100.reg 5 = addr (effective a idx) :=
    z96.value.trans (congrArg addr (show readLE s96.mem (record a (src a idx)+80) 8 = effective a idx from by rw [b96];exact (read.read (itemAligned he hi (off:=80) (by decide) (by decide)).toInput).trans (rows he hi).1))
  have m96 := z96.mem
  have k100 := k96.put z96 (by unfold Guard;decide)
  have b100 : s100.mem = s.mem := by rw [m96]
  obtain ⟨u104,s104,h104,p100,z100⟩ := load8 h100 (by decide) (by decide)
    16 (by decide) 7 16 (by generalize a.mode = pr; cases pr <;> decide) (decode100 a.mode _ h100.board) (field a+16) (fieldSpan he (off:=16) (by decide)).fit (fieldSpan he (off:=16) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=16) (by decide)).rd q hq))
    (by rw [z96.other 7 (by decide),g7];exact (BitVec.ofNat_add (field a) 16).symm)
  have x100 : s104.reg 16 = addr (a.start) :=
    z100.value.trans (congrArg addr (show readLE s100.mem (field a+16) 8 = a.start from by rw [b100];exact (read.read (fieldSpan he (off:=16) (by decide)).toInput).trans he.balanceOffset))
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : s104.mem = s.mem := by rw [m100];exact b100
  obtain ⟨u108,s108,h108,p104,z104⟩ := writeReg h104 (by decide) (by decide) (alu 16 10 16 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode104 a.mode _ h104.board) (lantern_store_size.retireAdd _ _ h104.agree h104.board 16 10 16) rfl 16 (by decide)
    (s104.reg 10 + s104.reg 16) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have x104 : s108.reg 16 = addr (a.state+a.start) := by rw [z104.value,z100.other 10 (by decide),z96.other 10 (by decide),g10,x100];exact (BitVec.ofNat_add (a.state) (a.start)).symm
  have m104 := z104.mem
  have k108 := k104.put z104 (by unfold Guard;decide)
  have b108 : s108.mem = s.mem := by rw [m104];exact b104
  obtain ⟨u112,s112,h112,p108,z108⟩ := writeReg h108 (by decide) (by decide) (shift 17 17 3 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode108 a.mode _ h108.board) (lantern_store_size.retireSll _ _ h108.agree h108.board 17 17 3) rfl 17 (by decide)
    (s108.reg 17 <<< (3:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h108.pc,h108.sp,rfl,rfl⟩)
  have x108 : s112.reg 17 = addr (8*(src a idx)) := by rw [z108.value,z104.other 17 (by decide),z100.other 17 (by decide),z96.other 17 (by decide),g17,leftShift,Nat.mul_comm]
  have m108 := z108.mem
  have k112 := k108.put z108 (by unfold Guard;decide)
  have b112 : s112.mem = s.mem := by rw [m108];exact b108
  obtain ⟨u116,s116,h116,p112,z112⟩ := writeReg h112 (by decide) (by decide) (alu 17 16 17 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode112 a.mode _ h112.board) (lantern_store_size.retireAdd _ _ h112.agree h112.board 17 16 17) rfl 17 (by decide)
    (s112.reg 16 + s112.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
  have x112 : s116.reg 17 = addr (cell a (src a idx)) := by rw [z112.value,z108.other 16 (by decide),x104,x108];exact (BitVec.ofNat_add (a.state+a.start) (8*(src a idx))).symm
  have m112 := z112.mem
  have k116 := k112.put z112 (by unfold Guard;decide)
  have b116 : s116.mem = s.mem := by rw [m112];exact b112
  obtain ⟨u120,s120,h120,p116,z116⟩ := writeReg h116 (by decide) (by decide) (shift 15 15 3 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode116 a.mode _ h116.board) (lantern_store_size.retireSll _ _ h116.agree h116.board 15 15 3) rfl 15 (by decide)
    (s116.reg 15 <<< (3:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  have x116 : s120.reg 15 = addr (8*(dst a idx)) := by rw [z116.value,z112.other 15 (by decide),z108.other 15 (by decide),z104.other 15 (by decide),z100.other 15 (by decide),z96.other 15 (by decide),g15,leftShift,Nat.mul_comm]
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : s120.mem = s.mem := by rw [m116];exact b116
  obtain ⟨u124,s124,h124,p120,z120⟩ := writeReg h120 (by decide) (by decide) (alu 15 16 15 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode120 a.mode _ h120.board) (lantern_store_size.retireAdd _ _ h120.agree h120.board 15 16 15) rfl 15 (by decide)
    (s120.reg 16 + s120.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  have x120 : s124.reg 15 = addr (cell a (dst a idx)) := by rw [z120.value,z116.other 16 (by decide),z112.other 16 (by decide),z108.other 16 (by decide),x104,x116];exact (BitVec.ofNat_add (a.state+a.start) (8*(dst a idx))).symm
  have m120 := z120.mem
  have k124 := k120.put z120 (by unfold Guard;decide)
  have b124 : s124.mem = s.mem := by rw [m120];exact b120
  obtain ⟨u128,s128,h128,p124,z124⟩ := load8 h124 (by decide) (by decide)
    16 (by decide) 17 0 (by generalize a.mode = pr; cases pr <;> decide) (decode124 a.mode _ h124.board) (cell a (src a idx)) (cellSpan he (he.indices idx hi).1).fit (cellSpan he (he.indices idx hi).1).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he (he.indices idx hi).1).rd q hq))
    (by rw [z120.other 17 (by decide),z116.other 17 (by decide),x112];exact BitVec.add_zero _)
  have x124 : s128.reg 16 = addr (bal xs (src a idx)) :=
    z124.value.trans (congrArg addr (show readLE s124.mem (cell a (src a idx)) 8 = bal xs (src a idx) from by rw [b124];exact read.stored.2 _ (he.indices idx hi).1))
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : s128.mem = s.mem := by rw [m124];exact b124
  obtain ⟨u132,s132,h132,p128,m128,r128⟩ := jump128 h128 (effective a idx ≤ bal xs (src a idx)) (by rw [x124,z124.other 5 (by decide),z120.other 5 (by decide),z116.other 5 (by decide),z112.other 5 (by decide),z108.other 5 (by decide),z104.other 5 (by decide),z100.other 5 (by decide),x96,addrVal (balLt ..),addrVal (effLt ..)])
  have k132 : Held e s132 := fun d hd ne => (r128 _).trans (k128 d hd ne)
  have b132 : s132.mem = s.mem := by rw [m128];exact b128
  exact ⟨_,
    _,
    h132,
    ((((((((p96.join p100).join p104).join p108).join p112).join p116).join p120).join p124).join p128),
    b132,
    k132,
    (by rw [r128 10, z124.other 10 (by decide), z120.other 10 (by decide), z116.other 10 (by decide), z112.other 10 (by decide), z108.other 10 (by decide), z104.other 10 (by decide), z100.other 10 (by decide), z96.other 10 (by decide), g10]),
    (by rw [r128 11, z124.other 11 (by decide), z120.other 11 (by decide), z116.other 11 (by decide), z112.other 11 (by decide), z108.other 11 (by decide), z104.other 11 (by decide), z100.other 11 (by decide), z96.other 11 (by decide), g11]),
    (by rw [r128 12, z124.other 12 (by decide), z120.other 12 (by decide), z116.other 12 (by decide), z112.other 12 (by decide), z108.other 12 (by decide), z104.other 12 (by decide), z100.other 12 (by decide), z96.other 12 (by decide), g12]),
    (by rw [r128 13, z124.other 13 (by decide), z120.other 13 (by decide), z116.other 13 (by decide), z112.other 13 (by decide), z108.other 13 (by decide), z104.other 13 (by decide), z100.other 13 (by decide), z96.other 13 (by decide), g13]),
    (by rw [r128 14, z124.other 14 (by decide), z120.other 14 (by decide), z116.other 14 (by decide), z112.other 14 (by decide), z108.other 14 (by decide), z104.other 14 (by decide), z100.other 14 (by decide), z96.other 14 (by decide), g14]),
    (by rw [r128 28, z124.other 28 (by decide), z120.other 28 (by decide), z116.other 28 (by decide), z112.other 28 (by decide), z108.other 28 (by decide), z104.other 28 (by decide), z100.other 28 (by decide), z96.other 28 (by decide), g28]),
    (by rw [r128 7, z124.other 7 (by decide), z120.other 7 (by decide), z116.other 7 (by decide), z112.other 7 (by decide), z108.other 7 (by decide), z104.other 7 (by decide), z100.other 7 (by decide), z96.other 7 (by decide), g7]),
    (by rw [r128 17, z124.other 17 (by decide), z120.other 17 (by decide), z116.other 17 (by decide), x112]),
    (by rw [r128 15, z124.other 15 (by decide), x120]),
    (by rw [r128 16, x124]),
    (by rw [r128 5, z124.other 5 (by decide), z120.other 5 (by decide), z116.other 5 (by decide), z112.other 5 (by decide), z108.other 5 (by decide), z104.other 5 (by decide), z100.other 5 (by decide), x96])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations

import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def initLog (e : Env) (a : Args) : List Event := [
    rwEvent e 88 false (field a) 8,
    quiet e 92,
    rwEvent e 96 false (a.state+48) 8,
    quiet e 100,
    quiet e 104]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 88 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (entryAt a a.count))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g14 : s.reg 14 = addr (a.validators))
    (g7 : s.reg 7 = addr (field a)) :
    ∃ v t, Ready e a.preset 108 v t ∧
      Segment e u s v t (initLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (entryAt a a.count) ∧
      t.reg 16 = addr (a.count) ∧
      t.reg 28 = addr (header a) ∧
      t.reg 14 = addr (a.validators-0) ∧
      t.reg 11 = addr (record a 0) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 17 = addr (0) := by
  let s88 := s
  have h88 : Ready e a.preset 88 u s88 := h
  have k88 : Held e s88 := keep
  have b88 : s88.mem = s.mem := rfl
  obtain ⟨u92,s92,h92,p88,z88⟩ := load8 h88 (by decide) (by decide)
    11 (by decide) 7 0 (by generalize a.preset = pr; cases pr <;> decide) (decode88 a.preset _ h88.board) (field a) (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=0) (by decide)).rd q hq))
    (by rw [g7];exact BitVec.add_zero _)
  have x88 : s92.reg 11 = addr (a.offset) :=
    z88.value.trans (congrArg addr (show readLE s88.mem (field a) 8 = a.offset from by rw [b88,orig];exact he.offset))
  have m88 := z88.mem
  have k92 := k88.put z88 (by unfold Guard;decide)
  have b92 : s92.mem = s.mem := by rw [m88]
  obtain ⟨u96,s96,h96,p92,z92⟩ := writeReg h92 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode92 a.preset _ h92.board) (lantern_store_size.retireAdd _ _ h92.agree h92.board 11 10 11) rfl 11 (by decide)
    (s92.reg 10 + s92.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have x92 : s96.reg 11 = addr (record a 0) := by rw [z92.value,z88.other 10 (by decide),g10,x88];exact plusAddr (a.state) (a.offset) (record a 0) (by unfold record;omega)
  have m92 := z92.mem
  have k96 := k92.put z92 (by unfold Guard;decide)
  have b96 : s96.mem = s.mem := by rw [m92];exact b92
  obtain ⟨u100,s100,h100,p96,z96⟩ := load8 h96 (by decide) (by decide)
    12 (by decide) 10 48 (by generalize a.preset = pr; cases pr <;> decide) (decode96 a.preset _ h96.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [z92.other 10 (by decide),z88.other 10 (by decide),g10];apply plusAddr (y:=48);omega)
  have x96 : s100.reg 12 = addr (a.slot.toNat) :=
    z96.value.trans (congrArg addr (show readLE s96.mem (a.state+48) 8 = a.slot.toNat from by rw [b96,orig];exact he.slot))
  have m96 := z96.mem
  have k100 := k96.put z96 (by unfold Guard;decide)
  have b100 : s100.mem = s.mem := by rw [m96];exact b96
  obtain ⟨u104,s104,h104,p100,z100⟩ := writeReg h100 (by decide) (by decide) (shift 12 12 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode100 a.preset _ h100.board) (lantern_store_size.retireSrl _ _ h100.agree h100.board 12 12 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 12 (by decide)
    (s100.reg 12 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  have x100 : s104.reg 12 = addr (current a) := by rw [z100.value,x96,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by generalize a.preset = pr;cases pr <;> rfl,unitShift a a.slot.toNat_lt];rfl
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : s104.mem = s.mem := by rw [m100];exact b100
  obtain ⟨u108,s108,h108,p104,z104⟩ := writeReg h104 (by decide) (by decide) (addi 17 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode104 a.preset _ h104.board) (lantern_store_size.retireAddi _ _ h104.agree h104.board 17 0 0) rfl 17 (by decide)
    (s104.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have x104 : s108.reg 17 = addr (0) := by rw [z104.value,show s104.reg 0 = 0 from rfl];rfl
  have m104 := z104.mem
  have k108 := k104.put z104 (by unfold Guard;decide)
  have b108 : s108.mem = s.mem := by rw [m104];exact b104
  exact ⟨_,
    _,
    h108,
    ((((p88.join p92).join p96).join p100).join p104),
    b108,
    k108,
    (by rw [z104.other 10 (by decide), z100.other 10 (by decide), z96.other 10 (by decide), z92.other 10 (by decide), z88.other 10 (by decide), g10]),
    (by rw [z104.other 13 (by decide), z100.other 13 (by decide), z96.other 13 (by decide), z92.other 13 (by decide), z88.other 13 (by decide), g13]),
    (by rw [z104.other 15 (by decide), z100.other 15 (by decide), z96.other 15 (by decide), z92.other 15 (by decide), z88.other 15 (by decide), g15]),
    (by rw [z104.other 16 (by decide), z100.other 16 (by decide), z96.other 16 (by decide), z92.other 16 (by decide), z88.other 16 (by decide), g16]),
    (by rw [z104.other 28 (by decide), z100.other 28 (by decide), z96.other 28 (by decide), z92.other 28 (by decide), z88.other 28 (by decide), g28]),
    (by rw [z104.other 14 (by decide),z100.other 14 (by decide),z96.other 14 (by decide),z92.other 14 (by decide),z88.other 14 (by decide),g14];rfl),
    (by rw [z104.other 11 (by decide), z100.other 11 (by decide), z96.other 11 (by decide), x92]),
    (by rw [z104.other 12 (by decide), x100]),
    x104⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

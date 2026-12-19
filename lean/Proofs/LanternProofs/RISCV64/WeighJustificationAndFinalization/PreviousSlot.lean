import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def previousslotLog (e : Env) (a : Args) : List Event := [
    quiet e 100,
    quiet e 104,
    rwEvent e 108 false (a.state+48) 8,
    quiet e 112]


theorem runPreviousSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 100 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (previous a))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (shifted a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if a.slot.toNat ≤ firstSlot a (previous a) then 584 else 116) v t ∧
      Segment e u s v t (previousslotLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr ((a.total.toNat+a.total.toNat)) ∧
      t.reg 12 = addr (previous a) ∧
      t.reg 13 = addr (a.currPtr) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (shifted a) ∧
      t.reg 17 = addr (header a) ∧
      t.reg 5 = addr (firstSlot a (previous a)) := by
  let s100 := s
  have h100 : Ready e a.preset 100 u s100 := h
  have k100 : Held e s100 := keep
  have b100 : s100.mem = s.mem := rfl
  obtain ⟨u104,s104,h104,p100,z100⟩ := writeReg h100 (by decide) (by decide) (addi 5 12 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode100 a.preset _ h100.board) (lantern_store_size.retireAddi _ _ h100.agree h100.board 5 12 0) rfl 5 (by decide)
    (s100.reg 12 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  have x100 : s104.reg 5 = addr (previous a) := by rw [z100.value,g12];exact BitVec.add_zero _
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : s104.mem = s.mem := by rw [m100]
  obtain ⟨u108,s108,h108,p104,z104⟩ := writeReg h104 (by decide) (by decide) (shift 5 5 (if a.preset = .mainnet then 5 else 3) .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode104 a.preset _ h104.board) (lantern_store_size.retireSll _ _ h104.agree h104.board 5 5 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 5 (by decide)
    (s104.reg 5 <<< ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have x104 : s108.reg 5 = addr (firstSlot a (previous a)) := by rw [z104.value,x100,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by generalize a.preset = pr;cases pr <;> rfl,shiftStart]
  have m104 := z104.mem
  have k108 := k104.put z104 (by unfold Guard;decide)
  have b108 : s108.mem = s.mem := by rw [m104];exact b104
  obtain ⟨u112,s112,h112,p108,z108⟩ := load8 h108 (by decide) (by decide)
    28 (by decide) 10 48 (by generalize a.preset = pr; cases pr <;> decide) (decode108 a.preset _ h108.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [z104.other 10 (by decide),z100.other 10 (by decide),g10];apply plusAddr (y:=48);omega)
  have x108 : s112.reg 28 = addr (a.slot.toNat) :=
    z108.value.trans (congrArg addr (show readLE s108.mem (a.state+48) 8 = a.slot.toNat from by rw [b108,orig];exact he.slot))
  have m108 := z108.mem
  have k112 := k108.put z108 (by unfold Guard;decide)
  have b112 : s112.mem = s.mem := by rw [m108];exact b108
  obtain ⟨u116,s116,h116,p112,m112,r112⟩ := jump112 h112 (a.slot.toNat ≤ firstSlot a (previous a)) (by rw [z108.other 5 (by decide),x104,x108,addrVal (firstLt (a:=a) (Nat.le_refl _) (Nat.sub_le _ 1)),addrVal a.slot.toNat_lt])
  have k116 : Held e s116 := fun d hd ne => (r112 _).trans (k112 d hd ne)
  have b116 : s116.mem = s.mem := by rw [m112];exact b112
  exact ⟨_,
    _,
    h116,
    (((p100.join p104).join p108).join p112),
    b116,
    k116,
    (by rw [r112 10, z108.other 10 (by decide), z104.other 10 (by decide), z100.other 10 (by decide), g10]),
    (by rw [r112 11, z108.other 11 (by decide), z104.other 11 (by decide), z100.other 11 (by decide), g11]),
    (by rw [r112 12, z108.other 12 (by decide), z104.other 12 (by decide), z100.other 12 (by decide), g12]),
    (by rw [r112 13, z108.other 13 (by decide), z104.other 13 (by decide), z100.other 13 (by decide), g13]),
    (by rw [r112 14, z108.other 14 (by decide), z104.other 14 (by decide), z100.other 14 (by decide), g14]),
    (by rw [r112 15, z108.other 15 (by decide), z104.other 15 (by decide), z100.other 15 (by decide), g15]),
    (by rw [r112 16, z108.other 16 (by decide), z104.other 16 (by decide), z100.other 16 (by decide), g16]),
    (by rw [r112 17, z108.other 17 (by decide), z104.other 17 (by decide), z100.other 17 (by decide), g17]),
    (by rw [r112 5, z108.other 5 (by decide), x104])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

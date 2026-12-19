import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Extra

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def epochatLog (e : Env) (a : Args) (_idx : Nat) : List Event := [
    rwEvent e 276 false (a.state+48) 8,
    quiet e 280,
    rwEvent e 284 false (a.config+1312) 8,
    quiet e 288,
    quiet e 292]


theorem runEpochAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.epochAt idx))
    (orig : s.mem = m)
    (h : Ready e a.preset 276 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.config))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ deadline a then 312 else 296) v t ∧
      Segment e u s v t (epochatLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 5 = addr (deadline a) := by
  let s276 := s
  have h276 : Ready e a.preset 276 u s276 := h
  have k276 : Held e s276 := keep
  have b276 : s276.mem = s.mem := rfl
  have hi : idx < a.size := hp
  obtain ⟨u280,s280,h280,p276,z276⟩ := load8 h276 (by decide) (by decide)
    5 (by decide) 10 48 (by generalize a.preset = pr; cases pr <;> decide) (decode276 a.preset _ h276.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [g10];exact plusAddr _ 48 _ rfl)
  have x276 : s280.reg 5 = addr (a.slot.toNat) :=
    z276.value.trans (congrArg addr (show readLE s276.mem (a.state+48) 8 = a.slot.toNat from by rw [b276,orig];exact he.slot))
  have m276 := z276.mem
  have k280 := k276.put z276 (by unfold Guard;decide)
  have b280 : s280.mem = s.mem := by rw [m276]
  obtain ⟨u284,s284,h284,p280,z280⟩ := writeReg h280 (by decide) (by decide) (shift 5 5 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode280 a.preset _ h280.board) (lantern_store_size.retireSrl _ _ h280.agree h280.board 5 5 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 5 (by decide)
    (s280.reg 5 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h280.pc,h280.sp,rfl,rfl⟩)
  have x280 : s284.reg 5 = addr (epoch a) := by rw [z280.value,x276,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by generalize a.preset = pr;cases pr <;> rfl,shiftEpoch]
  have m280 := z280.mem
  have k284 := k280.put z280 (by unfold Guard;decide)
  have b284 : s284.mem = s.mem := by rw [m280];exact b280
  obtain ⟨u288,s288,h288,p284,z284⟩ := load8 h284 (by decide) (by decide)
    6 (by decide) 12 1312 (by generalize a.preset = pr; cases pr <;> decide) (decode284 a.preset _ h284.board) (a.config+1312) (delaySpan he).fit (delaySpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((delaySpan he).rd q hq))
    (by rw [z280.other 12 (by decide),z276.other 12 (by decide),g12];exact plusAddr _ 1312 _ rfl)
  have x284 : s288.reg 6 = addr (a.delay.toNat) :=
    z284.value.trans (congrArg addr (show readLE s284.mem (a.config+1312) 8 = a.delay.toNat from by rw [b284,orig];exact he.delay))
  have m284 := z284.mem
  have k288 := k284.put z284 (by unfold Guard;decide)
  have b288 : s288.mem = s.mem := by rw [m284];exact b284
  obtain ⟨u292,s292,h292,p288,z288⟩ := writeReg h288 (by decide) (by decide) (alu 5 5 6 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode288 a.preset _ h288.board) (lantern_store_size.retireAdd _ _ h288.agree h288.board 5 5 6) rfl 5 (by decide)
    (s288.reg 5 + s288.reg 6) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h288.pc,h288.sp,rfl,rfl⟩)
  have x288 : s292.reg 5 = addr (epoch a+a.delay.toNat) := by rw [z288.value,z284.other 5 (by decide),x280,x284];exact (plusAddr _ _ _ rfl)
  have m288 := z288.mem
  have k292 := k288.put z288 (by unfold Guard;decide)
  have b292 : s292.mem = s.mem := by rw [m288];exact b288
  obtain ⟨u296,s296,h296,p292,m292,r292⟩ := jump292 h292 (2^64 ≤ deadline a) (by rw [x288,z288.other 6 (by decide),x284];exact carry _ _ (epochLt a) (UInt64.toNat_lt _))
  have k296 : Held e s296 := fun d hd ne => (r292 _).trans (k292 d hd ne)
  have b296 : s296.mem = s.mem := by rw [m292];exact b292
  exact ⟨_,
    _,
    h296,
    ((((p276.join p280).join p284).join p288).join p292),
    b296,
    k296,
    (by rw [r292 14, z288.other 14 (by decide), z284.other 14 (by decide), z280.other 14 (by decide), z276.other 14 (by decide), g14]),
    (by rw [r292 15, z288.other 15 (by decide), z284.other 15 (by decide), z280.other 15 (by decide), z276.other 15 (by decide), g15]),
    (by rw [r292 5,x288];rfl)⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

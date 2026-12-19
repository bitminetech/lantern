import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

def log9 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    rwEvent e 336 false (a.slot+0) 8,
    quiet e 340,
    rwEvent e 344 true (target m a+80) 8,
    quiet e 348,
    rwEvent e 352 true (target m a+88) 8,
    quiet e 356]

theorem run9 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 336 u s) (bank : Bank m a 29 s.mem)
    (keep : Held e s)
    (g15 : s.reg 15 = addr (a.slot))
    (g5 : s.reg 5 = addr (target m a)) :
    ∃ v t, Ready e a.preset 360 v t ∧
      Segment e u s v t (log9 e m a) ∧
      Bank m a 31 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s336 := s
  have h336 : Ready e a.preset 336 u s336 := h
  have k336 : Held e s336 := keep
  have b336 : Bank m a 29 s336.mem := bank
  have fit336 : Fits (a.slot+0) 8 := by
    have := he.slotFit
    unfold Fits at *
    omega
  have span336 (q : Reference.Address) (hq : Within (a.slot+0) 8 q) : Input a q := by
    right; right; right; right; unfold Within at *;omega
  obtain ⟨u340,s340,h340,p336,z336⟩ := load8 h336 (by decide) (by decide)
    6 (by decide) 15 0 (by generalize a.preset = pr; cases pr <;> decide) (decode336 a.preset _ h336.board) (a.slot+0) fit336 (by have := he.slotAligned;omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Or.inr (span336 q hq)))
    (by rw [g15];exact BitVec.add_zero _)
  have x336 : s340.reg 6 = addr (u64At m (a.slot+0)) :=
    z336.value.trans (congrArg addr (show readLE s336.mem (a.slot+0) 8 = u64At m (a.slot+0) from (b336.input he fit336 span336)))
  have m336 := z336.mem
  have k340 := k336.put z336 (by unfold Guard;decide)
  have b340 : Bank m a 29 s340.mem := by rw [m336]; exact b336
  obtain ⟨u344,s344,h344,p340,z340⟩ := writeReg h340 (by decide) (by decide) (shift 6 6 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode340 a.preset _ h340.board) (lantern_store_size.retireSrl _ _ h340.agree h340.board 6 6 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 6 (by decide)
    (s340.reg 6 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h340.pc,h340.sp,rfl,rfl⟩)
  have x340 : s344.reg 6 = addr (u64At m (a.slot+0) >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) := by rw [z340.value,x336,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by cases a.preset <;> rfl, shiftWord]
  have m340 := z340.mem
  have k344 := k340.put z340 (by unfold Guard;decide)
  have b344 : Bank m a 29 s344.mem := by rw [m340]; exact b340
  obtain ⟨u348,s348,h348,p344,r344,wr344⟩ := storeOutput ha h344 (by decide) (by decide)
    6 5 80 (by generalize a.preset = pr; cases pr <;> decide) (decode344 a.preset _ h344.board)
    (fit he b344.ready (off:=80) (n:=8) (by decide)) (aligned he 80 (by decide)) (by rw [z340.other 5 (by decide),z336.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 80).symm)
    (output he b344.ready (by decide)) (x:=u64At m (a.slot+0) >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) x340 (shBound _ _ _)
  have k348 : Held e s348 := fun d hd ne => (r344 _).trans (k344 d hd ne)
  have b348 := record b344 he (by decide) wr344
  obtain ⟨u352,s352,h352,p348,z348⟩ := writeReg h348 (by decide) (by decide) (addi 6 0 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode348 a.preset _ h348.board) (lantern_store_size.retireAddi _ _ h348.agree h348.board 6 0 4095) rfl 6 (by decide)
    (s348.reg 0 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h348.pc,h348.sp,rfl,rfl⟩)
  have x348 : s352.reg 6 = addr (18446744073709551615) := by rw [z348.value,show s348.reg 0 = 0 from rfl];decide +kernel
  have m348 := z348.mem
  have k352 := k348.put z348 (by unfold Guard;decide)
  have b352 : Bank m a 30 s352.mem := by rw [m348]; exact b348
  obtain ⟨u356,s356,h356,p352,r352,wr352⟩ := storeOutput ha h352 (by decide) (by decide)
    6 5 88 (by generalize a.preset = pr; cases pr <;> decide) (decode352 a.preset _ h352.board)
    (fit he b352.ready (off:=88) (n:=8) (by decide)) (aligned he 88 (by decide)) (by rw [z348.other 5 (by decide),r344 5,z340.other 5 (by decide),z336.other 5 (by decide),g5];exact (BitVec.ofNat_add (target m a) 88).symm)
    (output he b352.ready (by decide)) (x:=18446744073709551615) x348 (by decide)
  have k356 : Held e s356 := fun d hd ne => (r352 _).trans (k352 d hd ne)
  have b356 := record b352 he (by decide) wr352
  obtain ⟨u360,s360,h360,p356,z356⟩ := writeReg h356 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode356 a.preset _ h356.board) (lantern_store_size.retireAddi _ _ h356.agree h356.board 10 0 0) rfl 10 (by decide)
    (s356.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h356.pc,h356.sp,rfl,rfl⟩)
  have x356 : s360.reg 10 = addr (0) := by rw [z356.value,show s356.reg 0 = 0 from rfl];decide +kernel
  have m356 := z356.mem
  have k360 := k356.put z356 (by unfold Guard;decide)
  have b360 : Bank m a 31 s360.mem := by rw [m356]; exact b356
  exact ⟨_,
    _,
    h360,
    (((((p336.join p340).join p344).join p348).join p352).join p356),
    b360,
    k360,
    x356⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry

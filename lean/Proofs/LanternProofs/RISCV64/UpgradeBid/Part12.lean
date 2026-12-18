import LanternProofs.UpgradeBid
import LanternProofs.RISCV64.UpgradeBid.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeBid

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeBid
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.UpgradeBid

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

def log12 (e : Env) (a : Args) := [
    quiet e 260,
    quiet e 264,
    quiet e 268,
    quiet e 272,
    quiet e 276,
    quiet e 280,
    quiet e 284,
    quiet e 288,
    rwEvent e 292 true (a.bid+27*8) 8]

theorem run12 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 260 u s) (bank : Copied m a 27 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 296 v t ∧
      Segment e u s v t (log12 e a) ∧
      Copied m a 28 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s260 := s
  have h260 : Ready e a.preset 260 u s260 := h
  have k260 : Held e s260 := keep
  have b260 : Copied m a 27 s260.mem := bank
  obtain ⟨u264,s264,h264,p260,z260⟩ := writeReg h260 (by decide) (by decide) (high 13 0xd44)
    (by generalize a.preset = pr; cases pr <;> decide) (decode260 a.preset _ h260.board) (lantern_validator_room.retireGpr h260.agree h260.board 4 _ 13 _ (run_UTYPE_LUI _ 0xd44 13)) rfl 13 (by decide)
    (((0xd44 : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
  have x260 : s264.reg 13 = addr (13910016) := by rw [z260.value];rfl
  have m260 := z260.mem
  have k264 := k260.put z260 (by unfold Guard;decide)
  have b264 : Copied m a 27 s264.mem := by rw [m260]; exact b260
  obtain ⟨u268,s268,h268,p264,z264⟩ := writeReg h264 (by decide) (by decide) (addi 13 13 2279)
    (by generalize a.preset = pr; cases pr <;> decide) (decode264 a.preset _ h264.board) (lantern_store_size.retireAddi _ _ h264.agree h264.board 13 13 2279) rfl 13 (by decide)
    (s264.reg 13 + (2279 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)
  have x264 : s268.reg 13 = addr (13908199) := by rw [z264.value,x260];rfl
  have m264 := z264.mem
  have k268 := k264.put z264 (by unfold Guard;decide)
  have b268 : Copied m a 27 s268.mem := by rw [m264]; exact b264
  obtain ⟨u272,s272,h272,p268,z268⟩ := writeReg h268 (by decide) (by decide) (shift 13 13 0xc .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode268 a.preset _ h268.board) (lantern_store_size.retireSll _ _ h268.agree h268.board 13 13 12) rfl 13 (by decide)
    (s268.reg 13 <<< 12) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h268.pc,h268.sp,rfl,rfl⟩)
  have x268 : s272.reg 13 = addr (56967983104) := by rw [z268.value,x264];rfl
  have m268 := z268.mem
  have k272 := k268.put z268 (by unfold Guard;decide)
  have b272 : Copied m a 27 s272.mem := by rw [m268]; exact b268
  obtain ⟨u276,s276,h276,p272,z272⟩ := writeReg h272 (by decide) (by decide) (addi 13 13 3121)
    (by generalize a.preset = pr; cases pr <;> decide) (decode272 a.preset _ h272.board) (lantern_store_size.retireAddi _ _ h272.agree h272.board 13 13 3121) rfl 13 (by decide)
    (s272.reg 13 + (3121 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h272.pc,h272.sp,rfl,rfl⟩)
  have x272 : s276.reg 13 = addr (56967982129) := by rw [z272.value,x268];rfl
  have m272 := z272.mem
  have k276 := k272.put z272 (by unfold Guard;decide)
  have b276 : Copied m a 27 s276.mem := by rw [m272]; exact b272
  obtain ⟨u280,s280,h280,p276,z276⟩ := writeReg h276 (by decide) (by decide) (shift 13 13 0xc .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode276 a.preset _ h276.board) (lantern_store_size.retireSll _ _ h276.agree h276.board 13 13 12) rfl 13 (by decide)
    (s276.reg 13 <<< 12) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  have x276 : s280.reg 13 = addr (233340854800384) := by rw [z276.value,x272];rfl
  have m276 := z276.mem
  have k280 := k276.put z276 (by unfold Guard;decide)
  have b280 : Copied m a 27 s280.mem := by rw [m276]; exact b276
  obtain ⟨u284,s284,h284,p280,z280⟩ := writeReg h280 (by decide) (by decide) (addi 13 13 2475)
    (by generalize a.preset = pr; cases pr <;> decide) (decode280 a.preset _ h280.board) (lantern_store_size.retireAddi _ _ h280.agree h280.board 13 13 2475) rfl 13 (by decide)
    (s280.reg 13 + (2475 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h280.pc,h280.sp,rfl,rfl⟩)
  have x280 : s284.reg 13 = addr (233340854798763) := by rw [z280.value,x276];rfl
  have m280 := z280.mem
  have k284 := k280.put z280 (by unfold Guard;decide)
  have b284 : Copied m a 27 s284.mem := by rw [m280]; exact b280
  obtain ⟨u288,s288,h288,p284,z284⟩ := writeReg h284 (by decide) (by decide) (shift 13 13 0xc .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode284 a.preset _ h284.board) (lantern_store_size.retireSll _ _ h284.agree h284.board 13 13 12) rfl 13 (by decide)
    (s284.reg 13 <<< 12) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h284.pc,h284.sp,rfl,rfl⟩)
  have x284 : s288.reg 13 = addr (955764141255733248) := by rw [z284.value,x280];rfl
  have m284 := z284.mem
  have k288 := k284.put z284 (by unfold Guard;decide)
  have b288 : Copied m a 27 s288.mem := by rw [m284]; exact b284
  obtain ⟨u292,s292,h292,p288,z288⟩ := writeReg h288 (by decide) (by decide) (addi 13 13 1671)
    (by generalize a.preset = pr; cases pr <;> decide) (decode288 a.preset _ h288.board) (lantern_store_size.retireAddi _ _ h288.agree h288.board 13 13 1671) rfl 13 (by decide)
    (s288.reg 13 + (1671 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h288.pc,h288.sp,rfl,rfl⟩)
  have x288 : s292.reg 13 = addr (955764141255734919) := by rw [z288.value,x284];rfl
  have m288 := z288.mem
  have k292 := k288.put z288 (by unfold Guard;decide)
  have b292 : Copied m a 27 s292.mem := by rw [m288]; exact b288
  obtain ⟨u296,s296,h296,p292,r292,wr292⟩ := storeOutput ha h292 (by decide) (by decide)
    13 12 216 (by generalize a.preset = pr; cases pr <;> decide) (decode292 a.preset _ h292.board)
    (he.wordFits (d:=27*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z288.other 12 (by decide),z284.other 12 (by decide),z280.other 12 (by decide),z276.other 12 (by decide),z272.other 12 (by decide),z268.other 12 (by decide),z264.other 12 (by decide),z260.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (216)).symm)
    (output (a:=a) (j:=27) (by decide)) (x:=955764141255734919) x288 (by decide)
  have k296 : Held e s296 := fun d hd ne => (r292 _).trans (k292 d hd ne)
  have b296 := record b292 he (by decide) (by decide) wr292 (by rfl)
  exact ⟨_,
    _,
    h296,
    ((((((((p260.join p264).join p268).join p272).join p276).join p280).join p284).join p288).join p292),
    b296,
    k296,
    (by rw [r292 10, z288.other 10 (by decide), z284.other 10 (by decide), z280.other 10 (by decide), z276.other 10 (by decide), z272.other 10 (by decide), z268.other 10 (by decide), z264.other 10 (by decide), z260.other 10 (by decide), g10]),
    (by rw [r292 12, z288.other 12 (by decide), z284.other 12 (by decide), z280.other 12 (by decide), z276.other 12 (by decide), z272.other 12 (by decide), z268.other 12 (by decide), z264.other 12 (by decide), z260.other 12 (by decide), g12]),
    (by rw [r292 11, z288.other 11 (by decide), z284.other 11 (by decide), z280.other 11 (by decide), z276.other 11 (by decide), z272.other 11 (by decide), z268.other 11 (by decide), z264.other 11 (by decide), z260.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid

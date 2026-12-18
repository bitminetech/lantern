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

def log14 (e : Env) (a : Args) := [
    quiet e 332,
    quiet e 336,
    quiet e 340,
    quiet e 344,
    quiet e 348,
    quiet e 352,
    rwEvent e 356 true (a.bid+29*8) 8]

theorem run14 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 332 u s) (bank : Copied m a 29 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 360 v t ∧
      Segment e u s v t (log14 e a) ∧
      Copied m a 30 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s332 := s
  have h332 : Ready e a.preset 332 u s332 := h
  have k332 : Held e s332 := keep
  have b332 : Copied m a 29 s332.mem := bank
  obtain ⟨u336,s336,h336,p332,z332⟩ := writeReg h332 (by decide) (by decide) (high 13 0x174b9)
    (by generalize a.preset = pr; cases pr <;> decide) (decode332 a.preset _ h332.board) (lantern_validator_room.retireGpr h332.agree h332.board 4 _ 13 _ (run_UTYPE_LUI _ 0x174b9 13)) rfl 13 (by decide)
    (((0x174b9 : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h332.pc,h332.sp,rfl,rfl⟩)
  have x332 : s336.reg 13 = addr (390828032) := by rw [z332.value];rfl
  have m332 := z332.mem
  have k336 := k332.put z332 (by unfold Guard;decide)
  have b336 : Copied m a 29 s336.mem := by rw [m332]; exact b332
  obtain ⟨u340,s340,h340,p336,z336⟩ := writeReg h336 (by decide) (by decide) (addi 13 13 3893)
    (by generalize a.preset = pr; cases pr <;> decide) (decode336 a.preset _ h336.board) (lantern_store_size.retireAddi _ _ h336.agree h336.board 13 13 3893) rfl 13 (by decide)
    (s336.reg 13 + (3893 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h336.pc,h336.sp,rfl,rfl⟩)
  have x336 : s340.reg 13 = addr (390827829) := by rw [z336.value,x332];rfl
  have m336 := z336.mem
  have k340 := k336.put z336 (by unfold Guard;decide)
  have b340 : Copied m a 29 s340.mem := by rw [m336]; exact b336
  obtain ⟨u344,s344,h344,p340,z340⟩ := writeReg h340 (by decide) (by decide) (shift 13 13 0x11 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode340 a.preset _ h340.board) (lantern_store_size.retireSll _ _ h340.agree h340.board 13 13 17) rfl 13 (by decide)
    (s340.reg 13 <<< 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h340.pc,h340.sp,rfl,rfl⟩)
  have x340 : s344.reg 13 = addr (51226585202688) := by rw [z340.value,x336];rfl
  have m340 := z340.mem
  have k344 := k340.put z340 (by unfold Guard;decide)
  have b344 : Copied m a 29 s344.mem := by rw [m340]; exact b340
  obtain ⟨u348,s348,h348,p344,z344⟩ := writeReg h344 (by decide) (by decide) (addi 13 13 1033)
    (by generalize a.preset = pr; cases pr <;> decide) (decode344 a.preset _ h344.board) (lantern_store_size.retireAddi _ _ h344.agree h344.board 13 13 1033) rfl 13 (by decide)
    (s344.reg 13 + (1033 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h344.pc,h344.sp,rfl,rfl⟩)
  have x344 : s348.reg 13 = addr (51226585203721) := by rw [z344.value,x340];rfl
  have m344 := z344.mem
  have k348 := k344.put z344 (by unfold Guard;decide)
  have b348 : Copied m a 29 s348.mem := by rw [m344]; exact b344
  obtain ⟨u352,s352,h352,p348,z348⟩ := writeReg h348 (by decide) (by decide) (shift 13 13 0x11 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode348 a.preset _ h348.board) (lantern_store_size.retireSll _ _ h348.agree h348.board 13 13 17) rfl 13 (by decide)
    (s348.reg 13 <<< 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h348.pc,h348.sp,rfl,rfl⟩)
  have x348 : s352.reg 13 = addr (6714370975822118912) := by rw [z348.value,x344];rfl
  have m348 := z348.mem
  have k352 := k348.put z348 (by unfold Guard;decide)
  have b352 : Copied m a 29 s352.mem := by rw [m348]; exact b348
  obtain ⟨u356,s356,h356,p352,z352⟩ := writeReg h352 (by decide) (by decide) (addi 13 13 2767)
    (by generalize a.preset = pr; cases pr <;> decide) (decode352 a.preset _ h352.board) (lantern_store_size.retireAddi _ _ h352.agree h352.board 13 13 2767) rfl 13 (by decide)
    (s352.reg 13 + (2767 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h352.pc,h352.sp,rfl,rfl⟩)
  have x352 : s356.reg 13 = addr (6714370975822117583) := by rw [z352.value,x348];rfl
  have m352 := z352.mem
  have k356 := k352.put z352 (by unfold Guard;decide)
  have b356 : Copied m a 29 s356.mem := by rw [m352]; exact b352
  obtain ⟨u360,s360,h360,p356,r356,wr356⟩ := storeOutput ha h356 (by decide) (by decide)
    13 12 232 (by generalize a.preset = pr; cases pr <;> decide) (decode356 a.preset _ h356.board)
    (he.wordFits (d:=29*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z352.other 12 (by decide),z348.other 12 (by decide),z344.other 12 (by decide),z340.other 12 (by decide),z336.other 12 (by decide),z332.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (232)).symm)
    (output (a:=a) (j:=29) (by decide)) (x:=6714370975822117583) x352 (by decide)
  have k360 : Held e s360 := fun d hd ne => (r356 _).trans (k356 d hd ne)
  have b360 := record b356 he (by decide) (by decide) wr356 (by rfl)
  exact ⟨_,
    _,
    h360,
    ((((((p332.join p336).join p340).join p344).join p348).join p352).join p356),
    b360,
    k360,
    (by rw [r356 10, z352.other 10 (by decide), z348.other 10 (by decide), z344.other 10 (by decide), z340.other 10 (by decide), z336.other 10 (by decide), z332.other 10 (by decide), g10]),
    (by rw [r356 12, z352.other 12 (by decide), z348.other 12 (by decide), z344.other 12 (by decide), z340.other 12 (by decide), z336.other 12 (by decide), z332.other 12 (by decide), g12]),
    (by rw [r356 11, z352.other 11 (by decide), z348.other 11 (by decide), z344.other 11 (by decide), z340.other 11 (by decide), z336.other 11 (by decide), z332.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid

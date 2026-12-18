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

def log13 (e : Env) (a : Args) := [
    quiet e 296,
    quiet e 300,
    quiet e 304,
    quiet e 308,
    quiet e 312,
    quiet e 316,
    quiet e 320,
    quiet e 324,
    rwEvent e 328 true (a.bid+28*8) 8]

theorem run13 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 296 u s) (bank : Copied m a 28 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 332 v t ∧
      Segment e u s v t (log13 e a) ∧
      Copied m a 29 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s296 := s
  have h296 : Ready e a.preset 296 u s296 := h
  have k296 : Held e s296 := keep
  have b296 : Copied m a 28 s296.mem := bank
  obtain ⟨u300,s300,h300,p296,z296⟩ := writeReg h296 (by decide) (by decide) (high 13 0xfce27)
    (by generalize a.preset = pr; cases pr <;> decide) (decode296 a.preset _ h296.board) (lantern_validator_room.retireGpr h296.agree h296.board 4 _ 13 _ (run_UTYPE_LUI _ 0xfce27 13)) rfl 13 (by decide)
    (((0xfce27 : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h296.pc,h296.sp,rfl,rfl⟩)
  have x296 : s300.reg 13 = addr (18446744073657282560) := by rw [z296.value];rfl
  have m296 := z296.mem
  have k300 := k296.put z296 (by unfold Guard;decide)
  have b300 : Copied m a 28 s300.mem := by rw [m296]; exact b296
  obtain ⟨u304,s304,h304,p300,z300⟩ := writeReg h300 (by decide) (by decide) (addi 13 13 1515)
    (by generalize a.preset = pr; cases pr <;> decide) (decode300 a.preset _ h300.board) (lantern_store_size.retireAddi _ _ h300.agree h300.board 13 13 1515) rfl 13 (by decide)
    (s300.reg 13 + (1515 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h300.pc,h300.sp,rfl,rfl⟩)
  have x300 : s304.reg 13 = addr (18446744073657284075) := by rw [z300.value,x296];rfl
  have m300 := z300.mem
  have k304 := k300.put z300 (by unfold Guard;decide)
  have b304 : Copied m a 28 s304.mem := by rw [m300]; exact b300
  obtain ⟨u308,s308,h308,p304,z304⟩ := writeReg h304 (by decide) (by decide) (shift 13 13 0xc .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode304 a.preset _ h304.board) (lantern_store_size.retireSll _ _ h304.agree h304.board 13 13 12) rfl 13 (by decide)
    (s304.reg 13 <<< 12) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h304.pc,h304.sp,rfl,rfl⟩)
  have x304 : s308.reg 13 = addr (18446743859621703680) := by rw [z304.value,x300];rfl
  have m304 := z304.mem
  have k308 := k304.put z304 (by unfold Guard;decide)
  have b308 : Copied m a 28 s308.mem := by rw [m304]; exact b304
  obtain ⟨u312,s312,h312,p308,z308⟩ := writeReg h308 (by decide) (by decide) (addi 13 13 3269)
    (by generalize a.preset = pr; cases pr <;> decide) (decode308 a.preset _ h308.board) (lantern_store_size.retireAddi _ _ h308.agree h308.board 13 13 3269) rfl 13 (by decide)
    (s308.reg 13 + (3269 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h308.pc,h308.sp,rfl,rfl⟩)
  have x308 : s312.reg 13 = addr (18446743859621702853) := by rw [z308.value,x304];rfl
  have m308 := z308.mem
  have k312 := k308.put z308 (by unfold Guard;decide)
  have b312 : Copied m a 28 s312.mem := by rw [m308]; exact b308
  obtain ⟨u316,s316,h316,p312,z312⟩ := writeReg h312 (by decide) (by decide) (shift 13 13 0xc .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode312 a.preset _ h312.board) (lantern_store_size.retireSll _ _ h312.agree h312.board 13 13 12) rfl 13 (by decide)
    (s312.reg 13 <<< 12) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h312.pc,h312.sp,rfl,rfl⟩)
  have x312 : s316.reg 13 = addr (18445867169881018368) := by rw [z312.value,x308];rfl
  have m312 := z312.mem
  have k316 := k312.put z312 (by unfold Guard;decide)
  have b316 : Copied m a 28 s316.mem := by rw [m312]; exact b312
  obtain ⟨u320,s320,h320,p316,z316⟩ := writeReg h316 (by decide) (by decide) (addi 13 13 3957)
    (by generalize a.preset = pr; cases pr <;> decide) (decode316 a.preset _ h316.board) (lantern_store_size.retireAddi _ _ h316.agree h316.board 13 13 3957) rfl 13 (by decide)
    (s316.reg 13 + (3957 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h316.pc,h316.sp,rfl,rfl⟩)
  have x316 : s320.reg 13 = addr (18445867169881018229) := by rw [z316.value,x312];rfl
  have m316 := z316.mem
  have k320 := k316.put z316 (by unfold Guard;decide)
  have b320 : Copied m a 28 s320.mem := by rw [m316]; exact b316
  obtain ⟨u324,s324,h324,p320,z320⟩ := writeReg h320 (by decide) (by decide) (shift 13 13 0xc .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode320 a.preset _ h320.board) (lantern_store_size.retireSll _ _ h320.agree h320.board 13 13 12) rfl 13 (by decide)
    (s320.reg 13 <<< 12) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h320.pc,h320.sp,rfl,rfl⟩)
  have x320 : s324.reg 13 = addr (14854945992036798464) := by rw [z320.value,x316];rfl
  have m320 := z320.mem
  have k324 := k320.put z320 (by unfold Guard;decide)
  have b324 : Copied m a 28 s324.mem := by rw [m320]; exact b320
  obtain ⟨u328,s328,h328,p324,z324⟩ := writeReg h324 (by decide) (by decide) (addi 13 13 1800)
    (by generalize a.preset = pr; cases pr <;> decide) (decode324 a.preset _ h324.board) (lantern_store_size.retireAddi _ _ h324.agree h324.board 13 13 1800) rfl 13 (by decide)
    (s324.reg 13 + (1800 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h324.pc,h324.sp,rfl,rfl⟩)
  have x324 : s328.reg 13 = addr (14854945992036800264) := by rw [z324.value,x320];rfl
  have m324 := z324.mem
  have k328 := k324.put z324 (by unfold Guard;decide)
  have b328 : Copied m a 28 s328.mem := by rw [m324]; exact b324
  obtain ⟨u332,s332,h332,p328,r328,wr328⟩ := storeOutput ha h328 (by decide) (by decide)
    13 12 224 (by generalize a.preset = pr; cases pr <;> decide) (decode328 a.preset _ h328.board)
    (he.wordFits (d:=28*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z324.other 12 (by decide),z320.other 12 (by decide),z316.other 12 (by decide),z312.other 12 (by decide),z308.other 12 (by decide),z304.other 12 (by decide),z300.other 12 (by decide),z296.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (224)).symm)
    (output (a:=a) (j:=28) (by decide)) (x:=14854945992036800264) x324 (by decide)
  have k332 : Held e s332 := fun d hd ne => (r328 _).trans (k328 d hd ne)
  have b332 := record b328 he (by decide) (by decide) wr328 (by rfl)
  exact ⟨_,
    _,
    h332,
    ((((((((p296.join p300).join p304).join p308).join p312).join p316).join p320).join p324).join p328),
    b332,
    k332,
    (by rw [r328 10, z324.other 10 (by decide), z320.other 10 (by decide), z316.other 10 (by decide), z312.other 10 (by decide), z308.other 10 (by decide), z304.other 10 (by decide), z300.other 10 (by decide), z296.other 10 (by decide), g10]),
    (by rw [r328 12, z324.other 12 (by decide), z320.other 12 (by decide), z316.other 12 (by decide), z312.other 12 (by decide), z308.other 12 (by decide), z304.other 12 (by decide), z300.other 12 (by decide), z296.other 12 (by decide), g12]),
    (by rw [r328 11, z324.other 11 (by decide), z320.other 11 (by decide), z316.other 11 (by decide), z312.other 11 (by decide), z308.other 11 (by decide), z304.other 11 (by decide), z300.other 11 (by decide), z296.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid

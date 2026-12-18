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

def log15 (e : Env) (a : Args) := [
    quiet e 360,
    quiet e 364,
    quiet e 368,
    quiet e 372,
    quiet e 376,
    quiet e 380,
    quiet e 384,
    rwEvent e 388 true (a.bid+30*8) 8,
    quiet e 392]

theorem run15 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 360 u s) (bank : Copied m a 30 s.mem)
    (keep : Held e s)
    (g12 : s.reg 12 = addr (a.bid)) :
    ∃ v t, Ready e a.preset 396 v t ∧
      Segment e u s v t (log15 e a) ∧
      Copied m a 31 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s360 := s
  have h360 : Ready e a.preset 360 u s360 := h
  have k360 : Held e s360 := keep
  have b360 : Copied m a 30 s360.mem := bank
  obtain ⟨u364,s364,h364,p360,z360⟩ := writeReg h360 (by decide) (by decide) (high 13 0x47495)
    (by generalize a.preset = pr; cases pr <;> decide) (decode360 a.preset _ h360.board) (lantern_validator_room.retireGpr h360.agree h360.board 4 _ 13 _ (run_UTYPE_LUI _ 0x47495 13)) rfl 13 (by decide)
    (((0x47495 : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h360.pc,h360.sp,rfl,rfl⟩)
  have x360 : s364.reg 13 = addr (1195986944) := by rw [z360.value];rfl
  have m360 := z360.mem
  have k364 := k360.put z360 (by unfold Guard;decide)
  have b364 : Copied m a 30 s364.mem := by rw [m360]; exact b360
  obtain ⟨u368,s368,h368,p364,z364⟩ := writeReg h364 (by decide) (by decide) (shift 13 13 0x4 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode364 a.preset _ h364.board) (lantern_store_size.retireSll _ _ h364.agree h364.board 13 13 4) rfl 13 (by decide)
    (s364.reg 13 <<< 4) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h364.pc,h364.sp,rfl,rfl⟩)
  have x364 : s368.reg 13 = addr (19135791104) := by rw [z364.value,x360];rfl
  have m364 := z364.mem
  have k368 := k364.put z364 (by unfold Guard;decide)
  have b368 : Copied m a 30 s368.mem := by rw [m364]; exact b364
  obtain ⟨u372,s372,h372,p368,z368⟩ := writeReg h368 (by decide) (by decide) (addi 13 13 4043)
    (by generalize a.preset = pr; cases pr <;> decide) (decode368 a.preset _ h368.board) (lantern_store_size.retireAddi _ _ h368.agree h368.board 13 13 4043) rfl 13 (by decide)
    (s368.reg 13 + (4043 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h368.pc,h368.sp,rfl,rfl⟩)
  have x368 : s372.reg 13 = addr (19135791051) := by rw [z368.value,x364];rfl
  have m368 := z368.mem
  have k372 := k368.put z368 (by unfold Guard;decide)
  have b372 : Copied m a 30 s372.mem := by rw [m368]; exact b368
  obtain ⟨u376,s376,h376,p372,z372⟩ := writeReg h372 (by decide) (by decide) (shift 13 13 0xd .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode372 a.preset _ h372.board) (lantern_store_size.retireSll _ _ h372.agree h372.board 13 13 13) rfl 13 (by decide)
    (s372.reg 13 <<< 13) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h372.pc,h372.sp,rfl,rfl⟩)
  have x372 : s376.reg 13 = addr (156760400289792) := by rw [z372.value,x368];rfl
  have m372 := z372.mem
  have k376 := k372.put z372 (by unfold Guard;decide)
  have b376 : Copied m a 30 s376.mem := by rw [m372]; exact b372
  obtain ⟨u380,s380,h380,p376,z376⟩ := writeReg h376 (by decide) (by decide) (addi 13 13 2561)
    (by generalize a.preset = pr; cases pr <;> decide) (decode376 a.preset _ h376.board) (lantern_store_size.retireAddi _ _ h376.agree h376.board 13 13 2561) rfl 13 (by decide)
    (s376.reg 13 + (2561 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h376.pc,h376.sp,rfl,rfl⟩)
  have x376 : s380.reg 13 = addr (156760400288257) := by rw [z376.value,x372];rfl
  have m376 := z376.mem
  have k380 := k376.put z376 (by unfold Guard;decide)
  have b380 : Copied m a 30 s380.mem := by rw [m376]; exact b376
  obtain ⟨u384,s384,h384,p380,z380⟩ := writeReg h380 (by decide) (by decide) (shift 13 13 0xe .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode380 a.preset _ h380.board) (lantern_store_size.retireSll _ _ h380.agree h380.board 13 13 14) rfl 13 (by decide)
    (s380.reg 13 <<< 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h380.pc,h380.sp,rfl,rfl⟩)
  have x380 : s384.reg 13 = addr (2568362398322802688) := by rw [z380.value,x376];rfl
  have m380 := z380.mem
  have k384 := k380.put z380 (by unfold Guard;decide)
  have b384 : Copied m a 30 s384.mem := by rw [m380]; exact b380
  obtain ⟨u388,s388,h388,p384,z384⟩ := writeReg h384 (by decide) (by decide) (addi 13 13 2295)
    (by generalize a.preset = pr; cases pr <;> decide) (decode384 a.preset _ h384.board) (lantern_store_size.retireAddi _ _ h384.agree h384.board 13 13 2295) rfl 13 (by decide)
    (s384.reg 13 + (2295 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h384.pc,h384.sp,rfl,rfl⟩)
  have x384 : s388.reg 13 = addr (2568362398322800887) := by rw [z384.value,x380];rfl
  have m384 := z384.mem
  have k388 := k384.put z384 (by unfold Guard;decide)
  have b388 : Copied m a 30 s388.mem := by rw [m384]; exact b384
  obtain ⟨u392,s392,h392,p388,r388,wr388⟩ := storeOutput ha h388 (by decide) (by decide)
    13 12 240 (by generalize a.preset = pr; cases pr <;> decide) (decode388 a.preset _ h388.board)
    (he.wordFits (d:=30*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z384.other 12 (by decide),z380.other 12 (by decide),z376.other 12 (by decide),z372.other 12 (by decide),z368.other 12 (by decide),z364.other 12 (by decide),z360.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (240)).symm)
    (output (a:=a) (j:=30) (by decide)) (x:=2568362398322800887) x384 (by decide)
  have k392 : Held e s392 := fun d hd ne => (r388 _).trans (k388 d hd ne)
  have b392 := record b388 he (by decide) (by decide) wr388 (by rfl)
  obtain ⟨u396,s396,h396,p392,z392⟩ := writeReg h392 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode392 a.preset _ h392.board) (lantern_store_size.retireAddi _ _ h392.agree h392.board 10 0 0) rfl 10 (by decide)
    (s392.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h392.pc,h392.sp,rfl,rfl⟩)
  have x392 : s396.reg 10 = addr (0) := by rw [z392.value];rfl
  have m392 := z392.mem
  have k396 := k392.put z392 (by unfold Guard;decide)
  have b396 : Copied m a 31 s396.mem := by rw [m392]; exact b392
  exact ⟨_,
    _,
    h396,
    ((((((((p360.join p364).join p368).join p372).join p376).join p380).join p384).join p388).join p392),
    b396,
    k396,
    x392⟩

end Lantern.Proofs.RISCV64.UpgradeBid

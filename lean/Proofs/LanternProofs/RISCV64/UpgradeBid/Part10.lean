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

def log10 (e : Env) (a : Args) := [
    quiet e 224,
    rwEvent e 228 true (a.bid+21*8) 8]

theorem run10 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 224 u s) (bank : Copied m a 21 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid))
    (g11 : s.reg 11 = addr (header a)) :
    ∃ v t, Ready e a.preset 232 v t ∧
      Segment e u s v t (log10 e a) ∧
      Copied m a 22 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s224 := s
  have h224 : Ready e a.preset 224 u s224 := h
  have k224 : Held e s224 := keep
  have b224 : Copied m a 21 s224.mem := bank
  obtain ⟨u228,s228,h228,p224,z224⟩ := writeReg h224 (by decide) (by decide) (addi 13 0 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode224 a.preset _ h224.board) (lantern_store_size.retireAddi _ _ h224.agree h224.board 13 0 4095) rfl 13 (by decide)
    (s224.reg 0 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
  have x224 : s228.reg 13 = addr (18446744073709551615) := by rw [z224.value,show s224.reg 0 = 0 from rfl];decide +kernel
  have m224 := z224.mem
  have k228 := k224.put z224 (by unfold Guard;decide)
  have b228 : Copied m a 21 s228.mem := by rw [m224]; exact b224
  obtain ⟨u232,s232,h232,p228,r228,wr228⟩ := storeOutput ha h228 (by decide) (by decide)
    13 12 168 (by generalize a.preset = pr; cases pr <;> decide) (decode228 a.preset _ h228.board)
    (he.wordFits (d:=21*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z224.other 12 (by decide),g12];exact (BitVec.ofNat_add _ (168)).symm)
    (output (a:=a) (j:=21) (by decide)) (x:=18446744073709551615) x224 (by decide)
  have k232 : Held e s232 := fun d hd ne => (r228 _).trans (k228 d hd ne)
  have b232 := record b228 he (by decide) (by decide) wr228 (by rfl)
  exact ⟨_,
    _,
    h232,
    (p224.join p228),
    b232,
    k232,
    (by rw [r228 10, z224.other 10 (by decide), g10]),
    (by rw [r228 12, z224.other 12 (by decide), g12]),
    (by rw [r228 11, z224.other 11 (by decide), g11])⟩

end Lantern.Proofs.RISCV64.UpgradeBid

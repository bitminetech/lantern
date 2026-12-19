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
def scaleLog (e : Env) (_a : Args) : List Event := [
    quiet e 172,
    quiet e 176,
    quiet e 180,
    quiet e 184,
    quiet e 188]


theorem runScale (_ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e a.preset 172 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (entryAt a a.count))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset 192 v t ∧
      Segment e u s v t (scaleLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (entryAt a a.count) ∧
      t.reg 16 = addr (a.count) ∧
      t.reg 28 = addr (header a) ∧
      t.reg 5 = addr (scaled a acc) ∧
      t.reg 14 = addr (10) := by
  let s172 := s
  have h172 : Ready e a.preset 172 u s172 := h
  have k172 : Held e s172 := keep
  have b172 : s172.mem = s.mem := rfl
  obtain ⟨u176,s176,h176,p172,z172⟩ := writeReg h172 (by decide) (by decide) (shift 17 17 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode172 a.preset _ h172.board) (lantern_store_size.retireSrl _ _ h172.agree h172.board 17 17 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 17 (by decide)
    (s172.reg 17 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  have x172 : s176.reg 17 = addr (unit a acc) := by rw [z172.value,g17,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by generalize a.preset = pr;cases pr <;> rfl,unitShift a small]
  have m172 := z172.mem
  have k176 := k172.put z172 (by unfold Guard;decide)
  have b176 : s176.mem = s.mem := by rw [m172]
  obtain ⟨u180,s180,h180,p176,z176⟩ := writeReg h176 (by decide) (by decide) (shift 5 17 1 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode176 a.preset _ h176.board) (lantern_store_size.retireSll _ _ h176.agree h176.board 5 17 1) rfl 5 (by decide)
    (s176.reg 17 <<< (1:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  have x176 : s180.reg 5 = addr (2*(unit a acc)) := by rw [z176.value,x172,leftShift,Nat.mul_comm]
  have m176 := z176.mem
  have k180 := k176.put z176 (by unfold Guard;decide)
  have b180 : s180.mem = s.mem := by rw [m176];exact b176
  obtain ⟨u184,s184,h184,p180,z180⟩ := writeReg h180 (by decide) (by decide) (shift 17 17 2 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode180 a.preset _ h180.board) (lantern_store_size.retireSll _ _ h180.agree h180.board 17 17 2) rfl 17 (by decide)
    (s180.reg 17 <<< (2:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  have x180 : s184.reg 17 = addr (4*(unit a acc)) := by rw [z180.value,z176.other 17 (by decide),x172,leftShift,Nat.mul_comm]
  have m180 := z180.mem
  have k184 := k180.put z180 (by unfold Guard;decide)
  have b184 : s184.mem = s.mem := by rw [m180];exact b180
  obtain ⟨u188,s188,h188,p184,z184⟩ := writeReg h184 (by decide) (by decide) (alu 5 5 17 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode184 a.preset _ h184.board) (lantern_store_size.retireAdd _ _ h184.agree h184.board 5 5 17) rfl 5 (by decide)
    (s184.reg 5 + s184.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  have x184 : s188.reg 5 = addr (scaled a acc) := by rw [z184.value,z180.other 5 (by decide),x176,x180];exact plusAddr (2*(unit a acc)) (4*(unit a acc)) (scaled a acc) (by unfold scaled;omega)
  have m184 := z184.mem
  have k188 := k184.put z184 (by unfold Guard;decide)
  have b188 : s188.mem = s.mem := by rw [m184];exact b184
  obtain ⟨u192,s192,h192,p188,z188⟩ := writeReg h188 (by decide) (by decide) (addi 14 0 10)
    (by generalize a.preset = pr; cases pr <;> decide) (decode188 a.preset _ h188.board) (lantern_store_size.retireAddi _ _ h188.agree h188.board 14 0 10) rfl 14 (by decide)
    (s188.reg 0 + (10 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h188.pc,h188.sp,rfl,rfl⟩)
  have x188 : s192.reg 14 = addr (10) := by rw [z188.value,show s188.reg 0 = 0 from rfl];rfl
  have m188 := z188.mem
  have k192 := k188.put z188 (by unfold Guard;decide)
  have b192 : s192.mem = s.mem := by rw [m188];exact b188
  exact ⟨_,
    _,
    h192,
    ((((p172.join p176).join p180).join p184).join p188),
    b192,
    k192,
    (by rw [z188.other 10 (by decide), z184.other 10 (by decide), z180.other 10 (by decide), z176.other 10 (by decide), z172.other 10 (by decide), g10]),
    (by rw [z188.other 13 (by decide), z184.other 13 (by decide), z180.other 13 (by decide), z176.other 13 (by decide), z172.other 13 (by decide), g13]),
    (by rw [z188.other 15 (by decide), z184.other 15 (by decide), z180.other 15 (by decide), z176.other 15 (by decide), z172.other 15 (by decide), g15]),
    (by rw [z188.other 16 (by decide), z184.other 16 (by decide), z180.other 16 (by decide), z176.other 16 (by decide), z172.other 16 (by decide), g16]),
    (by rw [z188.other 28 (by decide), z184.other 28 (by decide), z180.other 28 (by decide), z176.other 28 (by decide), z172.other 28 (by decide), g28]),
    (by rw [z188.other 5 (by decide), x184]),
    x188⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

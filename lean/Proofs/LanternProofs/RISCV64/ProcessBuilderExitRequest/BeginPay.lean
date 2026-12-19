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

def beginpayLog (e : Env) (_a : Args) (_idx : Nat) (_acc : Nat) : List Event := [
    quiet e 224,
    quiet e 228,
    quiet e 232,
    quiet e 236]


theorem runBeginPay (_ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.beginPay idx acc))
    (_orig : s.mem = m)
    (h : Ready e a.preset 224 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.config))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset 240 v t ∧
      Segment e u s v t (beginpayLog e a idx acc) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (payBase a+56*0) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (length a-0) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (acc) := by
  let s224 := s
  have h224 : Ready e a.preset 224 u s224 := h
  have k224 : Held e s224 := keep
  have b224 : s224.mem = s.mem := rfl
  obtain ⟨hi,small⟩ := hp
  unfold cap at small
  obtain ⟨u228,s228,h228,p224,z224⟩ := writeReg h224 (by decide) (by decide) (high 11 (if a.preset = .mainnet then 669 else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode224 a.preset _ h224.board) (lantern_validator_room.retireGpr h224.agree h224.board 4 _ 11 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 669 else 3) 11)) rfl 11 (by decide)
    ((((if a.preset = .mainnet then 669 else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
  have x224 : s228.reg 11 = addr ((((if a.preset = .mainnet then 669 else 3) : BitVec 20).toNat * 4096)) := by rw [z224.value];generalize a.preset = pr;cases pr <;> rfl
  have m224 := z224.mem
  have k228 := k224.put z224 (by unfold Guard;decide)
  have b228 : s228.mem = s.mem := by rw [m224]
  obtain ⟨u232,s232,h232,p228,z228⟩ := writeReg h228 (by decide) (by decide) (addi 11 11 (if a.preset = .mainnet then 2320 else 2456))
    (by generalize a.preset = pr; cases pr <;> decide) (decode228 a.preset _ h228.board) (lantern_store_size.retireAddi _ _ h228.agree h228.board 11 11 (if a.preset = .mainnet then 2320 else 2456)) rfl 11 (by decide)
    (s228.reg 11 + ((if a.preset = .mainnet then 2320 else 2456) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)
  have x228 : s232.reg 11 = addr (GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset a.preset) := by rw [z228.value,x224];generalize a.preset = pr;cases pr <;> rfl
  have m228 := z228.mem
  have k232 := k228.put z228 (by unfold Guard;decide)
  have b232 : s232.mem = s.mem := by rw [m228];exact b228
  obtain ⟨u236,s236,h236,p232,z232⟩ := writeReg h232 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode232 a.preset _ h232.board) (lantern_store_size.retireAdd _ _ h232.agree h232.board 11 10 11) rfl 11 (by decide)
    (s232.reg 10 + s232.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h232.pc,h232.sp,rfl,rfl⟩)
  have x232 : s236.reg 11 = addr (a.state+GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset a.preset) := by rw [z232.value,z228.other 10 (by decide),z224.other 10 (by decide),g10,x228];exact (plusAddr _ _ _ rfl)
  have m232 := z232.mem
  have k236 := k232.put z232 (by unfold Guard;decide)
  have b236 : s236.mem = s.mem := by rw [m232];exact b232
  obtain ⟨u240,s240,h240,p236,z236⟩ := writeReg h236 (by decide) (by decide) (addi 13 0 (if a.preset = .mainnet then 64 else 16))
    (by generalize a.preset = pr; cases pr <;> decide) (decode236 a.preset _ h236.board) (lantern_store_size.retireAddi _ _ h236.agree h236.board 13 0 (if a.preset = .mainnet then 64 else 16)) rfl 13 (by decide)
    (s236.reg 0 + ((if a.preset = .mainnet then 64 else 16) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  have x236 : s240.reg 13 = addr (length a) := by rw [z236.value,show s236.reg 0 = 0 from rfl];unfold length cfg;generalize a.preset = pr;cases pr <;> rfl
  have m236 := z236.mem
  have k240 := k236.put z236 (by unfold Guard;decide)
  have b240 : s240.mem = s.mem := by rw [m236];exact b236
  exact ⟨_,
    _,
    h240,
    (((p224.join p228).join p232).join p236),
    b240,
    k240,
    (by rw [z236.other 10 (by decide), z232.other 10 (by decide), z228.other 10 (by decide), z224.other 10 (by decide), g10]),
    (by rw [z236.other 11 (by decide),x232];rfl),
    (by rw [z236.other 12 (by decide), z232.other 12 (by decide), z228.other 12 (by decide), z224.other 12 (by decide), g12]),
    x236,
    (by rw [z236.other 14 (by decide), z232.other 14 (by decide), z228.other 14 (by decide), z224.other 14 (by decide), g14]),
    (by rw [z236.other 15 (by decide), z232.other 15 (by decide), z228.other 15 (by decide), z224.other 15 (by decide), g15]),
    (by rw [z236.other 16 (by decide), z232.other 16 (by decide), z228.other 16 (by decide), z224.other 16 (by decide), g16]),
    (by rw [z236.other 17 (by decide), z232.other 17 (by decide), z228.other 17 (by decide), z224.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

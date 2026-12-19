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
def scratchLog (e : Env) (a : Args) : List Event := [
    quiet e 52,
    quiet e 56,
    quiet e 60,
    quiet e 64,
    rwEvent e 68 false (field a+8) 8,
    quiet e 72,
    quiet e 76,
    rwEvent e 80 false (a.scratch) 8,
    quiet e 84]


theorem runScratch (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 52 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (used a))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g12 : s.reg 12 = addr (a.scratch)) :
    ∃ v t, Ready e a.preset (if a.capacity < need a then 356 else 88) v t ∧
      Segment e u s v t (scratchLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (entryAt a a.count) ∧
      t.reg 16 = addr (a.count) ∧
      t.reg 28 = addr (header a) ∧
      t.reg 14 = addr (a.validators) ∧
      t.reg 7 = addr (field a) := by
  let s52 := s
  have h52 : Ready e a.preset 52 u s52 := h
  have k52 : Held e s52 := keep
  have b52 : s52.mem = s.mem := rfl
  obtain ⟨u56,s56,h56,p52,z52⟩ := writeReg h52 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode52 a.preset _ h52.board) (lantern_store_size.retireAdd _ _ h52.agree h52.board 15 10 15) rfl 15 (by decide)
    (s52.reg 10 + s52.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have x52 : s56.reg 15 = addr (entryAt a a.count) := by rw [z52.value,g10,g15];exact plusAddr (a.state) (used a) (entryAt a a.count) (by unfold entryAt used;omega)
  have m52 := z52.mem
  have k56 := k52.put z52 (by unfold Guard;decide)
  have b56 : s56.mem = s.mem := by rw [m52]
  obtain ⟨u60,s60,h60,p56,z56⟩ := writeReg h56 (by decide) (by decide) (high 7 (if a.preset = .mainnet then 128 else 1))
    (by generalize a.preset = pr; cases pr <;> decide) (decode56 a.preset _ h56.board) (lantern_validator_room.retireGpr h56.agree h56.board 4 _ 7 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 128 else 1) 7)) rfl 7 (by decide)
    ((((if a.preset = .mainnet then 128 else 1) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have x56 : s60.reg 7 = addr ((((if a.preset = .mainnet then 128 else 1) : BitVec 20).toNat * 4096)) := by rw [z56.value];generalize a.preset = pr;cases pr <;> rfl
  have m56 := z56.mem
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : s60.mem = s.mem := by rw [m56];exact b56
  obtain ⟨u64,s64,h64,p60,z60⟩ := writeReg h60 (by decide) (by decide) (addi 7 7 296)
    (by generalize a.preset = pr; cases pr <;> decide) (decode60 a.preset _ h60.board) (lantern_store_size.retireAddi _ _ h60.agree h60.board 7 7 296) rfl 7 (by decide)
    (s60.reg 7 + (296 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have x60 : s64.reg 7 = addr (GetTotalActiveBalance.validatorsOffset a.preset) := by rw [z60.value,x56];generalize a.preset = pr;cases pr <;> rfl
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : s64.mem = s.mem := by rw [m60];exact b60
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by decide) (by decide) (alu 7 10 7 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode64 a.preset _ h64.board) (lantern_store_size.retireAdd _ _ h64.agree h64.board 7 10 7) rfl 7 (by decide)
    (s64.reg 10 + s64.reg 7) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have x64 : s68.reg 7 = addr (field a) := by rw [z64.value,z60.other 10 (by decide),z56.other 10 (by decide),z52.other 10 (by decide),g10,x60];exact plusAddr (a.state) (GetTotalActiveBalance.validatorsOffset a.preset) (field a) (by unfold field;omega)
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : s68.mem = s.mem := by rw [m64];exact b64
  obtain ⟨u72,s72,h72,p68,z68⟩ := load8 h68 (by decide) (by decide)
    14 (by decide) 7 8 (by generalize a.preset = pr; cases pr <;> decide) (decode68 a.preset _ h68.board) (field a+8) (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=8) (by decide)).rd q hq))
    (by rw [x64];apply plusAddr (y:=8);omega)
  have x68 : s72.reg 14 = addr (a.validators) :=
    z68.value.trans (congrArg addr (show readLE s68.mem (field a+8) 8 = a.validators from by rw [b68,orig];exact he.countValidators))
  have m68 := z68.mem
  have k72 := k68.put z68 (by unfold Guard;decide)
  have b72 : s72.mem = s.mem := by rw [m68];exact b68
  obtain ⟨u76,s76,h76,p72,z72⟩ := writeReg h72 (by decide) (by decide) (shift 5 14 3 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board) (lantern_store_size.retireSll _ _ h72.agree h72.board 5 14 3) rfl 5 (by decide)
    (s72.reg 14 <<< (3:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have x72 : s76.reg 5 = addr (8*(a.validators)) := by rw [z72.value,x68,leftShift,Nat.mul_comm]
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = s.mem := by rw [m72];exact b72
  obtain ⟨u80,s80,h80,p76,z76⟩ := writeReg h76 (by decide) (by decide) (addi 5 5 32)
    (by generalize a.preset = pr; cases pr <;> decide) (decode76 a.preset _ h76.board) (lantern_store_size.retireAddi _ _ h76.agree h76.board 5 5 32) rfl 5 (by decide)
    (s76.reg 5 + (32 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have x76 : s80.reg 5 = addr (need a) := by rw [z76.value,x72];exact plusAddr (8*(a.validators)) (32) (need a) (by unfold need;omega)
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : s80.mem = s.mem := by rw [m76];exact b76
  obtain ⟨u84,s84,h84,p80,z80⟩ := load8 h80 (by decide) (by decide)
    17 (by decide) 12 0 (by generalize a.preset = pr; cases pr <;> decide) (decode80 a.preset _ h80.board) (a.scratch) (scratchSpan he).fit (scratchSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((scratchSpan he).rd q hq))
    (by rw [z76.other 12 (by decide),z72.other 12 (by decide),z68.other 12 (by decide),z64.other 12 (by decide),z60.other 12 (by decide),z56.other 12 (by decide),z52.other 12 (by decide),g12];exact BitVec.add_zero _)
  have x80 : s84.reg 17 = addr (a.capacity) :=
    z80.value.trans (congrArg addr (show readLE s80.mem (a.scratch) 8 = a.capacity from by rw [b80,orig];exact he.capacity))
  have m80 := z80.mem
  have k84 := k80.put z80 (by unfold Guard;decide)
  have b84 : s84.mem = s.mem := by rw [m80];exact b80
  obtain ⟨u88,s88,h88,p84,m84,r84⟩ := jump84 h84 (a.capacity < need a) (by rw [x80,z80.other 5 (by decide),x76,addrVal (capLt he),addrVal (needLt he)])
  have k88 : Held e s88 := fun d hd ne => (r84 _).trans (k84 d hd ne)
  have b88 : s88.mem = s.mem := by rw [m84];exact b84
  exact ⟨_,
    _,
    h88,
    ((((((((p52.join p56).join p60).join p64).join p68).join p72).join p76).join p80).join p84),
    b88,
    k88,
    (by rw [r84 10, z80.other 10 (by decide), z76.other 10 (by decide), z72.other 10 (by decide), z68.other 10 (by decide), z64.other 10 (by decide), z60.other 10 (by decide), z56.other 10 (by decide), z52.other 10 (by decide), g10]),
    (by rw [r84 13, z80.other 13 (by decide), z76.other 13 (by decide), z72.other 13 (by decide), z68.other 13 (by decide), z64.other 13 (by decide), z60.other 13 (by decide), z56.other 13 (by decide), z52.other 13 (by decide), g13]),
    (by rw [r84 15, z80.other 15 (by decide), z76.other 15 (by decide), z72.other 15 (by decide), z68.other 15 (by decide), z64.other 15 (by decide), z60.other 15 (by decide), z56.other 15 (by decide), x52]),
    (by rw [r84 16, z80.other 16 (by decide), z76.other 16 (by decide), z72.other 16 (by decide), z68.other 16 (by decide), z64.other 16 (by decide), z60.other 16 (by decide), z56.other 16 (by decide), z52.other 16 (by decide), g16]),
    (by rw [r84 28, z80.other 28 (by decide), z76.other 28 (by decide), z72.other 28 (by decide), z68.other 28 (by decide), z64.other 28 (by decide), z60.other 28 (by decide), z56.other 28 (by decide), z52.other 28 (by decide), g28]),
    (by rw [r84 14, z80.other 14 (by decide), z76.other 14 (by decide), z72.other 14 (by decide), x68]),
    (by rw [r84 7, z80.other 7 (by decide), z76.other 7 (by decide), z72.other 7 (by decide), z68.other 7 (by decide), x64])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

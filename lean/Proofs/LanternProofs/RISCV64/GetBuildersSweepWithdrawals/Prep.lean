import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuildersSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def prepLog (e : Env) (a : Args) : List Event := [
    quiet e 56,
    quiet e 60,
    quiet e 64,
    rwEvent e 68 false (field a+16) 8,
    rwEvent e 72 false (field a+8) 8,
    quiet e 76,
    rwEvent e 80 false (a.state+48) 8,
    quiet e 84]


theorem runPrep (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.preset 56 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a)) :
    ∃ v t, Ready e a.preset 88 v t ∧
      Segment e u s v t (prepLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.builders) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (a.start) := by
  let s56 := s
  have h56 : Ready e a.preset 56 u s56 := h
  have k56 : Held e s56 := keep
  have b56 : s56.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u60,s60,h60,p56,z56⟩ := writeReg h56 (by decide) (by decide) (high 6 (if a.preset = .mainnet then 0x29c else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode56 a.preset _ h56.board) (lantern_validator_room.retireGpr h56.agree h56.board 4 _ 6 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 0x29c else 3) 6)) rfl 6 (by decide)
    ((((if a.preset = .mainnet then 0x29c else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have x56 : s60.reg 6 = addr (if a.preset = .mainnet then 0x29c000 else 0x3000) := by rw [z56.value];cases a.preset <;> rfl
  have m56 := z56.mem
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : s60.mem = s.mem := by rw [m56]
  obtain ⟨u64,s64,h64,p60,z60⟩ := writeReg h60 (by decide) (by decide) (addi 6 6 (if a.preset = .mainnet then 1272 else 2424))
    (by generalize a.preset = pr; cases pr <;> decide) (decode60 a.preset _ h60.board) (lantern_store_size.retireAddi _ _ h60.agree h60.board 6 6 (if a.preset = .mainnet then 1272 else 2424)) rfl 6 (by decide)
    (s60.reg 6 + ((if a.preset = .mainnet then 1272 else 2424) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have x60 : s64.reg 6 = addr (buildersOffset a.preset) := by rw [z60.value,x56];cases a.preset <;> rfl
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : s64.mem = s.mem := by rw [m60];exact b60
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by decide) (by decide) (alu 6 10 6 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode64 a.preset _ h64.board) (lantern_store_size.retireAdd _ _ h64.agree h64.board 6 10 6) rfl 6 (by decide)
    (s64.reg 10 + s64.reg 6) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have x64 : s68.reg 6 = addr (field a) := by rw [z64.value,z60.other 10 (by decide),z56.other 10 (by decide),g10,x60];exact (BitVec.ofNat_add (a.state) (buildersOffset a.preset)).symm
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : s68.mem = s.mem := by rw [m64];exact b64
  obtain ⟨u72,s72,h72,p68,z68⟩ := load8 h68 (by decide) (by decide)
    15 (by decide) 6 16 (by generalize a.preset = pr; cases pr <;> decide) (decode68 a.preset _ h68.board) (field a+16) (fieldSpan he (off:=16) (by decide) (by decide)).fit (fieldSpan he (off:=16) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=16) (by decide) (by decide)).rd q hq))
    (by rw [x64];exact (BitVec.ofNat_add (field a) 16).symm)
  have x68 : s72.reg 15 = addr (a.start) :=
    z68.value.trans (congrArg addr (show readLE s68.mem (field a+16) 8 = a.start from by rw [b68];exact (read.read he (fieldSpan he (off:=16) (by decide) (by decide)).toInput).trans he.cursor))
  have m68 := z68.mem
  have k72 := k68.put z68 (by unfold Guard;decide)
  have b72 : s72.mem = s.mem := by rw [m68];exact b68
  obtain ⟨u76,s76,h76,p72,z72⟩ := load8 h72 (by decide) (by decide)
    7 (by decide) 6 8 (by generalize a.preset = pr; cases pr <;> decide) (decode72 a.preset _ h72.board) (field a+8) (fieldSpan he (off:=8) (by decide) (by decide)).fit (fieldSpan he (off:=8) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=8) (by decide) (by decide)).rd q hq))
    (by rw [z68.other 6 (by decide),x64];exact (BitVec.ofNat_add (field a) 8).symm)
  have x72 : s76.reg 7 = addr (a.builders) :=
    z72.value.trans (congrArg addr (show readLE s72.mem (field a+8) 8 = a.builders from by rw [b72];exact (read.read he (fieldSpan he (off:=8) (by decide) (by decide)).toInput).trans he.length))
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = s.mem := by rw [m72];exact b72
  obtain ⟨u80,s80,h80,p76,z76⟩ := writeReg h76 (by decide) (by decide) ((if a.preset = .mainnet then high 29 4 else addi 29 0 16))
    (by generalize a.preset = pr; cases pr <;> decide) (decode76 a.preset _ h76.board) (by split;exact lantern_validator_room.retireGpr h76.agree h76.board 4 _ 29 _ (run_UTYPE_LUI _ 4 29);exact lantern_store_size.retireAddi _ _ h76.agree h76.board 29 0 16) (by split <;> rfl) 29 (by decide)
    (addr (if a.preset = .mainnet then 16384 else 16)) (by split <;> rfl) (by rfl) (ds:=[]) (by split <;> exact (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩))
  have x76 : s80.reg 29 = addr (maximum a) := by rw [z76.value];unfold maximum;cases a.preset <;> rfl
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : s80.mem = s.mem := by rw [m76];exact b76
  obtain ⟨u84,s84,h84,p80,z80⟩ := load8 h80 (by decide) (by decide)
    30 (by decide) 10 48 (by generalize a.preset = pr; cases pr <;> decide) (decode80 a.preset _ h80.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [z76.other 10 (by decide),z72.other 10 (by decide),z68.other 10 (by decide),z64.other 10 (by decide),z60.other 10 (by decide),z56.other 10 (by decide),g10];exact (BitVec.ofNat_add (a.state) 48).symm)
  have x80 : s84.reg 30 = addr (a.slot) :=
    z80.value.trans (congrArg addr (show readLE s80.mem (a.state+48) 8 = a.slot from by rw [b80];exact (read.read he (slotSpan he).toInput).trans he.clock))
  have m80 := z80.mem
  have k84 := k80.put z80 (by unfold Guard;decide)
  have b84 : s84.mem = s.mem := by rw [m80];exact b80
  obtain ⟨u88,s88,h88,p84,z84⟩ := writeReg h84 (by decide) (by decide) (shift 30 30 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode84 a.preset _ h84.board) (lantern_store_size.retireSrl _ _ h84.agree h84.board 30 30 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 30 (by decide)
    (s84.reg 30 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have x84 : s88.reg 30 = addr (epoch a) := by rw [z84.value,x80,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by cases a.preset <;> rfl,clockShift he]
  have m84 := z84.mem
  have k88 := k84.put z84 (by unfold Guard;decide)
  have b88 : s88.mem = s.mem := by rw [m84];exact b84
  exact ⟨_,
    _,
    h88,
    (((((((p56.join p60).join p64).join p68).join p72).join p76).join p80).join p84),
    b88,
    k88,
    (by rw [z84.other 10 (by decide), z80.other 10 (by decide), z76.other 10 (by decide), z72.other 10 (by decide), z68.other 10 (by decide), z64.other 10 (by decide), z60.other 10 (by decide), z56.other 10 (by decide), g10]),
    (by rw [z84.other 12 (by decide), z80.other 12 (by decide), z76.other 12 (by decide), z72.other 12 (by decide), z68.other 12 (by decide), z64.other 12 (by decide), z60.other 12 (by decide), z56.other 12 (by decide), g12]),
    (by rw [z84.other 14 (by decide), z80.other 14 (by decide), z76.other 14 (by decide), z72.other 14 (by decide), z68.other 14 (by decide), z64.other 14 (by decide), z60.other 14 (by decide), z56.other 14 (by decide), g14]),
    (by rw [z84.other 28 (by decide), z80.other 28 (by decide), z76.other 28 (by decide), z72.other 28 (by decide), z68.other 28 (by decide), z64.other 28 (by decide), z60.other 28 (by decide), z56.other 28 (by decide), g28]),
    (by rw [z84.other 31 (by decide), z80.other 31 (by decide), z76.other 31 (by decide), z72.other 31 (by decide), z68.other 31 (by decide), z64.other 31 (by decide), z60.other 31 (by decide), z56.other 31 (by decide), g31]),
    (by rw [z84.other 6 (by decide), z80.other 6 (by decide), z76.other 6 (by decide), z72.other 6 (by decide), z68.other 6 (by decide), x64]),
    (by rw [z84.other 7 (by decide), z80.other 7 (by decide), z76.other 7 (by decide), x72]),
    (by rw [z84.other 29 (by decide), z80.other 29 (by decide), x76]),
    x84,
    (by rw [z84.other 15 (by decide), z80.other 15 (by decide), z76.other 15 (by decide), z72.other 15 (by decide), x68])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals

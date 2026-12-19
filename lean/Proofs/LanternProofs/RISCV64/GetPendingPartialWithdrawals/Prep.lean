import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetPendingPartialWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def prepLog (e : Env) (a : Args) : List Event := [
    quiet e 56,
    quiet e 60,
    quiet e 64,
    quiet e 68,
    quiet e 72,
    quiet e 76,
    rwEvent e 80 false (cursorAddr a+8) 8,
    rwEvent e 84 false (cursorAddr a) 8,
    quiet e 88,
    rwEvent e 92 false (field a+8) 8,
    rwEvent e 96 false (a.state+48) 8,
    quiet e 100]


theorem runPrep (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 56 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a)) :
    ∃ v t, Ready e a.mode 104 v t ∧
      Segment e u s v t (prepLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.validators) ∧
      t.reg 29 = addr (a.queued) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (pending a 0) := by
  let s56 := s
  have h56 : Ready e a.mode 56 u s56 := h
  have k56 : Held e s56 := keep
  have b56 : s56.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u60,s60,h60,p56,z56⟩ := writeReg h56 (by decide) (by decide) (high 6 (if a.mode.preset = .mainnet then 128 else 1))
    (by generalize a.mode = pr; cases pr <;> decide) (decode56 a.mode _ h56.board) (lantern_validator_room.retireGpr h56.agree h56.board 4 _ 6 _ (run_UTYPE_LUI _ (if a.mode.preset = .mainnet then 128 else 1) 6)) rfl 6 (by decide)
    ((((if a.mode.preset = .mainnet then 128 else 1) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have x56 : s60.reg 6 = addr (if a.preset = .mainnet then 0x80000 else 0x1000) := by rw [z56.value];rw [modePreset];cases a.preset <;> rfl
  have m56 := z56.mem
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : s60.mem = s.mem := by rw [m56]
  obtain ⟨u64,s64,h64,p60,z60⟩ := writeReg h60 (by decide) (by decide) (addi 6 6 296)
    (by generalize a.mode = pr; cases pr <;> decide) (decode60 a.mode _ h60.board) (lantern_store_size.retireAddi _ _ h60.agree h60.board 6 6 296) rfl 6 (by decide)
    (s60.reg 6 + (296 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  have x60 : s64.reg 6 = addr (validatorsOffset a.preset) := by rw [z60.value,x56];cases a.preset <;> rfl
  have m60 := z60.mem
  have k64 := k60.put z60 (by unfold Guard;decide)
  have b64 : s64.mem = s.mem := by rw [m60];exact b60
  obtain ⟨u68,s68,h68,p64,z64⟩ := writeReg h64 (by decide) (by decide) (alu 6 10 6 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode64 a.mode _ h64.board) (lantern_store_size.retireAdd _ _ h64.agree h64.board 6 10 6) rfl 6 (by decide)
    (s64.reg 10 + s64.reg 6) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have x64 : s68.reg 6 = addr (field a) := by rw [z64.value,z60.other 10 (by decide),z56.other 10 (by decide),g10,x60];exact (BitVec.ofNat_add (a.state) (validatorsOffset a.preset)).symm
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : s68.mem = s.mem := by rw [m64];exact b64
  obtain ⟨u72,s72,h72,p68,z68⟩ := writeReg h68 (by decide) (by decide) (high 15 (if a.mode.preset = .mainnet then 668 else 3))
    (by generalize a.mode = pr; cases pr <;> decide) (decode68 a.mode _ h68.board) (lantern_validator_room.retireGpr h68.agree h68.board 4 _ 15 _ (run_UTYPE_LUI _ (if a.mode.preset = .mainnet then 668 else 3) 15)) rfl 15 (by decide)
    ((((if a.mode.preset = .mainnet then 668 else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have x68 : s72.reg 15 = addr (if a.preset = .mainnet then 0x29c000 else 0x3000) := by rw [z68.value];rw [modePreset];cases a.preset <;> rfl
  have m68 := z68.mem
  have k72 := k68.put z68 (by unfold Guard;decide)
  have b72 : s72.mem = s.mem := by rw [m68];exact b68
  obtain ⟨u76,s76,h76,p72,z72⟩ := writeReg h72 (by decide) (by decide) (addi 15 15 (match a.mode with | .modern => 712 | .gloas => 728 | .modernMin => 2248 | .gloasMin => 2264))
    (by generalize a.mode = pr; cases pr <;> decide) (decode72 a.mode _ h72.board) (lantern_store_size.retireAddi _ _ h72.agree h72.board 15 15 (match a.mode with | .modern => 712 | .gloas => 728 | .modernMin => 2248 | .gloasMin => 2264)) rfl 15 (by decide)
    (s72.reg 15 + ((match a.mode with | .modern => 712 | .gloas => 728 | .modernMin => 2248 | .gloasMin => 2264) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have x72 : s76.reg 15 = addr (cursorOffset a.preset a.era) := by rw [z72.value,x68];unfold Args.mode;cases a.preset <;> cases a.era <;> rfl
  have m72 := z72.mem
  have k76 := k72.put z72 (by unfold Guard;decide)
  have b76 : s76.mem = s.mem := by rw [m72];exact b72
  obtain ⟨u80,s80,h80,p76,z76⟩ := writeReg h76 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode76 a.mode _ h76.board) (lantern_store_size.retireAdd _ _ h76.agree h76.board 15 10 15) rfl 15 (by decide)
    (s76.reg 10 + s76.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h76.pc,h76.sp,rfl,rfl⟩)
  have x76 : s80.reg 15 = addr (cursorAddr a) := by rw [z76.value,z72.other 10 (by decide),z68.other 10 (by decide),z64.other 10 (by decide),z60.other 10 (by decide),z56.other 10 (by decide),g10,x72];exact (BitVec.ofNat_add (a.state) (cursorOffset a.preset a.era)).symm
  have m76 := z76.mem
  have k80 := k76.put z76 (by unfold Guard;decide)
  have b80 : s80.mem = s.mem := by rw [m76];exact b76
  obtain ⟨u84,s84,h84,p80,z80⟩ := load8 h80 (by decide) (by decide)
    29 (by decide) 15 8 (by generalize a.mode = pr; cases pr <;> decide) (decode80 a.mode _ h80.board) (cursorAddr a+8) (cursorSpan he (off:=8) (by decide) (by decide)).fit (cursorSpan he (off:=8) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cursorSpan he (off:=8) (by decide) (by decide)).rd q hq))
    (by rw [x76];exact (BitVec.ofNat_add (cursorAddr a) 8).symm)
  have x80 : s84.reg 29 = addr (a.queued) :=
    z80.value.trans (congrArg addr (show readLE s80.mem (cursorAddr a+8) 8 = a.queued from by rw [b80];exact (read.read he (cursorSpan he (off:=8) (by decide) (by decide)).toInput).trans he.count))
  have m80 := z80.mem
  have k84 := k80.put z80 (by unfold Guard;decide)
  have b84 : s84.mem = s.mem := by rw [m80];exact b80
  obtain ⟨u88,s88,h88,p84,z84⟩ := load8 h84 (by decide) (by decide)
    15 (by decide) 15 0 (by generalize a.mode = pr; cases pr <;> decide) (decode84 a.mode _ h84.board) (cursorAddr a) (cursorSpan he (off:=0) (by decide) (by decide)).fit (cursorSpan he (off:=0) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cursorSpan he (off:=0) (by decide) (by decide)).rd q hq))
    (by rw [z80.other 15 (by decide),x76];exact BitVec.add_zero _)
  have x84 : s88.reg 15 = addr (a.start) :=
    z84.value.trans (congrArg addr (show readLE s84.mem (cursorAddr a) 8 = a.start from by rw [b84];exact (read.read he (cursorSpan he (off:=0) (by decide) (by decide)).toInput).trans he.cursor))
  have m84 := z84.mem
  have k88 := k84.put z84 (by unfold Guard;decide)
  have b88 : s88.mem = s.mem := by rw [m84];exact b84
  obtain ⟨u92,s92,h92,p88,z88⟩ := writeReg h88 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode88 a.mode _ h88.board) (lantern_store_size.retireAdd _ _ h88.agree h88.board 15 10 15) rfl 15 (by decide)
    (s88.reg 10 + s88.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have x88 : s92.reg 15 = addr (pending a 0) := by rw [z88.value,z84.other 10 (by decide),z80.other 10 (by decide),z76.other 10 (by decide),z72.other 10 (by decide),z68.other 10 (by decide),z64.other 10 (by decide),z60.other 10 (by decide),z56.other 10 (by decide),g10,x84];exact (BitVec.ofNat_add (a.state) (a.start)).symm
  have m88 := z88.mem
  have k92 := k88.put z88 (by unfold Guard;decide)
  have b92 : s92.mem = s.mem := by rw [m88];exact b88
  obtain ⟨u96,s96,h96,p92,z92⟩ := load8 h92 (by decide) (by decide)
    7 (by decide) 6 8 (by generalize a.mode = pr; cases pr <;> decide) (decode92 a.mode _ h92.board) (field a+8) (fieldSpan he (off:=8) (by decide) (by decide)).fit (fieldSpan he (off:=8) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=8) (by decide) (by decide)).rd q hq))
    (by rw [z88.other 6 (by decide),z84.other 6 (by decide),z80.other 6 (by decide),z76.other 6 (by decide),z72.other 6 (by decide),z68.other 6 (by decide),x64];exact (BitVec.ofNat_add (field a) 8).symm)
  have x92 : s96.reg 7 = addr (a.validators) :=
    z92.value.trans (congrArg addr (show readLE s92.mem (field a+8) 8 = a.validators from by rw [b92];exact (read.read he (fieldSpan he (off:=8) (by decide) (by decide)).toInput).trans he.length))
  have m92 := z92.mem
  have k96 := k92.put z92 (by unfold Guard;decide)
  have b96 : s96.mem = s.mem := by rw [m92];exact b92
  obtain ⟨u100,s100,h100,p96,z96⟩ := load8 h96 (by decide) (by decide)
    30 (by decide) 10 48 (by generalize a.mode = pr; cases pr <;> decide) (decode96 a.mode _ h96.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [z92.other 10 (by decide),z88.other 10 (by decide),z84.other 10 (by decide),z80.other 10 (by decide),z76.other 10 (by decide),z72.other 10 (by decide),z68.other 10 (by decide),z64.other 10 (by decide),z60.other 10 (by decide),z56.other 10 (by decide),g10];exact (BitVec.ofNat_add (a.state) 48).symm)
  have x96 : s100.reg 30 = addr (a.slot) :=
    z96.value.trans (congrArg addr (show readLE s96.mem (a.state+48) 8 = a.slot from by rw [b96];exact (read.read he (slotSpan he).toInput).trans he.clock))
  have m96 := z96.mem
  have k100 := k96.put z96 (by unfold Guard;decide)
  have b100 : s100.mem = s.mem := by rw [m96];exact b96
  obtain ⟨u104,s104,h104,p100,z100⟩ := writeReg h100 (by decide) (by decide) (shift 30 30 (if a.mode.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode100 a.mode _ h100.board) (lantern_store_size.retireSrl _ _ h100.agree h100.board 30 30 ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 30 (by decide)
    (s100.reg 30 >>> ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  have x100 : s104.reg 30 = addr (epoch a) := by rw [z100.value,x96,show ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by rw [modePreset];cases a.preset <;> rfl,clockShift he]
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : s104.mem = s.mem := by rw [m100];exact b100
  exact ⟨_,
    _,
    h104,
    (((((((((((p56.join p60).join p64).join p68).join p72).join p76).join p80).join p84).join p88).join p92).join p96).join p100),
    b104,
    k104,
    (by rw [z100.other 10 (by decide), z96.other 10 (by decide), z92.other 10 (by decide), z88.other 10 (by decide), z84.other 10 (by decide), z80.other 10 (by decide), z76.other 10 (by decide), z72.other 10 (by decide), z68.other 10 (by decide), z64.other 10 (by decide), z60.other 10 (by decide), z56.other 10 (by decide), g10]),
    (by rw [z100.other 12 (by decide), z96.other 12 (by decide), z92.other 12 (by decide), z88.other 12 (by decide), z84.other 12 (by decide), z80.other 12 (by decide), z76.other 12 (by decide), z72.other 12 (by decide), z68.other 12 (by decide), z64.other 12 (by decide), z60.other 12 (by decide), z56.other 12 (by decide), g12]),
    (by rw [z100.other 14 (by decide), z96.other 14 (by decide), z92.other 14 (by decide), z88.other 14 (by decide), z84.other 14 (by decide), z80.other 14 (by decide), z76.other 14 (by decide), z72.other 14 (by decide), z68.other 14 (by decide), z64.other 14 (by decide), z60.other 14 (by decide), z56.other 14 (by decide), g14]),
    (by rw [z100.other 28 (by decide), z96.other 28 (by decide), z92.other 28 (by decide), z88.other 28 (by decide), z84.other 28 (by decide), z80.other 28 (by decide), z76.other 28 (by decide), z72.other 28 (by decide), z68.other 28 (by decide), z64.other 28 (by decide), z60.other 28 (by decide), z56.other 28 (by decide), g28]),
    (by rw [z100.other 31 (by decide), z96.other 31 (by decide), z92.other 31 (by decide), z88.other 31 (by decide), z84.other 31 (by decide), z80.other 31 (by decide), z76.other 31 (by decide), z72.other 31 (by decide), z68.other 31 (by decide), z64.other 31 (by decide), z60.other 31 (by decide), z56.other 31 (by decide), g31]),
    (by rw [z100.other 6 (by decide), z96.other 6 (by decide), z92.other 6 (by decide), z88.other 6 (by decide), z84.other 6 (by decide), z80.other 6 (by decide), z76.other 6 (by decide), z72.other 6 (by decide), z68.other 6 (by decide), x64]),
    (by rw [z100.other 7 (by decide), z96.other 7 (by decide), x92]),
    (by rw [z100.other 29 (by decide), z96.other 29 (by decide), z92.other 29 (by decide), z88.other 29 (by decide), z84.other 29 (by decide), x80]),
    x100,
    (by rw [z100.other 15 (by decide), z96.other 15 (by decide), z92.other 15 (by decide), x88])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals

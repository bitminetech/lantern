import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
def initLog (e : Env) (a : Args) : List Event := [
    rwEvent e 0 false (a.state+48) 8,
    quiet e 4,
    quiet e 8,
    quiet e 12,
    quiet e 16,
    quiet e 20,
    rwEvent e 24 false (queueField a) 8,
    quiet e 28,
    rwEvent e 32 false (queueField a+8) 8,
    quiet e 36,
    quiet e 40,
    quiet e 44]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs)
    (h : Ready e a.mode 0 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (_g11 : s.reg 11 = addr (a.config))
    (_g12 : s.reg 12 = addr (a.scratch))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode 48 v t ∧
      Segment e u s v t (initLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a 0) ∧
      t.reg 12 = addr (a.count) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) := by
  let s0 := s
  have h0 : Ready e a.mode 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = s.mem := rfl
  obtain ⟨u4,s4,h4,p0,z0⟩ := load8 h0 (by decide) (by decide)
    14 (by decide) 10 48 (by generalize a.mode = pr; cases pr <;> decide) (decode0 a.mode _ h0.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [g10];exact (BitVec.ofNat_add (a.state) 48).symm)
  have x0 : s4.reg 14 = addr (a.slot.toNat) :=
    z0.value.trans (congrArg addr (show readLE s0.mem (a.state+48) 8 = a.slot.toNat from by rw [b0];exact (read.read (slotSpan he).toInput).trans he.validators.slotEq))
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : s4.mem = s.mem := by rw [m0]
  obtain ⟨u8,s8,h8,p4,z4⟩ := writeReg h4 (by decide) (by decide) (shift 14 14 (if a.mode.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode4 a.mode _ h4.board) (lantern_store_size.retireSrl _ _ h4.agree h4.board 14 14 ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 14 (by decide)
    (s4.reg 14 >>> ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s8.reg 14 = addr (current a) := by rw [z4.value,x0,show ((if a.mode.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.mode.preset by generalize a.mode = pr;cases pr <;> rfl,slotShift]
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = s.mem := by rw [m4];exact b4
  obtain ⟨u12,s12,h12,p8,z8⟩ := writeReg h8 (by decide) (by decide) (addi 14 14 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode8 a.mode _ h8.board) (lantern_store_size.retireAddi _ _ h8.agree h8.board 14 14 1) rfl 14 (by decide)
    (s8.reg 14 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have x8 : s12.reg 14 = addr (following a) := by rw [z8.value,x4];exact (BitVec.ofNat_add (current a) 1).symm
  have m8 := z8.mem
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : s12.mem = s.mem := by rw [m8];exact b8
  obtain ⟨u16,s16,h16,p12,z12⟩ := writeReg h12 (by decide) (by decide) (high 28 (if a.mode.preset = .mainnet then 668 else 3))
    (by generalize a.mode = pr; cases pr <;> decide) (decode12 a.mode _ h12.board) (lantern_validator_room.retireGpr h12.agree h12.board 4 _ 28 _ (run_UTYPE_LUI _ (if a.mode.preset = .mainnet then 668 else 3) 28)) rfl 28 (by decide)
    ((((if a.mode.preset = .mainnet then 668 else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  have x12 : s16.reg 28 = addr (if a.mode.preset = .mainnet then 0x29c000 else 0x3000) := by rw [z12.value];generalize a.mode = pr;cases pr <;> rfl
  have m12 := z12.mem
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : s16.mem = s.mem := by rw [m12];exact b12
  obtain ⟨u20,s20,h20,p16,z16⟩ := writeReg h16 (by decide) (by decide) (addi 28 28 (match a.mode with | .mainnet => 728 | .mainnetG => 744 | .minimal => 2264 | .minimalG => 2280))
    (by generalize a.mode = pr; cases pr <;> decide) (decode16 a.mode _ h16.board) (lantern_store_size.retireAddi _ _ h16.agree h16.board 28 28 (match a.mode with | .mainnet => 728 | .mainnetG => 744 | .minimal => 2264 | .minimalG => 2280)) rfl 28 (by decide)
    (s16.reg 28 + ((match a.mode with | .mainnet => 728 | .mainnetG => 744 | .minimal => 2264 | .minimalG => 2280) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have x16 : s20.reg 28 = addr (queueOffset a.mode) := by rw [z16.value,x12];generalize a.mode = pr;cases pr <;> rfl
  have m16 := z16.mem
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : s20.mem = s.mem := by rw [m16];exact b16
  obtain ⟨u24,s24,h24,p20,z20⟩ := writeReg h20 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode20 a.mode _ h20.board) (lantern_store_size.retireAdd _ _ h20.agree h20.board 28 10 28) rfl 28 (by decide)
    (s20.reg 10 + s20.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have x20 : s24.reg 28 = addr (queueField a) := by rw [z20.value,z16.other 10 (by decide),z12.other 10 (by decide),z8.other 10 (by decide),z4.other 10 (by decide),z0.other 10 (by decide),g10,x16];exact (BitVec.ofNat_add (a.state) (queueOffset a.mode)).symm
  have m20 := z20.mem
  have k24 := k20.put z20 (by unfold Guard;decide)
  have b24 : s24.mem = s.mem := by rw [m20];exact b20
  obtain ⟨u28,s28,h28,p24,z24⟩ := load8 h24 (by decide) (by decide)
    11 (by decide) 28 0 (by generalize a.mode = pr; cases pr <;> decide) (decode24 a.mode _ h24.board) (queueField a) (queueSpan he (off:=0) (by decide)).fit (queueSpan he (off:=0) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((queueSpan he (off:=0) (by decide)).rd q hq))
    (by rw [x20];exact BitVec.add_zero _)
  have x24 : s28.reg 11 = addr (a.pending) :=
    z24.value.trans (congrArg addr (show readLE s24.mem (queueField a) 8 = a.pending from by rw [b24];exact (read.read (queueSpan he (off:=0) (by decide)).toInput).trans he.pendingOffset))
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : s28.mem = s.mem := by rw [m24];exact b24
  obtain ⟨u32,s32,h32,p28,z28⟩ := writeReg h28 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode28 a.mode _ h28.board) (lantern_store_size.retireAdd _ _ h28.agree h28.board 11 10 11) rfl 11 (by decide)
    (s28.reg 10 + s28.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have x28 : s32.reg 11 = addr (ticket a 0) := by rw [z28.value,z24.other 10 (by decide),z20.other 10 (by decide),z16.other 10 (by decide),z12.other 10 (by decide),z8.other 10 (by decide),z4.other 10 (by decide),z0.other 10 (by decide),g10,x24];exact (BitVec.ofNat_add (a.state) (a.pending)).symm
  have m28 := z28.mem
  have k32 := k28.put z28 (by unfold Guard;decide)
  have b32 : s32.mem = s.mem := by rw [m28];exact b28
  obtain ⟨u36,s36,h36,p32,z32⟩ := load8 h32 (by decide) (by decide)
    12 (by decide) 28 8 (by generalize a.mode = pr; cases pr <;> decide) (decode32 a.mode _ h32.board) (queueField a+8) (queueSpan he (off:=8) (by decide)).fit (queueSpan he (off:=8) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((queueSpan he (off:=8) (by decide)).rd q hq))
    (by rw [z28.other 28 (by decide),z24.other 28 (by decide),x20];exact (BitVec.ofNat_add (queueField a) 8).symm)
  have x32 : s36.reg 12 = addr (a.count) :=
    z32.value.trans (congrArg addr (show readLE s32.mem (queueField a+8) 8 = a.count from by rw [b32];exact (read.read (queueSpan he (off:=8) (by decide)).toInput).trans he.pendingCount))
  have m32 := z32.mem
  have k36 := k32.put z32 (by unfold Guard;decide)
  have b36 : s36.mem = s.mem := by rw [m32];exact b32
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by decide) (by decide) (high 7 (if a.mode.preset = .mainnet then 128 else 1))
    (by generalize a.mode = pr; cases pr <;> decide) (decode36 a.mode _ h36.board) (lantern_validator_room.retireGpr h36.agree h36.board 4 _ 7 _ (run_UTYPE_LUI _ (if a.mode.preset = .mainnet then 128 else 1) 7)) rfl 7 (by decide)
    ((((if a.mode.preset = .mainnet then 128 else 1) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have x36 : s40.reg 7 = addr (if a.mode.preset = .mainnet then 0x80000 else 0x1000) := by rw [z36.value];generalize a.mode = pr;cases pr <;> rfl
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : s40.mem = s.mem := by rw [m36];exact b36
  obtain ⟨u44,s44,h44,p40,z40⟩ := writeReg h40 (by decide) (by decide) (addi 7 7 296)
    (by generalize a.mode = pr; cases pr <;> decide) (decode40 a.mode _ h40.board) (lantern_store_size.retireAddi _ _ h40.agree h40.board 7 7 296) rfl 7 (by decide)
    (s40.reg 7 + (296 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have x40 : s44.reg 7 = addr (validatorsOffset a.mode) := by rw [z40.value,x36];generalize a.mode = pr;cases pr <;> rfl
  have m40 := z40.mem
  have k44 := k40.put z40 (by unfold Guard;decide)
  have b44 : s44.mem = s.mem := by rw [m40];exact b40
  obtain ⟨u48,s48,h48,p44,z44⟩ := writeReg h44 (by decide) (by decide) (alu 7 10 7 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode44 a.mode _ h44.board) (lantern_store_size.retireAdd _ _ h44.agree h44.board 7 10 7) rfl 7 (by decide)
    (s44.reg 10 + s44.reg 7) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have x44 : s48.reg 7 = addr (field a) := by rw [z44.value,z40.other 10 (by decide),z36.other 10 (by decide),z32.other 10 (by decide),z28.other 10 (by decide),z24.other 10 (by decide),z20.other 10 (by decide),z16.other 10 (by decide),z12.other 10 (by decide),z8.other 10 (by decide),z4.other 10 (by decide),z0.other 10 (by decide),g10,x40];exact (BitVec.ofNat_add (a.state) (validatorsOffset a.mode)).symm
  have m44 := z44.mem
  have k48 := k44.put z44 (by unfold Guard;decide)
  have b48 : s48.mem = s.mem := by rw [m44];exact b44
  exact ⟨_,
    _,
    h48,
    (((((((((((p0.join p4).join p8).join p12).join p16).join p20).join p24).join p28).join p32).join p36).join p40).join p44),
    b48,
    k48,
    (by rw [z44.other 10 (by decide), z40.other 10 (by decide), z36.other 10 (by decide), z32.other 10 (by decide), z28.other 10 (by decide), z24.other 10 (by decide), z20.other 10 (by decide), z16.other 10 (by decide), z12.other 10 (by decide), z8.other 10 (by decide), z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [z44.other 11 (by decide), z40.other 11 (by decide), z36.other 11 (by decide), z32.other 11 (by decide), x28]),
    (by rw [z44.other 12 (by decide), z40.other 12 (by decide), z36.other 12 (by decide), x32]),
    (by rw [z44.other 13 (by decide), z40.other 13 (by decide), z36.other 13 (by decide), z32.other 13 (by decide), z28.other 13 (by decide), z24.other 13 (by decide), z20.other 13 (by decide), z16.other 13 (by decide), z12.other 13 (by decide), z8.other 13 (by decide), z4.other 13 (by decide), z0.other 13 (by decide), g13]),
    (by rw [z44.other 14 (by decide), z40.other 14 (by decide), z36.other 14 (by decide), z32.other 14 (by decide), z28.other 14 (by decide), z24.other 14 (by decide), z20.other 14 (by decide), z16.other 14 (by decide), z12.other 14 (by decide), x8]),
    (by rw [z44.other 28 (by decide), z40.other 28 (by decide), z36.other 28 (by decide), z32.other 28 (by decide), z28.other 28 (by decide), z24.other 28 (by decide), x20]),
    x44⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations

import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def roomLog (e : Env) (a : Args) : List Event := [
    quiet e 0,
    quiet e 4,
    quiet e 8,
    rwEvent e 12 false (field a+8) 8,
    quiet e 16,
    quiet e 20,
    quiet e 24,
    quiet e 28,
    quiet e 32,
    quiet e 36,
    rwEvent e 40 false (a.scratch) 8,
    quiet e 44]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem 0)
    (h : Ready e a.preset 0 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.config))
    (g12 : s.reg 12 = addr (a.scratch))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset (if a.capacity < need a then 284 else 48) v t ∧
      Segment e u s v t (roomLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.config) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 17 = addr (a.validators) ∧
      t.reg 7 = addr (field a) := by
  let s0 := s
  have h0 : Ready e a.preset 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = s.mem := rfl
  obtain ⟨u4,s4,h4,p0,z0⟩ := writeReg h0 (by decide) (by decide) (high 7 (if a.preset = .mainnet then 128 else 1))
    (by generalize a.preset = pr; cases pr <;> decide) (decode0 a.preset _ h0.board) (lantern_validator_room.retireGpr h0.agree h0.board 4 _ 7 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 128 else 1) 7)) rfl 7 (by decide)
    ((((if a.preset = .mainnet then 128 else 1) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s4.reg 7 = addr (if a.preset = .mainnet then 0x80000 else 0x1000) := by rw [z0.value];cases a.preset <;> rfl
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : s4.mem = s.mem := by rw [m0]
  obtain ⟨u8,s8,h8,p4,z4⟩ := writeReg h4 (by decide) (by decide) (addi 7 7 296)
    (by generalize a.preset = pr; cases pr <;> decide) (decode4 a.preset _ h4.board) (lantern_store_size.retireAddi _ _ h4.agree h4.board 7 7 296) rfl 7 (by decide)
    (s4.reg 7 + (296 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s8.reg 7 = addr (validatorsOffset a.preset) := by rw [z4.value,x0];cases a.preset <;> rfl
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = s.mem := by rw [m4];exact b4
  obtain ⟨u12,s12,h12,p8,z8⟩ := writeReg h8 (by decide) (by decide) (alu 7 10 7 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode8 a.preset _ h8.board) (lantern_store_size.retireAdd _ _ h8.agree h8.board 7 10 7) rfl 7 (by decide)
    (s8.reg 10 + s8.reg 7) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have x8 : s12.reg 7 = addr (field a) := by rw [z8.value,z4.other 10 (by decide),z0.other 10 (by decide),g10,x4];exact (BitVec.ofNat_add (a.state) (validatorsOffset a.preset)).symm
  have m8 := z8.mem
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : s12.mem = s.mem := by rw [m8];exact b8
  obtain ⟨u16,s16,h16,p12,z12⟩ := load8 h12 (by decide) (by decide)
    17 (by decide) 7 8 (by generalize a.preset = pr; cases pr <;> decide) (decode12 a.preset _ h12.board) (field a+8) (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=8) (by decide)).rd q hq))
    (by rw [x8];exact (BitVec.ofNat_add (field a) 8).symm)
  have x12 : s16.reg 17 = addr (a.validators) :=
    z12.value.trans (congrArg addr (show readLE s12.mem (field a+8) 8 = a.validators from by rw [b12];exact (read.read (Nat.zero_le _) (fieldSpan he (off:=8) (by decide)).toInput).trans he.validators.countEq))
  have m12 := z12.mem
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : s16.mem = s.mem := by rw [m12];exact b12
  obtain ⟨u20,s20,h20,p16,z16⟩ := writeReg h16 (by decide) (by decide) (alu 5 17 17 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode16 a.preset _ h16.board) (lantern_store_size.retireAdd _ _ h16.agree h16.board 5 17 17) rfl 5 (by decide)
    (s16.reg 17 + s16.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have x16 : s20.reg 5 = addr (a.validators+a.validators) := by rw [z16.value,x12];exact (BitVec.ofNat_add (a.validators) (a.validators)).symm
  have m16 := z16.mem
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : s20.mem = s.mem := by rw [m16];exact b16
  obtain ⟨u24,s24,h24,p20,z20⟩ := writeReg h20 (by decide) (by decide) (alu 5 5 17 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode20 a.preset _ h20.board) (lantern_store_size.retireAdd _ _ h20.agree h20.board 5 5 17) rfl 5 (by decide)
    (s20.reg 5 + s20.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have x20 : s24.reg 5 = addr (a.validators+a.validators+a.validators) := by rw [z20.value,x16,z16.other 17 (by decide),x12];exact (BitVec.ofNat_add (a.validators+a.validators) (a.validators)).symm
  have m20 := z20.mem
  have k24 := k20.put z20 (by unfold Guard;decide)
  have b24 : s24.mem = s.mem := by rw [m20];exact b20
  obtain ⟨u28,s28,h28,p24,z24⟩ := writeReg h24 (by decide) (by decide) (shift 5 5 3 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode24 a.preset _ h24.board) (lantern_store_size.retireSll _ _ h24.agree h24.board 5 5 3) rfl 5 (by decide)
    (s24.reg 5 <<< (3:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have x24 : s28.reg 5 = addr ((a.validators+a.validators+a.validators)*8) := by rw [z24.value,x20,leftShift]
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : s28.mem = s.mem := by rw [m24];exact b24
  obtain ⟨u32,s32,h32,p28,z28⟩ := writeReg h28 (by decide) (by decide) (addi 5 5 72)
    (by generalize a.preset = pr; cases pr <;> decide) (decode28 a.preset _ h28.board) (lantern_store_size.retireAddi _ _ h28.agree h28.board 5 5 72) rfl 5 (by decide)
    (s28.reg 5 + (72 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have x28 : s32.reg 5 = addr ((a.validators+a.validators+a.validators)*8+72) := by rw [z28.value,x24];exact (BitVec.ofNat_add ((a.validators+a.validators+a.validators)*8) 72).symm
  have m28 := z28.mem
  have k32 := k28.put z28 (by unfold Guard;decide)
  have b32 : s32.mem = s.mem := by rw [m28];exact b28
  obtain ⟨u36,s36,h36,p32,z32⟩ := writeReg h32 (by decide) (by decide) (high 6 256)
    (by generalize a.preset = pr; cases pr <;> decide) (decode32 a.preset _ h32.board) (lantern_validator_room.retireGpr h32.agree h32.board 4 _ 6 _ (run_UTYPE_LUI _ 256 6)) rfl 6 (by decide)
    (((256 : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have x32 : s36.reg 6 = addr (1048576) := by rw [z32.value];cases a.preset <;> rfl
  have m32 := z32.mem
  have k36 := k32.put z32 (by unfold Guard;decide)
  have b36 : s36.mem = s.mem := by rw [m32];exact b32
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by decide) (by decide) (alu 5 5 6 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode36 a.preset _ h36.board) (lantern_store_size.retireAdd _ _ h36.agree h36.board 5 5 6) rfl 5 (by decide)
    (s36.reg 5 + s36.reg 6) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have x36 : s40.reg 5 = addr (need a) := by rw [z36.value,z32.other 5 (by decide),x28,x32,← needEq'];exact (BitVec.ofNat_add ((a.validators+a.validators+a.validators)*8+72) (1048576)).symm
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : s40.mem = s.mem := by rw [m36];exact b36
  obtain ⟨u44,s44,h44,p40,z40⟩ := load8 h40 (by decide) (by decide)
    6 (by decide) 12 0 (by generalize a.preset = pr; cases pr <;> decide) (decode40 a.preset _ h40.board) (a.scratch) (scratchSpan he).fit (scratchSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((scratchSpan he).rd q hq))
    (by rw [z36.other 12 (by decide),z32.other 12 (by decide),z28.other 12 (by decide),z24.other 12 (by decide),z20.other 12 (by decide),z16.other 12 (by decide),z12.other 12 (by decide),z8.other 12 (by decide),z4.other 12 (by decide),z0.other 12 (by decide),g12];exact BitVec.add_zero _)
  have x40 : s44.reg 6 = addr (a.capacity) :=
    z40.value.trans (congrArg addr (show readLE s40.mem (a.scratch) 8 = a.capacity from by rw [b40];exact (read.read (Nat.zero_le _) (scratchSpan he).toInput).trans he.validators.sizeEq))
  have m40 := z40.mem
  have k44 := k40.put z40 (by unfold Guard;decide)
  have b44 : s44.mem = s.mem := by rw [m40];exact b40
  obtain ⟨u48,s48,h48,p44,m44,r44⟩ := jump44 h44 (a.capacity < need a) (by rw [x40,z40.other 5 (by decide),x36,addrVal (workLt he),addrVal (sizeLt he)])
  have k48 : Held e s48 := fun d hd ne => (r44 _).trans (k44 d hd ne)
  have b48 : s48.mem = s.mem := by rw [m44];exact b44
  exact ⟨_,
    _,
    h48,
    (((((((((((p0.join p4).join p8).join p12).join p16).join p20).join p24).join p28).join p32).join p36).join p40).join p44),
    b48,
    k48,
    (by rw [r44 10, z40.other 10 (by decide), z36.other 10 (by decide), z32.other 10 (by decide), z28.other 10 (by decide), z24.other 10 (by decide), z20.other 10 (by decide), z16.other 10 (by decide), z12.other 10 (by decide), z8.other 10 (by decide), z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [r44 11, z40.other 11 (by decide), z36.other 11 (by decide), z32.other 11 (by decide), z28.other 11 (by decide), z24.other 11 (by decide), z20.other 11 (by decide), z16.other 11 (by decide), z12.other 11 (by decide), z8.other 11 (by decide), z4.other 11 (by decide), z0.other 11 (by decide), g11]),
    (by rw [r44 13, z40.other 13 (by decide), z36.other 13 (by decide), z32.other 13 (by decide), z28.other 13 (by decide), z24.other 13 (by decide), z20.other 13 (by decide), z16.other 13 (by decide), z12.other 13 (by decide), z8.other 13 (by decide), z4.other 13 (by decide), z0.other 13 (by decide), g13]),
    (by rw [r44 17, z40.other 17 (by decide), z36.other 17 (by decide), z32.other 17 (by decide), z28.other 17 (by decide), z24.other 17 (by decide), z20.other 17 (by decide), z16.other 17 (by decide), x12]),
    (by rw [r44 7, z40.other 7 (by decide), z36.other 7 (by decide), z32.other 7 (by decide), z28.other 7 (by decide), z24.other 7 (by decide), z20.other 7 (by decide), z16.other 7 (by decide), z12.other 7 (by decide), x8])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates

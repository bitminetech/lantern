import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.RISCV64.ProcessSlashings.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def scratchLog (e : Env) (a : Args) : List Event := [
    quiet e 0,
    quiet e 4,
    quiet e 8,
    rwEvent e 12 false (field a+8) 8,
    quiet e 16,
    quiet e 20,
    rwEvent e 24 false (a.scratch) 8,
    quiet e 28]


theorem runScratch (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.mode 0 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (_g11 : s.reg 11 = addr (a.config))
    (g12 : s.reg 12 = addr (a.scratch))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode (if a.capacity < need a then 392 else 32) v t ∧
      Segment e u s v t (scratchLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (a.validators) := by
  let s0 := s
  have h0 : Ready e a.mode 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = s.mem := rfl
  obtain ⟨u4,s4,h4,p0,z0⟩ := writeReg h0 (by decide) (by decide) (high 7 (match a.mode with | .phase0 => 128 | .altair => 128 | .bellatrix => 128 | .electra => 128 | .smallAltair => 1 | .smallBellatrix => 1 | .smallElectra => 1))
    (by generalize a.mode = pr; cases pr <;> decide) (decode0 a.mode _ h0.board) (lantern_validator_room.retireGpr h0.agree h0.board 4 _ 7 _ (run_UTYPE_LUI _ (match a.mode with | .phase0 => 128 | .altair => 128 | .bellatrix => 128 | .electra => 128 | .smallAltair => 1 | .smallBellatrix => 1 | .smallElectra => 1) 7)) rfl 7 (by decide)
    ((((match a.mode with | .phase0 => 128 | .altair => 128 | .bellatrix => 128 | .electra => 128 | .smallAltair => 1 | .smallBellatrix => 1 | .smallElectra => 1) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s4.reg 7 = addr ((((match a.mode with | .phase0 => 128 | .altair => 128 | .bellatrix => 128 | .electra => 128 | .smallAltair => 1 | .smallBellatrix => 1 | .smallElectra => 1) : BitVec 20).toNat * 4096)) := by rw [z0.value];generalize a.mode = pr;cases pr <;> rfl
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : s4.mem = s.mem := by rw [m0]
  obtain ⟨u8,s8,h8,p4,z4⟩ := writeReg h4 (by decide) (by decide) (addi 7 7 296)
    (by generalize a.mode = pr; cases pr <;> decide) (decode4 a.mode _ h4.board) (lantern_store_size.retireAddi _ _ h4.agree h4.board 7 7 296) rfl 7 (by decide)
    (s4.reg 7 + (296 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s8.reg 7 = addr (GetEligibleValidatorIndices.valRef a.preset) := by rw [z4.value,x0];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = s.mem := by rw [m4];exact b4
  obtain ⟨u12,s12,h12,p8,z8⟩ := writeReg h8 (by decide) (by decide) (alu 7 10 7 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode8 a.mode _ h8.board) (lantern_store_size.retireAdd _ _ h8.agree h8.board 7 10 7) rfl 7 (by decide)
    (s8.reg 10 + s8.reg 7) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have x8 : s12.reg 7 = addr (field a) := by rw [z8.value,z4.other 10 (by decide),z0.other 10 (by decide),g10,x4];exact plusAddr (a.state) (GetEligibleValidatorIndices.valRef a.preset) (field a) (by unfold field;omega)
  have m8 := z8.mem
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : s12.mem = s.mem := by rw [m8];exact b8
  obtain ⟨u16,s16,h16,p12,z12⟩ := load8 h12 (by decide) (by decide)
    14 (by decide) 7 8 (by generalize a.mode = pr; cases pr <;> decide) (decode12 a.mode _ h12.board) (field a+8) (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=8) (by decide)).rd q hq))
    (by rw [x8];apply plusAddr (y:=8);omega)
  have x12 : s16.reg 14 = addr (a.validators) :=
    z12.value.trans (congrArg addr (show readLE s12.mem (field a+8) 8 = a.validators from by rw [b12,orig];exact he.validators.countEq))
  have m12 := z12.mem
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : s16.mem = s.mem := by rw [m12];exact b12
  obtain ⟨u20,s20,h20,p16,z16⟩ := writeReg h16 (by decide) (by decide) (shift 5 14 3 .SLLI)
    (by generalize a.mode = pr; cases pr <;> decide) (decode16 a.mode _ h16.board) (lantern_store_size.retireSll _ _ h16.agree h16.board 5 14 3) rfl 5 (by decide)
    (s16.reg 14 <<< (3:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have x16 : s20.reg 5 = addr (8*(a.validators)) := by rw [z16.value,x12,leftShift,Nat.mul_comm]
  have m16 := z16.mem
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : s20.mem = s.mem := by rw [m16];exact b16
  obtain ⟨u24,s24,h24,p20,z20⟩ := writeReg h20 (by decide) (by decide) (addi 5 5 32)
    (by generalize a.mode = pr; cases pr <;> decide) (decode20 a.mode _ h20.board) (lantern_store_size.retireAddi _ _ h20.agree h20.board 5 5 32) rfl 5 (by decide)
    (s20.reg 5 + (32 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have x20 : s24.reg 5 = addr (need a) := by rw [z20.value,x16];exact plusAddr (8*(a.validators)) (32) (need a) (by unfold need;omega)
  have m20 := z20.mem
  have k24 := k20.put z20 (by unfold Guard;decide)
  have b24 : s24.mem = s.mem := by rw [m20];exact b20
  obtain ⟨u28,s28,h28,p24,z24⟩ := load8 h24 (by decide) (by decide)
    17 (by decide) 12 0 (by generalize a.mode = pr; cases pr <;> decide) (decode24 a.mode _ h24.board) (a.scratch) (scratchSpan he).fit (scratchSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((scratchSpan he).rd q hq))
    (by rw [z20.other 12 (by decide),z16.other 12 (by decide),z12.other 12 (by decide),z8.other 12 (by decide),z4.other 12 (by decide),z0.other 12 (by decide),g12];exact BitVec.add_zero _)
  have x24 : s28.reg 17 = addr (a.capacity) :=
    z24.value.trans (congrArg addr (show readLE s24.mem (a.scratch) 8 = a.capacity from by rw [b24,orig];exact he.validators.sizeEq))
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : s28.mem = s.mem := by rw [m24];exact b24
  obtain ⟨u32,s32,h32,p28,m28,r28⟩ := jump28 h28 (a.capacity < need a) (by rw [x24,z24.other 5 (by decide),x20,addrVal (capacityLt he),addrVal (needLt he)])
  have k32 : Held e s32 := fun d hd ne => (r28 _).trans (k28 d hd ne)
  have b32 : s32.mem = s.mem := by rw [m28];exact b28
  exact ⟨_,
    _,
    h32,
    (((((((p0.join p4).join p8).join p12).join p16).join p20).join p24).join p28),
    b32,
    k32,
    (by rw [r28 10, z24.other 10 (by decide), z20.other 10 (by decide), z16.other 10 (by decide), z12.other 10 (by decide), z8.other 10 (by decide), z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [r28 13, z24.other 13 (by decide), z20.other 13 (by decide), z16.other 13 (by decide), z12.other 13 (by decide), z8.other 13 (by decide), z4.other 13 (by decide), z0.other 13 (by decide), g13]),
    (by rw [r28 7, z24.other 7 (by decide), z20.other 7 (by decide), z16.other 7 (by decide), z12.other 7 (by decide), x8]),
    (by rw [r28 14, z24.other 14 (by decide), z20.other 14 (by decide), z16.other 14 (by decide), x12])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings

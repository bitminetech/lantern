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

def initLog (e : Env) (a : Args) : List Event := [
    quiet e 0,
    quiet e 4,
    quiet e 8,
    rwEvent e 12 false (field a) 8,
    quiet e 16,
    rwEvent e 20 false (field a+8) 8,
    quiet e 24]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.init))
    (orig : s.mem = m)
    (h : Ready e a.preset 0 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset 28 v t ∧
      Segment e u s v t (initLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.request) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (a.size-0) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a 0) ∧
      t.reg 16 = addr (0) := by
  let s0 := s
  have h0 : Ready e a.preset 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = s.mem := rfl
  obtain ⟨u4,s4,h4,p0,z0⟩ := writeReg h0 (by decide) (by decide) (high 28 (if a.preset = .mainnet then 668 else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode0 a.preset _ h0.board) (lantern_validator_room.retireGpr h0.agree h0.board 4 _ 28 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 668 else 3) 28)) rfl 28 (by decide)
    ((((if a.preset = .mainnet then 668 else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s4.reg 28 = addr ((((if a.preset = .mainnet then 668 else 3) : BitVec 20).toNat * 4096)) := by rw [z0.value];generalize a.preset = pr;cases pr <;> rfl
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : s4.mem = s.mem := by rw [m0]
  obtain ⟨u8,s8,h8,p4,z4⟩ := writeReg h4 (by decide) (by decide) (addi 28 28 (if a.preset = .mainnet then 1272 else 2424))
    (by generalize a.preset = pr; cases pr <;> decide) (decode4 a.preset _ h4.board) (lantern_store_size.retireAddi _ _ h4.agree h4.board 28 28 (if a.preset = .mainnet then 1272 else 2424)) rfl 28 (by decide)
    (s4.reg 28 + ((if a.preset = .mainnet then 1272 else 2424) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s8.reg 28 = addr (IsActiveBuilder.buildersOffset a.preset) := by rw [z4.value,x0];generalize a.preset = pr;cases pr <;> rfl
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = s.mem := by rw [m4];exact b4
  obtain ⟨u12,s12,h12,p8,z8⟩ := writeReg h8 (by decide) (by decide) (alu 28 10 28 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode8 a.preset _ h8.board) (lantern_store_size.retireAdd _ _ h8.agree h8.board 28 10 28) rfl 28 (by decide)
    (s8.reg 10 + s8.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have x8 : s12.reg 28 = addr (a.state+IsActiveBuilder.buildersOffset a.preset) := by rw [z8.value,z4.other 10 (by decide),z0.other 10 (by decide),g10,x4];exact (plusAddr _ _ _ rfl)
  have m8 := z8.mem
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : s12.mem = s.mem := by rw [m8];exact b8
  obtain ⟨u16,s16,h16,p12,z12⟩ := load8 h12 (by decide) (by decide)
    15 (by decide) 28 0 (by generalize a.preset = pr; cases pr <;> decide) (decode12 a.preset _ h12.board) (field a) (fieldSpan he).fit (fieldSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he).rd q hq))
    (by rw [x8];exact plusAddr _ 0 _ rfl)
  have x12 : s16.reg 15 = addr (a.offset) :=
    z12.value.trans (congrArg addr (show readLE s12.mem (field a) 8 = a.offset from by rw [b12,orig];exact he.offset))
  have m12 := z12.mem
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : s16.mem = s.mem := by rw [m12];exact b12
  obtain ⟨u20,s20,h20,p16,z16⟩ := writeReg h16 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode16 a.preset _ h16.board) (lantern_store_size.retireAdd _ _ h16.agree h16.board 15 10 15) rfl 15 (by decide)
    (s16.reg 10 + s16.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have x16 : s20.reg 15 = addr (a.state+a.offset) := by rw [z16.value,z12.other 10 (by decide),z8.other 10 (by decide),z4.other 10 (by decide),z0.other 10 (by decide),g10,x12];exact (plusAddr _ _ _ rfl)
  have m16 := z16.mem
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : s20.mem = s.mem := by rw [m16];exact b16
  obtain ⟨u24,s24,h24,p20,z20⟩ := load8 h20 (by decide) (by decide)
    13 (by decide) 28 8 (by generalize a.preset = pr; cases pr <;> decide) (decode20 a.preset _ h20.board) (field a+8) (sizeSpan he).fit (sizeSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((sizeSpan he).rd q hq))
    (by rw [z16.other 28 (by decide),z12.other 28 (by decide),x8];exact plusAddr _ 8 _ rfl)
  have x20 : s24.reg 13 = addr (a.size) :=
    z20.value.trans (congrArg addr (show readLE s20.mem (field a+8) 8 = a.size from by rw [b20,orig];exact he.size))
  have m20 := z20.mem
  have k24 := k20.put z20 (by unfold Guard;decide)
  have b24 : s24.mem = s.mem := by rw [m20];exact b20
  obtain ⟨u28,s28,h28,p24,z24⟩ := writeReg h24 (by decide) (by decide) (addi 16 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode24 a.preset _ h24.board) (lantern_store_size.retireAddi _ _ h24.agree h24.board 16 0 0) rfl 16 (by decide)
    (s24.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have x24 : s28.reg 16 = addr (0) := by rw [z24.value,show s24.reg 0 = 0 from rfl];rfl
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : s28.mem = s.mem := by rw [m24];exact b24
  exact ⟨_,
    _,
    h28,
    ((((((p0.join p4).join p8).join p12).join p16).join p20).join p24),
    b28,
    k28,
    (by rw [z24.other 10 (by decide), z20.other 10 (by decide), z16.other 10 (by decide), z12.other 10 (by decide), z8.other 10 (by decide), z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [z24.other 11 (by decide), z20.other 11 (by decide), z16.other 11 (by decide), z12.other 11 (by decide), z8.other 11 (by decide), z4.other 11 (by decide), z0.other 11 (by decide), g11]),
    (by rw [z24.other 12 (by decide), z20.other 12 (by decide), z16.other 12 (by decide), z12.other 12 (by decide), z8.other 12 (by decide), z4.other 12 (by decide), z0.other 12 (by decide), g12]),
    (by rw [z24.other 13 (by decide),x20];rfl),
    (by rw [z24.other 14 (by decide), z20.other 14 (by decide), z16.other 14 (by decide), z12.other 14 (by decide), z8.other 14 (by decide), z4.other 14 (by decide), z0.other 14 (by decide), g14]),
    (by rw [z24.other 15 (by decide),z20.other 15 (by decide),x16];rfl),
    x24⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

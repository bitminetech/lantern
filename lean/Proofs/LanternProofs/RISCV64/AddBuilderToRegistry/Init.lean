import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def initLog (e : Env) (a : Args) : List Event := [
    rwEvent e 0 false (a.state+48) 8,
    quiet e 4,
    quiet e 8,
    quiet e 12,
    quiet e 16,
    rwEvent e 20 false (field a) 8,
    quiet e 24,
    rwEvent e 28 false (field a+8) 8]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.version))
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot)) :
    ∃ v t, Ready e a.preset 32 v t ∧
      Segment e u s v t (initLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.version) ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 17 = addr (field a) ∧
      t.reg 5 = addr (pos a 0) ∧
      t.reg 16 = addr (now m a) ∧
      t.reg 6 = addr (a.count) := by
  let s0 := s
  have h0 : Ready e a.preset 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = m := orig
  obtain ⟨u4,s4,h4,p0,z0⟩ := load8 h0 (by decide) (by decide)
    16 (by decide) 10 48 (by generalize a.preset = pr; cases pr <;> decide) (decode0 a.preset _ h0.board) (a.state+48) (slotSpan he).fit (slotSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((slotSpan he).rd q hq))
    (by rw [g10];exact (BitVec.ofNat_add (a.state) 48).symm)
  have x0 : s4.reg 16 = addr (u64At m (a.state+48)) :=
    z0.value.trans (congrArg addr (show readLE s0.mem (a.state+48) 8 = u64At m (a.state+48) from by rw [b0];rfl))
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : s4.mem = m := by rw [m0];exact b0
  obtain ⟨u8,s8,h8,p4,z4⟩ := writeReg h4 (by decide) (by decide) (shift 16 16 (if a.preset = .mainnet then 5 else 3) .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode4 a.preset _ h4.board) (lantern_store_size.retireSrl _ _ h4.agree h4.board 16 16 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 16 (by decide)
    (s4.reg 16 >>> ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s8.reg 16 = addr (now m a) := by rw [z4.value,x0,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by cases a.preset <;> rfl, nowShift]
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = m := by rw [m4];exact b4
  obtain ⟨u12,s12,h12,p8,z8⟩ := writeReg h8 (by decide) (by decide) (high 17 (if a.preset = .mainnet then 0x29c else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode8 a.preset _ h8.board) (lantern_validator_room.retireGpr h8.agree h8.board 4 _ 17 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 0x29c else 3) 17)) rfl 17 (by decide)
    ((((if a.preset = .mainnet then 0x29c else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have x8 : s12.reg 17 = addr (if a.preset = .mainnet then 0x29c000 else 0x3000) := by rw [z8.value];cases a.preset <;> rfl
  have m8 := z8.mem
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : s12.mem = m := by rw [m8];exact b8
  obtain ⟨u16,s16,h16,p12,z12⟩ := writeReg h12 (by decide) (by decide) (addi 17 17 (if a.preset = .mainnet then 1272 else 2424))
    (by generalize a.preset = pr; cases pr <;> decide) (decode12 a.preset _ h12.board) (lantern_store_size.retireAddi _ _ h12.agree h12.board 17 17 (if a.preset = .mainnet then 1272 else 2424)) rfl 17 (by decide)
    (s12.reg 17 + ((if a.preset = .mainnet then 1272 else 2424) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  have x12 : s16.reg 17 = addr (GetIndexForNewBuilder.buildersOffset a.preset) := by rw [z12.value,x8];cases a.preset <;> rfl
  have m12 := z12.mem
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : s16.mem = m := by rw [m12];exact b12
  obtain ⟨u20,s20,h20,p16,z16⟩ := writeReg h16 (by decide) (by decide) (alu 17 10 17 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode16 a.preset _ h16.board) (lantern_store_size.retireAdd _ _ h16.agree h16.board 17 10 17) rfl 17 (by decide)
    (s16.reg 10 + s16.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have x16 : s20.reg 17 = addr (field a) := by rw [z16.value,z12.other 10 (by decide),z8.other 10 (by decide),z4.other 10 (by decide),z0.other 10 (by decide),g10,x12];exact (BitVec.ofNat_add (a.state) (GetIndexForNewBuilder.buildersOffset a.preset)).symm
  have m16 := z16.mem
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : s20.mem = m := by rw [m16];exact b16
  obtain ⟨u24,s24,h24,p20,z20⟩ := load8 h20 (by decide) (by decide)
    5 (by decide) 17 0 (by generalize a.preset = pr; cases pr <;> decide) (decode20 a.preset _ h20.board) (field a) (fieldSpan he).fit (fieldSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he).rd q hq))
    (by rw [x16];exact BitVec.add_zero _)
  have x20 : s24.reg 5 = addr (a.offset) :=
    z20.value.trans (congrArg addr (show readLE s20.mem (field a) 8 = a.offset from by rw [b20];exact he.start))
  have m20 := z20.mem
  have k24 := k20.put z20 (by unfold Guard;decide)
  have b24 : s24.mem = m := by rw [m20];exact b20
  obtain ⟨u28,s28,h28,p24,z24⟩ := writeReg h24 (by decide) (by decide) (alu 5 10 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode24 a.preset _ h24.board) (lantern_store_size.retireAdd _ _ h24.agree h24.board 5 10 5) rfl 5 (by decide)
    (s24.reg 10 + s24.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have x24 : s28.reg 5 = addr (pos a 0) := by rw [z24.value,z20.other 10 (by decide),z16.other 10 (by decide),z12.other 10 (by decide),z8.other 10 (by decide),z4.other 10 (by decide),z0.other 10 (by decide),g10,x20];exact (BitVec.ofNat_add (a.state) (a.offset)).symm
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : s28.mem = m := by rw [m24];exact b24
  obtain ⟨u32,s32,h32,p28,z28⟩ := load8 h28 (by decide) (by decide)
    6 (by decide) 17 8 (by generalize a.preset = pr; cases pr <;> decide) (decode28 a.preset _ h28.board) (field a+8) (countSpan he).fit (countSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((countSpan he).rd q hq))
    (by rw [z24.other 17 (by decide),z20.other 17 (by decide),x16];exact (BitVec.ofNat_add (field a) 8).symm)
  have x28 : s32.reg 6 = addr (a.count) :=
    z28.value.trans (congrArg addr (show readLE s28.mem (field a+8) 8 = a.count from by rw [b28];exact he.length))
  have m28 := z28.mem
  have k32 := k28.put z28 (by unfold Guard;decide)
  have b32 : s32.mem = m := by rw [m28];exact b28
  exact ⟨_,
    _,
    h32,
    (((((((p0.join p4).join p8).join p12).join p16).join p20).join p24).join p28),
    b32,
    k32,
    (by rw [z28.other 10 (by decide), z24.other 10 (by decide), z20.other 10 (by decide), z16.other 10 (by decide), z12.other 10 (by decide), z8.other 10 (by decide), z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [z28.other 11 (by decide), z24.other 11 (by decide), z20.other 11 (by decide), z16.other 11 (by decide), z12.other 11 (by decide), z8.other 11 (by decide), z4.other 11 (by decide), z0.other 11 (by decide), g11]),
    (by rw [z28.other 12 (by decide), z24.other 12 (by decide), z20.other 12 (by decide), z16.other 12 (by decide), z12.other 12 (by decide), z8.other 12 (by decide), z4.other 12 (by decide), z0.other 12 (by decide), g12]),
    (by rw [z28.other 13 (by decide), z24.other 13 (by decide), z20.other 13 (by decide), z16.other 13 (by decide), z12.other 13 (by decide), z8.other 13 (by decide), z4.other 13 (by decide), z0.other 13 (by decide), g13]),
    (by rw [z28.other 14 (by decide), z24.other 14 (by decide), z20.other 14 (by decide), z16.other 14 (by decide), z12.other 14 (by decide), z8.other 14 (by decide), z4.other 14 (by decide), z0.other 14 (by decide), g14]),
    (by rw [z28.other 15 (by decide), z24.other 15 (by decide), z20.other 15 (by decide), z16.other 15 (by decide), z12.other 15 (by decide), z8.other 15 (by decide), z4.other 15 (by decide), z0.other 15 (by decide), g15]),
    (by rw [z28.other 17 (by decide), z24.other 17 (by decide), z20.other 17 (by decide), x16]),
    (by rw [z28.other 5 (by decide), x24]),
    (by rw [z28.other 16 (by decide), z24.other 16 (by decide), z20.other 16 (by decide), z16.other 16 (by decide), z12.other 16 (by decide), z8.other 16 (by decide), x4]),
    x28⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry

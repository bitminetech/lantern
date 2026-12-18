import LanternProofs.UpgradeBid
import LanternProofs.RISCV64.UpgradeBid.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeBid

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeBid
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.UpgradeBid

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

def log0 (e : Env) (a : Args) := [
    quiet e 0,
    quiet e 4,
    quiet e 8,
    rwEvent e 12 false (a.pre + descriptor a.preset) 8,
    quiet e 16,
    quiet e 20,
    rwEvent e 24 true (a.bid+0*8) 8]

theorem run0 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 0 u s) (bank : Copied m a 0 s.mem)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.pre))
    (g12 : s.reg 12 = addr (a.bid)) :
    ∃ v t, Ready e a.preset 28 v t ∧
      Segment e u s v t (log0 e a) ∧
      Copied m a 1 t.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.pre) ∧
      t.reg 12 = addr (a.bid) ∧
      t.reg 11 = addr (header a) := by
  let s0 := s
  have h0 : Ready e a.preset 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : Copied m a 0 s0.mem := bank
  obtain ⟨u4,s4,h4,p0,z0⟩ := writeReg h0 (by decide) (by decide) (high 17 (if a.preset = .mainnet then 0x29c else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode0 a.preset _ h0.board) (lantern_validator_room.retireGpr h0.agree h0.board 4 _ 17 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 0x29c else 3) 17)) rfl 17 (by decide)
    ((((if a.preset = .mainnet then 0x29c else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s4.reg 17 = addr (if a.preset = .mainnet then 0x29c000 else 0x3000) := by rw [z0.value];cases a.preset <;> rfl
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : Copied m a 0 s4.mem := by rw [m0]; exact b0
  obtain ⟨u8,s8,h8,p4,z4⟩ := writeReg h4 (by decide) (by decide) (addi 17 17 (if a.preset = .mainnet then 0x258 else 0x858))
    (by generalize a.preset = pr; cases pr <;> decide) (decode4 a.preset _ h4.board) (lantern_store_size.retireAddi _ _ h4.agree h4.board 17 17 (if a.preset = .mainnet then 0x258 else 0x858)) rfl 17 (by decide)
    (s4.reg 17 + ((if a.preset = .mainnet then 0x258 else 0x858) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s8.reg 17 = addr (descriptor a.preset) := by rw [z4.value,x0];cases a.preset <;> rfl
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : Copied m a 0 s8.mem := by rw [m4]; exact b4
  obtain ⟨u12,s12,h12,p8,z8⟩ := writeReg h8 (by decide) (by decide) (alu 17 10 17 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode8 a.preset _ h8.board) (lantern_store_size.retireAdd _ _ h8.agree h8.board 17 10 17) rfl 17 (by decide)
    (s8.reg 10 + s8.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have x8 : s12.reg 17 = addr (a.pre + descriptor a.preset) := by rw [z8.value,z4.other 10 (by decide),z0.other 10 (by decide),g10,x4];exact (BitVec.ofNat_add _ _).symm
  have m8 := z8.mem
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : Copied m a 0 s12.mem := by rw [m8]; exact b8
  have span12 : Input a (a.pre + descriptor a.preset) 8 := by
    have := he.headerFits
    have := Lantern.Proofs.UpgradeBid.fixed he
    constructor <;> omega
  obtain ⟨u16,s16,h16,p12,z12⟩ := load8 h12 (by decide) (by decide)
    11 (by decide) 17 0 (by generalize a.preset = pr; cases pr <;> decide) (decode12 a.preset _ h12.board) (a.pre + descriptor a.preset) (span12.fit he) (by have := he.preAligned;cases a.preset <;> simp only [descriptor] <;> omega)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (span12.read q hq))
    (by rw [x8];exact BitVec.add_zero _)
  have x12 : s16.reg 11 = addr (a.offset) :=
    z12.value.trans (congrArg addr (show readLE s12.mem (a.pre + descriptor a.preset) 8 = a.offset from (fromPre he span12 b12) |>.trans he.payload))
  have m12 := z12.mem
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : Copied m a 0 s16.mem := by rw [m12]; exact b12
  obtain ⟨u20,s20,h20,p16,z16⟩ := writeReg h16 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode16 a.preset _ h16.board) (lantern_store_size.retireAdd _ _ h16.agree h16.board 11 10 11) rfl 11 (by decide)
    (s16.reg 10 + s16.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have x16 : s20.reg 11 = addr (header a) := by rw [z16.value,z12.other 10 (by decide),z8.other 10 (by decide),z4.other 10 (by decide),z0.other 10 (by decide),g10,x12];exact (BitVec.ofNat_add _ _).symm
  have m16 := z16.mem
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : Copied m a 0 s20.mem := by rw [m16]; exact b16
  obtain ⟨u24,s24,h24,p20,z20⟩ := writeReg h20 (by decide) (by decide) (addi 13 0 248)
    (by generalize a.preset = pr; cases pr <;> decide) (decode20 a.preset _ h20.board) (lantern_store_size.retireAddi _ _ h20.agree h20.board 13 0 248) rfl 13 (by decide)
    (s20.reg 0 + (248 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have x20 : s24.reg 13 = addr (248) := by rw [z20.value];rfl
  have m20 := z20.mem
  have k24 := k20.put z20 (by unfold Guard;decide)
  have b24 : Copied m a 0 s24.mem := by rw [m20]; exact b20
  obtain ⟨u28,s28,h28,p24,r24,wr24⟩ := storeOutput ha h24 (by decide) (by decide)
    13 12 0 (by generalize a.preset = pr; cases pr <;> decide) (decode24 a.preset _ h24.board)
    (he.wordFits (d:=0*8) (by decide)) (by have := he.dstAligned;unfold dst;omega) (by rw [z20.other 12 (by decide),z16.other 12 (by decide),z12.other 12 (by decide),z8.other 12 (by decide),z4.other 12 (by decide),z0.other 12 (by decide),g12];exact BitVec.add_zero _)
    (output (a:=a) (j:=0) (by decide)) (x:=248) x20 (by decide)
  have k28 : Held e s28 := fun d hd ne => (r24 _).trans (k24 d hd ne)
  have b28 := record b24 he (by decide) (by decide) wr24 (by rfl)
  exact ⟨_,
    _,
    h28,
    ((((((p0.join p4).join p8).join p12).join p16).join p20).join p24),
    b28,
    k28,
    (by rw [r24 10, z20.other 10 (by decide), z16.other 10 (by decide), z12.other 10 (by decide), z8.other 10 (by decide), z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [r24 12, z20.other 12 (by decide), z16.other 12 (by decide), z12.other 12 (by decide), z8.other 12 (by decide), z4.other 12 (by decide), z0.other 12 (by decide), g12]),
    (by rw [r24 11, z20.other 11 (by decide), x16])⟩

end Lantern.Proofs.RISCV64.UpgradeBid

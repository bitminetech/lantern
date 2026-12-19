import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def queueLog (e : Env) (a : Args) : List Event := [
    quiet e 12,
    quiet e 16,
    quiet e 20,
    quiet e 24,
    rwEvent e 28 false (field a+8) 8,
    quiet e 32]


theorem runQueue (ha : admitted e m a) (he : Entry m a)
    (valid : ¬limit a < a.used)
    (h : Ready e a.preset 12 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.number))
    (g12 : s.reg 12 = addr (limit a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (a.used)) :
    ∃ v t, Ready e a.preset (if space a < a.queued then 40 else 36) v t ∧
      Segment e u s v t (queueLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.number) ∧
      t.reg 12 = addr (space a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (field a) ∧
      t.reg 14 = addr (a.queued) := by
  let s12 := s
  have h12 : Ready e a.preset 12 u s12 := h
  have k12 : Held e s12 := keep
  have b12 : s12.mem = m := orig
  obtain ⟨u16,s16,h16,p12,z12⟩ := writeReg h12 (by decide) (by decide) (alu 12 12 14 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode12 a.preset _ h12.board) (lantern_validator_room.retireSub _ _ h12.agree h12.board 12 12 14) rfl 12 (by decide)
    (s12.reg 12 - s12.reg 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  have x12 : s16.reg 12 = addr (space a) := by rw [z12.value,g12,g14];exact spaceEq valid
  have m12 := z12.mem
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : s16.mem = m := by rw [m12];exact b12
  obtain ⟨u20,s20,h20,p16,z16⟩ := writeReg h16 (by decide) (by decide) (high 15 (if a.preset = .mainnet then 0x29d else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode16 a.preset _ h16.board) (lantern_validator_room.retireGpr h16.agree h16.board 4 _ 15 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 0x29d else 3) 15)) rfl 15 (by decide)
    ((((if a.preset = .mainnet then 0x29d else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have x16 : s20.reg 15 = addr (if a.preset = .mainnet then 0x29d000 else 0x3000) := by rw [z16.value];cases a.preset <;> rfl
  have m16 := z16.mem
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : s20.mem = m := by rw [m16];exact b16
  obtain ⟨u24,s24,h24,p20,z20⟩ := writeReg h20 (by decide) (by decide) (addi 15 15 (if a.preset = .mainnet then 1808 else 3352))
    (by generalize a.preset = pr; cases pr <;> decide) (decode20 a.preset _ h20.board) (lantern_store_size.retireAddi _ _ h20.agree h20.board 15 15 (if a.preset = .mainnet then 1808 else 3352)) rfl 15 (by decide)
    (s20.reg 15 + ((if a.preset = .mainnet then 1808 else 3352) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have x20 : s24.reg 15 = addr (AddBuilderToRegistry.lastField a.preset) := by rw [z20.value,x16];cases a.preset <;> rfl
  have m20 := z20.mem
  have k24 := k20.put z20 (by unfold Guard;decide)
  have b24 : s24.mem = m := by rw [m20];exact b20
  obtain ⟨u28,s28,h28,p24,z24⟩ := writeReg h24 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode24 a.preset _ h24.board) (lantern_store_size.retireAdd _ _ h24.agree h24.board 15 10 15) rfl 15 (by decide)
    (s24.reg 10 + s24.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have x24 : s28.reg 15 = addr (field a) := by rw [z24.value,z20.other 10 (by decide),z16.other 10 (by decide),z12.other 10 (by decide),g10,x20];exact (BitVec.ofNat_add (a.state) (AddBuilderToRegistry.lastField a.preset)).symm
  have m24 := z24.mem
  have k28 := k24.put z24 (by unfold Guard;decide)
  have b28 : s28.mem = m := by rw [m24];exact b24
  obtain ⟨u32,s32,h32,p28,z28⟩ := load8 h28 (by decide) (by decide)
    14 (by decide) 15 8 (by generalize a.preset = pr; cases pr <;> decide) (decode28 a.preset _ h28.board) (field a+8) (fieldSpan he 8 (.inr rfl)).fit (fieldSpan he 8 (.inr rfl)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he 8 (.inr rfl)).rd q hq))
    (by rw [x24];exact (BitVec.ofNat_add (field a) 8).symm)
  have x28 : s32.reg 14 = addr (a.queued) :=
    z28.value.trans (congrArg addr (show readLE s28.mem (field a+8) 8 = a.queued from by rw [b28];exact he.length))
  have m28 := z28.mem
  have k32 := k28.put z28 (by unfold Guard;decide)
  have b32 : s32.mem = m := by rw [m28];exact b28
  obtain ⟨u36,s36,h36,p32,m32,r32⟩ := jump32 h32 (space a < a.queued) (by rw [z28.other 12 (by decide),z24.other 12 (by decide),z20.other 12 (by decide),z16.other 12 (by decide),x12,x28,AddBuilderToRegistry.addrVal (spaceLt a),AddBuilderToRegistry.addrVal (he.queuedLt)])
  have k36 : Held e s36 := fun d hd ne => (r32 _).trans (k32 d hd ne)
  have b36 : s36.mem = m := by rw [m32];exact b32
  exact ⟨_,
    _,
    h36,
    (((((p12.join p16).join p20).join p24).join p28).join p32),
    b36,
    k36,
    (by rw [r32 10, z28.other 10 (by decide), z24.other 10 (by decide), z20.other 10 (by decide), z16.other 10 (by decide), z12.other 10 (by decide), g10]),
    (by rw [r32 11, z28.other 11 (by decide), z24.other 11 (by decide), z20.other 11 (by decide), z16.other 11 (by decide), z12.other 11 (by decide), g11]),
    (by rw [r32 12, z28.other 12 (by decide), z24.other 12 (by decide), z20.other 12 (by decide), z16.other 12 (by decide), x12]),
    (by rw [r32 13, z28.other 13 (by decide), z24.other 13 (by decide), z20.other 13 (by decide), z16.other 13 (by decide), z12.other 13 (by decide), g13]),
    (by rw [r32 15, z28.other 15 (by decide), x24]),
    (by rw [r32 14, x28])⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals

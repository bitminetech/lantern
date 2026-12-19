import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}

open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)

def limitLog (e : Env) (a : Args) : List Event := [
    rwEvent e 12 false (a.prior+16) 8,
    quiet e 16,
    quiet e 20]


theorem runLimit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 12 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.number))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.mode (if limit a-1 < a.used then 628 else 24) v t ∧
      Segment e u s v t (limitLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.number) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a-1) := by
  let s12 := s
  have h12 : Ready e a.mode 12 u s12 := h
  have k12 : Held e s12 := keep
  have b12 : s12.mem = m := orig
  obtain ⟨u16,s16,h16,p12,z12⟩ := load8 h12 (by decide) (by decide)
    28 (by decide) 12 16 (by generalize a.mode = pr; cases pr <;> decide) (decode12 a.mode _ h12.board) (a.prior+16) (priorSpan he (off:=16) (by decide) (by omega)).fit (priorSpan he (off:=16) (by decide) (by omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((priorSpan he (off:=16) (by decide) (by omega)).rd q hq))
    (by rw [g12];exact (BitVec.ofNat_add (a.prior) 16).symm)
  have x12 : s16.reg 28 = addr (a.used) :=
    z12.value.trans (congrArg addr (show readLE s12.mem (a.prior+16) 8 = a.used from by rw [b12];exact he.priorSize))
  have m12 := z12.mem
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : s16.mem = m := by rw [m12];exact b12
  obtain ⟨u20,s20,h20,p16,z16⟩ := writeReg h16 (by decide) (by decide) (addi 31 0 (if a.mode.preset = .mainnet then 15 else 3))
    (by generalize a.mode = pr; cases pr <;> decide) (decode16 a.mode _ h16.board) (lantern_store_size.retireAddi _ _ h16.agree h16.board 31 0 (if a.mode.preset = .mainnet then 15 else 3)) rfl 31 (by decide)
    (s16.reg 0 + ((if a.mode.preset = .mainnet then 15 else 3) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have x16 : s20.reg 31 = addr (limit a-1) := by rw [z16.value,show s16.reg 0 = 0 from rfl];unfold limit maxCount;unfold Args.mode;cases a.preset <;> cases a.era <;> rfl
  have m16 := z16.mem
  have k20 := k16.put z16 (by unfold Guard;decide)
  have b20 : s20.mem = m := by rw [m16];exact b16
  obtain ⟨u24,s24,h24,p20,m20,r20⟩ := jump20 h20 (limit a-1 < a.used) (by rw [x16,z16.other 28 (by decide),x12,addrVal (show limit a-1 < 2^64 by have := limitLt a;omega),addrVal he.usedLt])
  have k24 : Held e s24 := fun d hd ne => (r20 _).trans (k20 d hd ne)
  have b24 : s24.mem = m := by rw [m20];exact b20
  exact ⟨_,
    _,
    h24,
    ((p12.join p16).join p20),
    b24,
    k24,
    (by rw [r20 10, z16.other 10 (by decide), z12.other 10 (by decide), g10]),
    (by rw [r20 11, z16.other 11 (by decide), z12.other 11 (by decide), g11]),
    (by rw [r20 12, z16.other 12 (by decide), z12.other 12 (by decide), g12]),
    (by rw [r20 14, z16.other 14 (by decide), z12.other 14 (by decide), g14]),
    (by rw [r20 28, z16.other 28 (by decide), x12]),
    (by rw [r20 31, x16])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

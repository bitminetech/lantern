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

def scratchLog (e : Env) (a : Args) : List Event := [
    rwEvent e 0 false (a.scratch) 8,
    quiet e 4,
    quiet e 8]


theorem runScratch (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.number))
    (g12 : s.reg 12 = addr (a.prior))
    (g13 : s.reg 13 = addr (a.scratch))
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.mode (if a.capacity < need a then 620 else 12) v t ∧
      Segment e u s v t (scratchLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.number) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) := by
  let s0 := s
  have h0 : Ready e a.mode 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = m := orig
  obtain ⟨u4,s4,h4,p0,z0⟩ := load8 h0 (by decide) (by decide)
    5 (by decide) 13 0 (by generalize a.mode = pr; cases pr <;> decide) (decode0 a.mode _ h0.board) (a.scratch) (scratchSpan he).fit (scratchSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((scratchSpan he).rd q hq))
    (by rw [g13];exact BitVec.add_zero _)
  have x0 : s4.reg 5 = addr (a.capacity) :=
    z0.value.trans (congrArg addr (show readLE s0.mem (a.scratch) 8 = a.capacity from by rw [b0];exact he.size))
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : s4.mem = m := by rw [m0];exact b0
  obtain ⟨u8,s8,h8,p4,z4⟩ := writeReg h4 (by decide) (by decide) (addi 31 0 (if a.mode.preset = .mainnet then 800 else 224))
    (by generalize a.mode = pr; cases pr <;> decide) (decode4 a.mode _ h4.board) (lantern_store_size.retireAddi _ _ h4.agree h4.board 31 0 (if a.mode.preset = .mainnet then 800 else 224)) rfl 31 (by decide)
    (s4.reg 0 + ((if a.mode.preset = .mainnet then 800 else 224) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s8.reg 31 = addr (need a) := by rw [z4.value,show s4.reg 0 = 0 from rfl];unfold need listBytes maxCount;unfold Args.mode;cases a.preset <;> cases a.era <;> rfl
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = m := by rw [m4];exact b4
  obtain ⟨u12,s12,h12,p8,m8,r8⟩ := jump8 h8 (a.capacity < need a) (by rw [x4,z4.other 5 (by decide),x0,addrVal (needLt a),addrVal he.capLt])
  have k12 : Held e s12 := fun d hd ne => (r8 _).trans (k8 d hd ne)
  have b12 : s12.mem = m := by rw [m8];exact b8
  exact ⟨_,
    _,
    h12,
    ((p0.join p4).join p8),
    b12,
    k12,
    (by rw [r8 10, z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [r8 11, z4.other 11 (by decide), z0.other 11 (by decide), g11]),
    (by rw [r8 12, z4.other 12 (by decide), z0.other 12 (by decide), g12]),
    (by rw [r8 14, z4.other 14 (by decide), z0.other 14 (by decide), g14])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

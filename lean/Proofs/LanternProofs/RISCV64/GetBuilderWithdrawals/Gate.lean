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

def gateLog (e : Env) (a : Args) : List Event := [
    rwEvent e 0 false (a.prior+16) 8,
    quiet e 4,
    quiet e 8]


theorem runGate (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 0 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.number))
    (g12 : s.reg 12 = addr (a.prior))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset (if limit a < a.used then 184 else 12) v t ∧
      Segment e u s v t (gateLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.number) ∧
      t.reg 12 = addr (limit a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (a.used) := by
  let s0 := s
  have h0 : Ready e a.preset 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = m := orig
  obtain ⟨u4,s4,h4,p0,z0⟩ := load8 h0 (by decide) (by decide)
    14 (by decide) 12 16 (by generalize a.preset = pr; cases pr <;> decide) (decode0 a.preset _ h0.board) (a.prior+16) (priorSpan he).fit (priorSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((priorSpan he).rd q hq))
    (by rw [g12];exact (BitVec.ofNat_add (a.prior) 16).symm)
  have x0 : s4.reg 14 = addr (a.used) :=
    z0.value.trans (congrArg addr (show readLE s0.mem (a.prior+16) 8 = a.used from by rw [b0];exact he.priorSize))
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : s4.mem = m := by rw [m0];exact b0
  obtain ⟨u8,s8,h8,p4,z4⟩ := writeReg h4 (by decide) (by decide) (addi 12 0 (if a.preset = .mainnet then 15 else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode4 a.preset _ h4.board) (lantern_store_size.retireAddi _ _ h4.agree h4.board 12 0 (if a.preset = .mainnet then 15 else 3)) rfl 12 (by decide)
    (s4.reg 0 + ((if a.preset = .mainnet then 15 else 3) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s8.reg 12 = addr (limit a) := by rw [z4.value,show s4.reg 0 = 0 from rfl];unfold limit maxCount;cases a.preset <;> rfl
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = m := by rw [m4];exact b4
  obtain ⟨u12,s12,h12,p8,m8,r8⟩ := jump8 h8 (limit a < a.used) (by rw [x4,z4.other 14 (by decide),x0,AddBuilderToRegistry.addrVal (limitLt a),AddBuilderToRegistry.addrVal (he.usedLt)])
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
    (by rw [r8 12, x4]),
    (by rw [r8 13, z4.other 13 (by decide), z0.other 13 (by decide), g13]),
    (by rw [r8 14, z4.other 14 (by decide), x0])⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals

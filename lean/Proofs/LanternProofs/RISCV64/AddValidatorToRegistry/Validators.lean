import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.RISCV64.AddValidatorToRegistry.Octet

noncomputable section
namespace Lantern.Proofs.RISCV64.AddValidatorToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry hiding shift
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Profile}

open Lantern.Reference.ForkDataRoot (Wrote)

def pathValidatorsLog (e : Env) (a : Args) : List Event := [
    rwEvent e 24 false (vh a) 8,
    rwEvent e 28 false (vh a+16) 8,
    quiet e 32,
    quiet e 36,
    quiet e 40]

theorem runValidators (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 24 u s)
    (keep : Held e s)
    (orig : s.mem = m)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount))
    (g14 : s.reg 14 = addr (vh a))
    (g15 : s.reg 15 = addr (a.count)) :
    ∃ v t, Ready e (profile a) (if failed a 1 then 416 else 44) v t ∧
      Segment e u s v t (pathValidatorsLog e a) ∧
      Held e t ∧
      t.mem = m ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.credentials) ∧
      t.reg 13 = addr (a.amount) ∧
      t.reg 14 = addr (vh a) ∧
      t.reg 15 = addr (a.count) ∧
      t.reg 17 = addr (a.val) ∧
      t.reg 5 = addr (a.bal) := by
  let s0 := s
  have h0 : Ready e (profile a) 24 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = m := orig
  obtain ⟨u1,s1,h1,p0,z0⟩ := load8 h0 (by decide) (by decide)
    17 (by decide) 14 0 (by generalize profile a = pr;cases pr <;> decide) (decode24 (profile a) _ h0.board) (vh a) (valLoc he).fit (valLoc he).al
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((valLoc he).rd q hq)) (by rw [g14];exact plusAddr _ 0 _ rfl)
  have x0 : s1.reg 17 = addr (a.val) :=
    z0.value.trans (congrArg addr (show readLE s0.mem (vh a) 8 = a.val from (by rw [b0];exact he.valEq)))
  have m0 := z0.mem
  have k1 := k0.put z0 (by unfold Guard;decide)
  have b1 : s1.mem = m := by rw [m0];exact b0
  obtain ⟨u2,s2,h2,p1,z1⟩ := load8 h1 (by decide) (by decide)
    5 (by decide) 14 16 (by generalize profile a = pr;cases pr <;> decide) (decode28 (profile a) _ h1.board) (vh a+16) (balLoc he).fit (balLoc he).al
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((balLoc he).rd q hq)) (by rw [z0.other 14 (by decide),g14];exact plusAddr _ 16 _ rfl)
  have x1 : s2.reg 5 = addr (a.bal) :=
    z1.value.trans (congrArg addr (show readLE s1.mem (vh a+16) 8 = a.bal from (by rw [b1];exact he.balEq)))
  have m1 := z1.mem
  have k2 := k1.put z1 (by unfold Guard;decide)
  have b2 : s2.mem = m := by rw [m1];exact b1
  obtain ⟨u3,s3,h3,p2,z2⟩ := writeReg h2 (by decide) (by decide) (alu 16 5 17 .SUB)
    (by generalize profile a = pr;cases pr <;> decide) (decode32 (profile a) _ h2.board) (lantern_validator_room.retireSub _ _ h2.agree h2.board 16 5 17) rfl 16 (by decide)
    (s2.reg 5 - s2.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have x2 : s3.reg 16 = addr ((a.bal-a.val)) := by rw [z2.value,x1,z1.other 17 (by decide),x0];exact minusAddr (by have := bounds he;omega)
  have m2 := z2.mem
  have k3 := k2.put z2 (by unfold Guard;decide)
  have b3 : s3.mem = m := by rw [m2];exact b2
  obtain ⟨u4,s4,h4,p3,z3⟩ := writeReg h3 (by decide) (by decide) (shift 16 16 7 .SRLI)
    (by generalize profile a = pr;cases pr <;> decide) (decode36 (profile a) _ h3.board) (lantern_validator_room.retireSrl _ _ h3.agree h3.board 16 16 (7 : BitVec 6)) rfl 16 (by decide)
    (s3.reg 16 >>> (7 : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  have x3 : s4.reg 16 = addr ((a.bal-a.val)/128) := by rw [z3.value,x2];exact divAddr 7 (by have := bounds he;omega)
  have m3 := z3.mem
  have k4 := k3.put z3 (by unfold Guard;decide)
  have b4 : s4.mem = m := by rw [m3];exact b3
  obtain ⟨u5,s5,h5,p4,m4,r4⟩ := jump40 h4 (failed a 1) (by rw [x3,z3.other 15 (by decide),z2.other 15 (by decide),z1.other 15 (by decide),z0.other 15 (by decide),g15,ltAddr he.countLt,ltAddr (by have := bounds he;omega)];rfl)
  have k5 : Held e s5 := fun d h nd => (r4 _).trans (k4 d h nd)
  have b5 : s5.mem = m := by rw [m4];exact b4
  exact ⟨_,
    _,
    h5,
    ((((p0.join p1).join p2).join p3).join p4),
    k5,
    b5,
    by rw [r4 10,z3.other 10 (by decide),z2.other 10 (by decide),z1.other 10 (by decide),z0.other 10 (by decide),g10],
    by rw [r4 11,z3.other 11 (by decide),z2.other 11 (by decide),z1.other 11 (by decide),z0.other 11 (by decide),g11],
    by rw [r4 12,z3.other 12 (by decide),z2.other 12 (by decide),z1.other 12 (by decide),z0.other 12 (by decide),g12],
    by rw [r4 13,z3.other 13 (by decide),z2.other 13 (by decide),z1.other 13 (by decide),z0.other 13 (by decide),g13],
    by rw [r4 14,z3.other 14 (by decide),z2.other 14 (by decide),z1.other 14 (by decide),z0.other 14 (by decide),g14],
    by rw [r4 15,z3.other 15 (by decide),z2.other 15 (by decide),z1.other 15 (by decide),z0.other 15 (by decide),g15],
    by rw [r4 17,z3.other 17 (by decide),z2.other 17 (by decide),z1.other 17 (by decide),x0],
    by rw [r4 5,z3.other 5 (by decide),z2.other 5 (by decide),x1]⟩

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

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

def pathCurrentLog (e : Env) (a : Args) : List Event := [
    rwEvent e 96 false (ph a+160) 8,
    quiet e 100,
    quiet e 104]

theorem runCurrent (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e (profile a) 96 u s)
    (keep : Held e s)
    (orig : s.mem = m)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount))
    (g14 : s.reg 14 = addr (vh a))
    (g15 : s.reg 15 = addr (a.count))
    (g17 : s.reg 17 = addr (a.val))
    (g5 : s.reg 5 = addr (a.bal))
    (g6 : s.reg 6 = addr (ph a))
    (g7 : s.reg 7 = addr (a.prev))
    (g28 : s.reg 28 = addr (a.count+1))
    (g29 : s.reg 29 = addr (a.curr)) :
    ∃ v t, Ready e (profile a) (if failed a 5 then 416 else 108) v t ∧
      Segment e u s v t (pathCurrentLog e a) ∧
      Held e t ∧
      t.mem = m ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.credentials) ∧
      t.reg 13 = addr (a.amount) ∧
      t.reg 14 = addr (vh a) ∧
      t.reg 15 = addr (a.count) ∧
      t.reg 17 = addr (a.val) ∧
      t.reg 5 = addr (a.bal) ∧
      t.reg 6 = addr (ph a) ∧
      t.reg 7 = addr (a.prev) ∧
      t.reg 28 = addr (a.count+1) ∧
      t.reg 29 = addr (a.curr) ∧
      t.reg 30 = addr (a.scores) := by
  let s0 := s
  have h0 : Ready e (profile a) 96 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = m := orig
  obtain ⟨u1,s1,h1,p0,z0⟩ := load8 h0 (by decide) (by decide)
    30 (by decide) 6 160 (by generalize profile a = pr;cases pr <;> decide) (decode96 (profile a) _ h0.board) (ph a+160) (scoreLoc he hf).fit (scoreLoc he hf).al
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((scoreLoc he hf).rd q hq)) (by rw [g6];exact plusAddr _ 160 _ rfl)
  have x0 : s1.reg 30 = addr (a.scores) :=
    z0.value.trans (congrArg addr (show readLE s0.mem (ph a+160) 8 = a.scores from (by rw [b0];exact (he.extra hf).scoresEq)))
  have m0 := z0.mem
  have k1 := k0.put z0 (by unfold Guard;decide)
  have b1 : s1.mem = m := by rw [m0];exact b0
  obtain ⟨u2,s2,h2,p1,z1⟩ := writeReg h1 (by decide) (by decide) (alu 16 30 29 .SUB)
    (by generalize profile a = pr;cases pr <;> decide) (decode100 (profile a) _ h1.board) (lantern_validator_room.retireSub _ _ h1.agree h1.board 16 30 29) rfl 16 (by decide)
    (s1.reg 30 - s1.reg 29) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have x1 : s2.reg 16 = addr ((a.scores-a.curr)) := by rw [z1.value,x0,z0.other 29 (by decide),g29];exact minusAddr (by have := bounds he;have := extraBounds he hf;omega)
  have m1 := z1.mem
  have k2 := k1.put z1 (by unfold Guard;decide)
  have b2 : s2.mem = m := by rw [m1];exact b1
  obtain ⟨u3,s3,h3,p2,m2,r2⟩ := jump104 h2 (failed a 5) (by rw [x1,z1.other 15 (by decide),z0.other 15 (by decide),g15,ltAddr he.countLt,ltAddr (by have := bounds he;have := extraBounds he hf;omega)];rfl)
  have k3 : Held e s3 := fun d h nd => (r2 _).trans (k2 d h nd)
  have b3 : s3.mem = m := by rw [m2];exact b2
  exact ⟨_,
    _,
    h3,
    ((p0.join p1).join p2),
    k3,
    b3,
    by rw [r2 10,z1.other 10 (by decide),z0.other 10 (by decide),g10],
    by rw [r2 11,z1.other 11 (by decide),z0.other 11 (by decide),g11],
    by rw [r2 12,z1.other 12 (by decide),z0.other 12 (by decide),g12],
    by rw [r2 13,z1.other 13 (by decide),z0.other 13 (by decide),g13],
    by rw [r2 14,z1.other 14 (by decide),z0.other 14 (by decide),g14],
    by rw [r2 15,z1.other 15 (by decide),z0.other 15 (by decide),g15],
    by rw [r2 17,z1.other 17 (by decide),z0.other 17 (by decide),g17],
    by rw [r2 5,z1.other 5 (by decide),z0.other 5 (by decide),g5],
    by rw [r2 6,z1.other 6 (by decide),z0.other 6 (by decide),g6],
    by rw [r2 7,z1.other 7 (by decide),z0.other 7 (by decide),g7],
    by rw [r2 28,z1.other 28 (by decide),z0.other 28 (by decide),g28],
    by rw [r2 29,z1.other 29 (by decide),z0.other 29 (by decide),g29],
    by rw [r2 30,z1.other 30 (by decide),x0]⟩

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

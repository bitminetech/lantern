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

def pathScoreWriteLog (e : Env) (a : Args) : List Event := [
    quiet e 168,
    quiet e 172,
    quiet e 176,
    rwEvent e 180 true (scoreEnd a) 8,
    rwEvent e 184 true (ph a+168) 8]

theorem runScoreWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 168 u s)
    (keep : Held e s)
    (bank : Bank m a 4 s.mem)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount))
    (g14 : s.reg 14 = addr (vh a))
    (g15 : s.reg 15 = addr (a.count))
    (g17 : s.reg 17 = addr (a.val))
    (g5 : s.reg 5 = addr (a.bal))
    (g6 : s.reg 6 = addr (ph a))
    (g28 : s.reg 28 = addr (a.count+1))
    (g30 : s.reg 30 = addr (a.scores)) :
    ∃ v t, Ready e (profile a) 188 v t ∧
      Segment e u s v t (pathScoreWriteLog e a) ∧
      Held e t ∧
      Bank m a 6 t.mem ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.credentials) ∧
      t.reg 13 = addr (a.amount) ∧
      t.reg 14 = addr (vh a) ∧
      t.reg 15 = addr (a.count) ∧
      t.reg 17 = addr (a.val) ∧
      t.reg 5 = addr (a.bal) ∧
      t.reg 28 = addr (a.count+1) := by
  let s0 := s
  have h0 : Ready e (profile a) 168 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : Bank m a 4 s0.mem := bank
  have hs := bank.ok
  have hf := bank.start (by decide)
  obtain ⟨u1,s1,h1,p0,z0⟩ := writeReg h0 (by decide) (by decide) (shift 16 15 3 .SLLI)
    (by generalize profile a = pr;cases pr <;> decide) (decode168 (profile a) _ h0.board) (lantern_validator_room.retireSll _ _ h0.agree h0.board 16 15 (3 : BitVec 6)) rfl 16 (by decide)
    (s0.reg 15 <<< (3 : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s1.reg 16 = addr (a.count*8) := by rw [z0.value,g15];exact timesAddr _ 3
  have m0 := z0.mem
  have k1 := k0.put z0 (by unfold Guard;decide)
  have b1 : Bank m a 4 s1.mem := by rw [m0];exact b0
  obtain ⟨u2,s2,h2,p1,z1⟩ := writeReg h1 (by decide) (by decide) (alu 30 10 30 .ADD)
    (by generalize profile a = pr;cases pr <;> decide) (decode172 (profile a) _ h1.board) (lantern_validator_room.retireAdd _ _ h1.agree h1.board 30 10 30) rfl 30 (by decide)
    (s1.reg 10 + s1.reg 30) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have x1 : s2.reg 30 = addr (a.state+a.scores) := by rw [z1.value,z0.other 10 (by decide),g10,z0.other 30 (by decide),g30];exact plusAddr _ _ _ rfl
  have m1 := z1.mem
  have k2 := k1.put z1 (by unfold Guard;decide)
  have b2 : Bank m a 4 s2.mem := by rw [m1];exact b1
  obtain ⟨u3,s3,h3,p2,z2⟩ := writeReg h2 (by decide) (by decide) (alu 30 30 16 .ADD)
    (by generalize profile a = pr;cases pr <;> decide) (decode176 (profile a) _ h2.board) (lantern_validator_room.retireAdd _ _ h2.agree h2.board 30 30 16) rfl 30 (by decide)
    (s2.reg 30 + s2.reg 16) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have x2 : s3.reg 30 = addr (a.state+a.scores+a.count*8) := by rw [z2.value,x1,z1.other 16 (by decide),x0];exact plusAddr _ _ _ rfl
  have m2 := z2.mem
  have k3 := k2.put z2 (by unfold Guard;decide)
  have b3 : Bank m a 4 s3.mem := by rw [m2];exact b2
  obtain ⟨u4,s4,h4,p3,r3,w3⟩ := storeOutput ha h3 (by decide) (by decide) 0 30 0 (by generalize profile a = pr;cases pr <;> decide) (decode180 (profile a) _ h3.board)
    (inactivityLoc he hs hf).fit (inactivityLoc he hs hf).al (by rw [x2];exact plusAddr _ 0 _ rfl) (inactivityLoc he hs hf).wr (x:=0) rfl (by decide)
  have k4 : Held e s4 := fun d h nd => (r3 _).trans (k3 d h nd)
  have b4 : Bank m a 5 s4.mem := b3.next he (by decide) w3
  obtain ⟨u5,s5,h5,p4,r4,w4⟩ := storeOutput ha h4 (by decide) (by decide) 28 6 168 (by generalize profile a = pr;cases pr <;> decide) (decode184 (profile a) _ h4.board)
    (scoreCountLoc he hf).fit (scoreCountLoc he hf).al (by rw [r3 6,z2.other 6 (by decide),z1.other 6 (by decide),z0.other 6 (by decide),g6];exact plusAddr _ 168 _ rfl) (scoreCountLoc he hf).wr (x:=a.count+1) (by rw [r3 28,z2.other 28 (by decide),z1.other 28 (by decide),z0.other 28 (by decide),g28]) (by have := bounds he;omega)
  have k5 : Held e s5 := fun d h nd => (r4 _).trans (k4 d h nd)
  have b5 : Bank m a 6 s5.mem := b4.next he (by decide) w4
  exact ⟨_,
    _,
    h5,
    ((((p0.join p1).join p2).join p3).join p4),
    k5,
    b5,
    by rw [r4 10,r3 10,z2.other 10 (by decide),z1.other 10 (by decide),z0.other 10 (by decide),g10],
    by rw [r4 11,r3 11,z2.other 11 (by decide),z1.other 11 (by decide),z0.other 11 (by decide),g11],
    by rw [r4 12,r3 12,z2.other 12 (by decide),z1.other 12 (by decide),z0.other 12 (by decide),g12],
    by rw [r4 13,r3 13,z2.other 13 (by decide),z1.other 13 (by decide),z0.other 13 (by decide),g13],
    by rw [r4 14,r3 14,z2.other 14 (by decide),z1.other 14 (by decide),z0.other 14 (by decide),g14],
    by rw [r4 15,r3 15,z2.other 15 (by decide),z1.other 15 (by decide),z0.other 15 (by decide),g15],
    by rw [r4 17,r3 17,z2.other 17 (by decide),z1.other 17 (by decide),z0.other 17 (by decide),g17],
    by rw [r4 5,r3 5,z2.other 5 (by decide),z1.other 5 (by decide),z0.other 5 (by decide),g5],
    by rw [r4 28,r3 28,z2.other 28 (by decide),z1.other 28 (by decide),z0.other 28 (by decide),g28]⟩

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

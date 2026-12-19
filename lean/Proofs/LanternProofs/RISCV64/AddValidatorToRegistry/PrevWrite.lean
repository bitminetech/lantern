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

def pathPrevWriteLog (e : Env) (a : Args) : List Event := [
    quiet e 136,
    quiet e 140,
    rwEvent e 144 true (previousEnd a) 1,
    rwEvent e 148 true (ph a+8) 8]

theorem runPrevWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 136 u s)
    (keep : Held e s)
    (bank : Bank m a 0 s.mem)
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
    (g29 : s.reg 29 = addr (a.curr))
    (g30 : s.reg 30 = addr (a.scores)) :
    ∃ v t, Ready e (profile a) 152 v t ∧
      Segment e u s v t (pathPrevWriteLog e a) ∧
      Held e t ∧
      Bank m a 2 t.mem ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.credentials) ∧
      t.reg 13 = addr (a.amount) ∧
      t.reg 14 = addr (vh a) ∧
      t.reg 15 = addr (a.count) ∧
      t.reg 17 = addr (a.val) ∧
      t.reg 5 = addr (a.bal) ∧
      t.reg 6 = addr (ph a) ∧
      t.reg 28 = addr (a.count+1) ∧
      t.reg 29 = addr (a.curr) ∧
      t.reg 30 = addr (a.scores) := by
  let s0 := s
  have h0 : Ready e (profile a) 136 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : Bank m a 0 s0.mem := bank
  have hs := bank.ok
  have hf := bank.start (by decide)
  obtain ⟨u1,s1,h1,p0,z0⟩ := writeReg h0 (by decide) (by decide) (alu 7 10 7 .ADD)
    (by generalize profile a = pr;cases pr <;> decide) (decode136 (profile a) _ h0.board) (lantern_validator_room.retireAdd _ _ h0.agree h0.board 7 10 7) rfl 7 (by decide)
    (s0.reg 10 + s0.reg 7) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s1.reg 7 = addr (a.state+a.prev) := by rw [z0.value,g10,g7];exact plusAddr _ _ _ rfl
  have m0 := z0.mem
  have k1 := k0.put z0 (by unfold Guard;decide)
  have b1 : Bank m a 0 s1.mem := by rw [m0];exact b0
  obtain ⟨u2,s2,h2,p1,z1⟩ := writeReg h1 (by decide) (by decide) (alu 7 7 15 .ADD)
    (by generalize profile a = pr;cases pr <;> decide) (decode140 (profile a) _ h1.board) (lantern_validator_room.retireAdd _ _ h1.agree h1.board 7 7 15) rfl 7 (by decide)
    (s1.reg 7 + s1.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have x1 : s2.reg 7 = addr (a.state+a.prev+a.count) := by rw [z1.value,x0,z0.other 15 (by decide),g15];exact plusAddr _ _ _ rfl
  have m1 := z1.mem
  have k2 := k1.put z1 (by unfold Guard;decide)
  have b2 : Bank m a 0 s2.mem := by rw [m1];exact b1
  obtain ⟨u3,s3,h3,p2,r2,w2⟩ := zeroByte ha h2 (by decide) (by decide) 7 (by generalize profile a = pr;cases pr <;> decide) (decode144 (profile a) _ h2.board)
    (previousLoc he hs hf) (by rw [x1];rfl)
  have k3 : Held e s3 := fun d h nd => (r2 _).trans (k2 d h nd)
  have b3 : Bank m a 1 s3.mem := b2.next he (by decide) w2
  obtain ⟨u4,s4,h4,p3,r3,w3⟩ := storeOutput ha h3 (by decide) (by decide) 28 6 8 (by generalize profile a = pr;cases pr <;> decide) (decode148 (profile a) _ h3.board)
    (prevCountLoc he hf).fit (prevCountLoc he hf).al (by rw [r2 6,z1.other 6 (by decide),z0.other 6 (by decide),g6];exact plusAddr _ 8 _ rfl) (prevCountLoc he hf).wr (x:=a.count+1) (by rw [r2 28,z1.other 28 (by decide),z0.other 28 (by decide),g28]) (by have := bounds he;omega)
  have k4 : Held e s4 := fun d h nd => (r3 _).trans (k3 d h nd)
  have b4 : Bank m a 2 s4.mem := b3.next he (by decide) w3
  exact ⟨_,
    _,
    h4,
    (((p0.join p1).join p2).join p3),
    k4,
    b4,
    by rw [r3 10,r2 10,z1.other 10 (by decide),z0.other 10 (by decide),g10],
    by rw [r3 11,r2 11,z1.other 11 (by decide),z0.other 11 (by decide),g11],
    by rw [r3 12,r2 12,z1.other 12 (by decide),z0.other 12 (by decide),g12],
    by rw [r3 13,r2 13,z1.other 13 (by decide),z0.other 13 (by decide),g13],
    by rw [r3 14,r2 14,z1.other 14 (by decide),z0.other 14 (by decide),g14],
    by rw [r3 15,r2 15,z1.other 15 (by decide),z0.other 15 (by decide),g15],
    by rw [r3 17,r2 17,z1.other 17 (by decide),z0.other 17 (by decide),g17],
    by rw [r3 5,r2 5,z1.other 5 (by decide),z0.other 5 (by decide),g5],
    by rw [r3 6,r2 6,z1.other 6 (by decide),z0.other 6 (by decide),g6],
    by rw [r3 28,r2 28,z1.other 28 (by decide),z0.other 28 (by decide),g28],
    by rw [r3 29,r2 29,z1.other 29 (by decide),z0.other 29 (by decide),g29],
    by rw [r3 30,r2 30,z1.other 30 (by decide),z0.other 30 (by decide),g30]⟩

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

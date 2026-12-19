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

def pathRecordLog (e : Env) (a : Args) : List Event := [
    quiet e 212,
    quiet e 216,
    quiet e 220,
    rwEvent e 224 true (vh a+8) 8,
    quiet e 228,
    quiet e 232,
    quiet e 236,
    quiet e 240]

theorem runRecord (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 212 u s)
    (keep : Held e s)
    (bank : Bank m a 8 s.mem)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount))
    (g14 : s.reg 14 = addr (vh a))
    (g15 : s.reg 15 = addr (a.count))
    (g17 : s.reg 17 = addr (a.val))
    (g28 : s.reg 28 = addr (a.count+1)) :
    ∃ v t, Ready e (profile a) 244 v t ∧
      Segment e u s v t (pathRecordLog e a) ∧
      Held e t ∧
      Bank m a 9 t.mem ∧
      t.reg 10 = addr (a.key) ∧
      t.reg 11 = addr (a.credentials) ∧
      t.reg 12 = addr (a.amount) ∧
      t.reg 13 = addr (vhEnd a) := by
  let s0 := s
  have h0 : Ready e (profile a) 212 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : Bank m a 8 s0.mem := bank
  obtain ⟨u1,s1,h1,p0,z0⟩ := writeReg h0 (by decide) (by decide) (shift 16 15 7 .SLLI)
    (by generalize profile a = pr;cases pr <;> decide) (decode212 (profile a) _ h0.board) (lantern_validator_room.retireSll _ _ h0.agree h0.board 16 15 (7 : BitVec 6)) rfl 16 (by decide)
    (s0.reg 15 <<< (7 : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s1.reg 16 = addr (a.count*128) := by rw [z0.value,g15];exact timesAddr _ 7
  have m0 := z0.mem
  have k1 := k0.put z0 (by unfold Guard;decide)
  have b1 : Bank m a 8 s1.mem := by rw [m0];exact b0
  obtain ⟨u2,s2,h2,p1,z1⟩ := writeReg h1 (by decide) (by decide) (alu 17 10 17 .ADD)
    (by generalize profile a = pr;cases pr <;> decide) (decode216 (profile a) _ h1.board) (lantern_validator_room.retireAdd _ _ h1.agree h1.board 17 10 17) rfl 17 (by decide)
    (s1.reg 10 + s1.reg 17) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have x1 : s2.reg 17 = addr (a.state+a.val) := by rw [z1.value,z0.other 10 (by decide),g10,z0.other 17 (by decide),g17];exact plusAddr _ _ _ rfl
  have m1 := z1.mem
  have k2 := k1.put z1 (by unfold Guard;decide)
  have b2 : Bank m a 8 s2.mem := by rw [m1];exact b1
  obtain ⟨u3,s3,h3,p2,z2⟩ := writeReg h2 (by decide) (by decide) (alu 17 17 16 .ADD)
    (by generalize profile a = pr;cases pr <;> decide) (decode220 (profile a) _ h2.board) (lantern_validator_room.retireAdd _ _ h2.agree h2.board 17 17 16) rfl 17 (by decide)
    (s2.reg 17 + s2.reg 16) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have x2 : s3.reg 17 = addr (a.state+a.val+a.count*128) := by rw [z2.value,x1,z1.other 16 (by decide),x0];exact plusAddr _ _ _ rfl
  have m2 := z2.mem
  have k3 := k2.put z2 (by unfold Guard;decide)
  have b3 : Bank m a 8 s3.mem := by rw [m2];exact b2
  obtain ⟨u4,s4,h4,p3,r3,w3⟩ := storeOutput ha h3 (by decide) (by decide) 28 14 8 (by generalize profile a = pr;cases pr <;> decide) (decode224 (profile a) _ h3.board)
    (countLoc he).fit (countLoc he).al (by rw [z2.other 14 (by decide),z1.other 14 (by decide),z0.other 14 (by decide),g14];exact plusAddr _ 8 _ rfl) (countLoc he).wr (x:=a.count+1) (by rw [z2.other 28 (by decide),z1.other 28 (by decide),z0.other 28 (by decide),g28]) (by have := bounds he;omega)
  have k4 : Held e s4 := fun d h nd => (r3 _).trans (k3 d h nd)
  have b4 : Bank m a 9 s4.mem := b3.next he (by decide) w3
  obtain ⟨u5,s5,h5,p4,z4⟩ := writeReg h4 (by decide) (by decide) (addi 10 11 0)
    (by generalize profile a = pr;cases pr <;> decide) (decode228 (profile a) _ h4.board) (lantern_validator_room.retireAddi _ _ h4.agree h4.board 10 11 0) rfl 10 (by decide)
    (s4.reg 11 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s5.reg 10 = addr (a.key) := by rw [z4.value,r3 11,z2.other 11 (by decide),z1.other 11 (by decide),z0.other 11 (by decide),g11];exact BitVec.add_zero _
  have m4 := z4.mem
  have k5 := k4.put z4 (by unfold Guard;decide)
  have b5 : Bank m a 9 s5.mem := by rw [m4];exact b4
  obtain ⟨u6,s6,h6,p5,z5⟩ := writeReg h5 (by decide) (by decide) (addi 11 12 0)
    (by generalize profile a = pr;cases pr <;> decide) (decode232 (profile a) _ h5.board) (lantern_validator_room.retireAddi _ _ h5.agree h5.board 11 12 0) rfl 11 (by decide)
    (s5.reg 12 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  have x5 : s6.reg 11 = addr (a.credentials) := by rw [z5.value,z4.other 12 (by decide),r3 12,z2.other 12 (by decide),z1.other 12 (by decide),z0.other 12 (by decide),g12];exact BitVec.add_zero _
  have m5 := z5.mem
  have k6 := k5.put z5 (by unfold Guard;decide)
  have b6 : Bank m a 9 s6.mem := by rw [m5];exact b5
  obtain ⟨u7,s7,h7,p6,z6⟩ := writeReg h6 (by decide) (by decide) (addi 12 13 0)
    (by generalize profile a = pr;cases pr <;> decide) (decode236 (profile a) _ h6.board) (lantern_validator_room.retireAddi _ _ h6.agree h6.board 12 13 0) rfl 12 (by decide)
    (s6.reg 13 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  have x6 : s7.reg 12 = addr (a.amount) := by rw [z6.value,z5.other 13 (by decide),z4.other 13 (by decide),r3 13,z2.other 13 (by decide),z1.other 13 (by decide),z0.other 13 (by decide),g13];exact BitVec.add_zero _
  have m6 := z6.mem
  have k7 := k6.put z6 (by unfold Guard;decide)
  have b7 : Bank m a 9 s7.mem := by rw [m6];exact b6
  obtain ⟨u8,s8,h8,p7,z7⟩ := writeReg h7 (by decide) (by decide) (addi 13 17 0)
    (by generalize profile a = pr;cases pr <;> decide) (decode240 (profile a) _ h7.board) (lantern_validator_room.retireAddi _ _ h7.agree h7.board 13 17 0) rfl 13 (by decide)
    (s7.reg 17 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  have x7 : s8.reg 13 = addr (a.state+a.val+a.count*128) := by rw [z7.value,z6.other 17 (by decide),z5.other 17 (by decide),z4.other 17 (by decide),r3 17,x2];exact BitVec.add_zero _
  have m7 := z7.mem
  have k8 := k7.put z7 (by unfold Guard;decide)
  have b8 : Bank m a 9 s8.mem := by rw [m7];exact b7
  exact ⟨_,
    _,
    h8,
    (((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7),
    k8,
    b8,
    by rw [z7.other 10 (by decide),z6.other 10 (by decide),z5.other 10 (by decide),x4],
    by rw [z7.other 11 (by decide),z6.other 11 (by decide),x5],
    by rw [z7.other 12 (by decide),x6],
    by rw [x7];rfl⟩

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

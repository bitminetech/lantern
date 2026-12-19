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

def pathBalanceWriteLog (e : Env) (a : Args) : List Event := [
    quiet e 188,
    quiet e 192,
    quiet e 196,
    rwEvent e 200 false (a.amount) 8,
    rwEvent e 204 true (bhEnd a) 8,
    rwEvent e 208 true (vh a+24) 8]

theorem runBalanceWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 188 u s)
    (keep : Held e s)
    (bank : Bank m a 6 s.mem)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount))
    (g14 : s.reg 14 = addr (vh a))
    (g15 : s.reg 15 = addr (a.count))
    (g17 : s.reg 17 = addr (a.val))
    (g5 : s.reg 5 = addr (a.bal))
    (g28 : s.reg 28 = addr (a.count+1)) :
    ∃ v t, Ready e (profile a) 212 v t ∧
      Segment e u s v t (pathBalanceWriteLog e a) ∧
      Held e t ∧
      Bank m a 8 t.mem ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.credentials) ∧
      t.reg 13 = addr (a.amount) ∧
      t.reg 14 = addr (vh a) ∧
      t.reg 15 = addr (a.count) ∧
      t.reg 17 = addr (a.val) ∧
      t.reg 28 = addr (a.count+1) := by
  let s0 := s
  have h0 : Ready e (profile a) 188 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : Bank m a 6 s0.mem := bank
  have hs := bank.ok
  obtain ⟨u1,s1,h1,p0,z0⟩ := writeReg h0 (by decide) (by decide) (shift 16 15 3 .SLLI)
    (by generalize profile a = pr;cases pr <;> decide) (decode188 (profile a) _ h0.board) (lantern_validator_room.retireSll _ _ h0.agree h0.board 16 15 (3 : BitVec 6)) rfl 16 (by decide)
    (s0.reg 15 <<< (3 : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s1.reg 16 = addr (a.count*8) := by rw [z0.value,g15];exact timesAddr _ 3
  have m0 := z0.mem
  have k1 := k0.put z0 (by unfold Guard;decide)
  have b1 : Bank m a 6 s1.mem := by rw [m0];exact b0
  obtain ⟨u2,s2,h2,p1,z1⟩ := writeReg h1 (by decide) (by decide) (alu 5 10 5 .ADD)
    (by generalize profile a = pr;cases pr <;> decide) (decode192 (profile a) _ h1.board) (lantern_validator_room.retireAdd _ _ h1.agree h1.board 5 10 5) rfl 5 (by decide)
    (s1.reg 10 + s1.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have x1 : s2.reg 5 = addr (a.state+a.bal) := by rw [z1.value,z0.other 10 (by decide),g10,z0.other 5 (by decide),g5];exact plusAddr _ _ _ rfl
  have m1 := z1.mem
  have k2 := k1.put z1 (by unfold Guard;decide)
  have b2 : Bank m a 6 s2.mem := by rw [m1];exact b1
  obtain ⟨u3,s3,h3,p2,z2⟩ := writeReg h2 (by decide) (by decide) (alu 5 5 16 .ADD)
    (by generalize profile a = pr;cases pr <;> decide) (decode196 (profile a) _ h2.board) (lantern_validator_room.retireAdd _ _ h2.agree h2.board 5 5 16) rfl 5 (by decide)
    (s2.reg 5 + s2.reg 16) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have x2 : s3.reg 5 = addr (a.state+a.bal+a.count*8) := by rw [z2.value,x1,z1.other 16 (by decide),x0];exact plusAddr _ _ _ rfl
  have m2 := z2.mem
  have k3 := k2.put z2 (by unfold Guard;decide)
  have b3 : Bank m a 6 s3.mem := by rw [m2];exact b2
  obtain ⟨u4,s4,h4,p3,z3⟩ := load8 h3 (by decide) (by decide)
    16 (by decide) 13 0 (by generalize profile a = pr;cases pr <;> decide) (decode200 (profile a) _ h3.board) (a.amount) he.amountFit he.amountAligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fun (w : Lantern.Reference.Address) (hw : Within a.amount 8 w) => show Readable a w from Or.inr (.inr (.inr hw))) q hq)) (by rw [z2.other 13 (by decide),z1.other 13 (by decide),z0.other 13 (by decide),g13];exact plusAddr _ 0 _ rfl)
  have x3 : s4.reg 16 = addr (u64At m a.amount) :=
    z3.value.trans (congrArg addr (show readLE s3.mem (a.amount) 8 = u64At m a.amount from (by exact b3.amount he)))
  have m3 := z3.mem
  have k4 := k3.put z3 (by unfold Guard;decide)
  have b4 : Bank m a 6 s4.mem := by rw [m3];exact b3
  obtain ⟨u5,s5,h5,p4,r4,w4⟩ := storeOutput ha h4 (by decide) (by decide) 16 5 0 (by generalize profile a = pr;cases pr <;> decide) (decode204 (profile a) _ h4.board)
    (balanceLoc he hs).fit (balanceLoc he hs).al (by rw [z3.other 5 (by decide),x2];exact plusAddr _ 0 _ rfl) (balanceLoc he hs).wr (x:=u64At m a.amount) (by rw [x3]) (ComputeForkVersion.u64At_lt _ _)
  have k5 : Held e s5 := fun d h nd => (r4 _).trans (k4 d h nd)
  have b5 : Bank m a 7 s5.mem := b4.next he (by decide) w4
  obtain ⟨u6,s6,h6,p5,r5,w5⟩ := storeOutput ha h5 (by decide) (by decide) 28 14 24 (by generalize profile a = pr;cases pr <;> decide) (decode208 (profile a) _ h5.board)
    (balCountLoc he).fit (balCountLoc he).al (by rw [r4 14,z3.other 14 (by decide),z2.other 14 (by decide),z1.other 14 (by decide),z0.other 14 (by decide),g14];exact plusAddr _ 24 _ rfl) (balCountLoc he).wr (x:=a.count+1) (by rw [r4 28,z3.other 28 (by decide),z2.other 28 (by decide),z1.other 28 (by decide),z0.other 28 (by decide),g28]) (by have := bounds he;omega)
  have k6 : Held e s6 := fun d h nd => (r5 _).trans (k5 d h nd)
  have b6 : Bank m a 8 s6.mem := b5.next he (by decide) w5
  exact ⟨_,
    _,
    h6,
    (((((p0.join p1).join p2).join p3).join p4).join p5),
    k6,
    b6,
    by rw [r5 10,r4 10,z3.other 10 (by decide),z2.other 10 (by decide),z1.other 10 (by decide),z0.other 10 (by decide),g10],
    by rw [r5 11,r4 11,z3.other 11 (by decide),z2.other 11 (by decide),z1.other 11 (by decide),z0.other 11 (by decide),g11],
    by rw [r5 12,r4 12,z3.other 12 (by decide),z2.other 12 (by decide),z1.other 12 (by decide),z0.other 12 (by decide),g12],
    by rw [r5 13,r4 13,z3.other 13 (by decide),z2.other 13 (by decide),z1.other 13 (by decide),z0.other 13 (by decide),g13],
    by rw [r5 14,r4 14,z3.other 14 (by decide),z2.other 14 (by decide),z1.other 14 (by decide),z0.other 14 (by decide),g14],
    by rw [r5 15,r4 15,z3.other 15 (by decide),z2.other 15 (by decide),z1.other 15 (by decide),z0.other 15 (by decide),g15],
    by rw [r5 17,r4 17,z3.other 17 (by decide),z2.other 17 (by decide),z1.other 17 (by decide),z0.other 17 (by decide),g17],
    by rw [r5 28,r4 28,z3.other 28 (by decide),z2.other 28 (by decide),z1.other 28 (by decide),z0.other 28 (by decide),g28]⟩

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

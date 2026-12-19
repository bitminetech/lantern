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

def pathLimitLog (e : Env) (a : Args) : List Event := [
    quiet e 0,
    quiet e 4,
    quiet e 8,
    rwEvent e 12 false (vh a+8) 8,
    quiet e 16,
    quiet e 20]

theorem runLimit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 0 u s)
    (keep : Held e s)
    (orig : s.mem = m)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount)) :
    ∃ v t, Ready e (profile a) (if failed a 0 then 416 else 24) v t ∧
      Segment e u s v t (pathLimitLog e a) ∧
      Held e t ∧
      t.mem = m ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.credentials) ∧
      t.reg 13 = addr (a.amount) ∧
      t.reg 14 = addr (vh a) ∧
      t.reg 15 = addr (a.count) := by
  let s0 := s
  have h0 : Ready e (profile a) 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = m := orig
  obtain ⟨u1,s1,h1,p0,z0⟩ := writeReg h0 (by decide) (by decide) (high 14 (match profile a with | .mainPhase => 128 | .mainAltair => 128 | .mainBellatrix => 128 | .mainElectra => 128 | .mainGloas => 128 | .miniPhase => 1 | .miniAltair => 1 | .miniBellatrix => 1 | .miniElectra => 1 | .miniGloas => 1))
    (by generalize profile a = pr;cases pr <;> decide) (decode0 (profile a) _ h0.board) (lantern_validator_room.retireGpr h0.agree h0.board 4 _ 14 _ (run_UTYPE_LUI _ (match profile a with | .mainPhase => 128 | .mainAltair => 128 | .mainBellatrix => 128 | .mainElectra => 128 | .mainGloas => 128 | .miniPhase => 1 | .miniAltair => 1 | .miniBellatrix => 1 | .miniElectra => 1 | .miniGloas => 1) 14)) rfl 14 (by decide)
    ((((match profile a with | .mainPhase => 128 | .mainAltair => 128 | .mainBellatrix => 128 | .mainElectra => 128 | .mainGloas => 128 | .miniPhase => 1 | .miniAltair => 1 | .miniBellatrix => 1 | .miniElectra => 1 | .miniGloas => 1) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s1.reg 14 = addr (((match profile a with | .mainPhase => 128 | .mainAltair => 128 | .mainBellatrix => 128 | .mainElectra => 128 | .mainGloas => 128 | .miniPhase => 1 | .miniAltair => 1 | .miniBellatrix => 1 | .miniElectra => 1 | .miniGloas => 1) : BitVec 20).toNat * 4096) := by rw [z0.value];generalize profile a = pp;cases pp <;> rfl
  have m0 := z0.mem
  have k1 := k0.put z0 (by unfold Guard;decide)
  have b1 : s1.mem = m := by rw [m0];exact b0
  obtain ⟨u2,s2,h2,p1,z1⟩ := writeReg h1 (by decide) (by decide) (addi 14 14 296)
    (by generalize profile a = pr;cases pr <;> decide) (decode4 (profile a) _ h1.board) (lantern_validator_room.retireAddi _ _ h1.agree h1.board 14 14 296) rfl 14 (by decide)
    (s1.reg 14 + (296 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have x1 : s2.reg 14 = addr (validators a.preset) := by rw [z1.value,x0];unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
  have m1 := z1.mem
  have k2 := k1.put z1 (by unfold Guard;decide)
  have b2 : s2.mem = m := by rw [m1];exact b1
  obtain ⟨u3,s3,h3,p2,z2⟩ := writeReg h2 (by decide) (by decide) (alu 14 10 14 .ADD)
    (by generalize profile a = pr;cases pr <;> decide) (decode8 (profile a) _ h2.board) (lantern_validator_room.retireAdd _ _ h2.agree h2.board 14 10 14) rfl 14 (by decide)
    (s2.reg 10 + s2.reg 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have x2 : s3.reg 14 = addr (a.state+validators a.preset) := by rw [z2.value,z1.other 10 (by decide),z0.other 10 (by decide),g10,x1];exact plusAddr _ _ _ rfl
  have m2 := z2.mem
  have k3 := k2.put z2 (by unfold Guard;decide)
  have b3 : s3.mem = m := by rw [m2];exact b2
  obtain ⟨u4,s4,h4,p3,z3⟩ := load8 h3 (by decide) (by decide)
    15 (by decide) 14 8 (by generalize profile a = pr;cases pr <;> decide) (decode12 (profile a) _ h3.board) (vh a+8) (countLoc he).fit (countLoc he).al
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((countLoc he).rd q hq)) (by rw [x2];exact plusAddr _ 8 _ rfl)
  have x3 : s4.reg 15 = addr (a.count) :=
    z3.value.trans (congrArg addr (show readLE s3.mem (vh a+8) 8 = a.count from (by rw [b3];exact he.countEq)))
  have m3 := z3.mem
  have k4 := k3.put z3 (by unfold Guard;decide)
  have b4 : s4.mem = m := by rw [m3];exact b3
  obtain ⟨u5,s5,h5,p4,z4⟩ := writeReg h4 (by decide) (by decide) (shift 16 15 (match profile a with | .mainPhase => 40 | .mainAltair => 40 | .mainBellatrix => 40 | .mainElectra => 40 | .mainGloas => 63 | .miniPhase => 40 | .miniAltair => 40 | .miniBellatrix => 40 | .miniElectra => 40 | .miniGloas => 63) .SRLI)
    (by generalize profile a = pr;cases pr <;> decide) (decode16 (profile a) _ h4.board) (lantern_validator_room.retireSrl _ _ h4.agree h4.board 16 15 ((match profile a with | .mainPhase => 40 | .mainAltair => 40 | .mainBellatrix => 40 | .mainElectra => 40 | .mainGloas => 63 | .miniPhase => 40 | .miniAltair => 40 | .miniBellatrix => 40 | .miniElectra => 40 | .miniGloas => 63) : BitVec 6)) rfl 16 (by decide)
    (s4.reg 15 >>> ((match profile a with | .mainPhase => 40 | .mainAltair => 40 | .mainBellatrix => 40 | .mainElectra => 40 | .mainGloas => 63 | .miniPhase => 40 | .miniAltair => 40 | .miniBellatrix => 40 | .miniElectra => 40 | .miniGloas => 63) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s5.reg 16 = (addr a.count >>> Lantern.Reference.AddValidatorToRegistry.shift a.fork) := by rw [z4.value,x3];unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
  have m4 := z4.mem
  have k5 := k4.put z4 (by unfold Guard;decide)
  have b5 : s5.mem = m := by rw [m4];exact b4
  obtain ⟨u6,s6,h6,p5,m5,r5⟩ := jump20 h5 (failed a 0) (by rw [x4,show s5.reg 0 = 0 by rfl];exact limitTest he)
  have k6 : Held e s6 := fun d h nd => (r5 _).trans (k5 d h nd)
  have b6 : s6.mem = m := by rw [m5];exact b5
  exact ⟨_,
    _,
    h6,
    (((((p0.join p1).join p2).join p3).join p4).join p5),
    k6,
    b6,
    by rw [r5 10,z4.other 10 (by decide),z3.other 10 (by decide),z2.other 10 (by decide),z1.other 10 (by decide),z0.other 10 (by decide),g10],
    by rw [r5 11,z4.other 11 (by decide),z3.other 11 (by decide),z2.other 11 (by decide),z1.other 11 (by decide),z0.other 11 (by decide),g11],
    by rw [r5 12,z4.other 12 (by decide),z3.other 12 (by decide),z2.other 12 (by decide),z1.other 12 (by decide),z0.other 12 (by decide),g12],
    by rw [r5 13,z4.other 13 (by decide),z3.other 13 (by decide),z2.other 13 (by decide),z1.other 13 (by decide),z0.other 13 (by decide),g13],
    by rw [r5 14,z4.other 14 (by decide),z3.other 14 (by decide),x2];rfl,
    by rw [r5 15,z4.other 15 (by decide),x3]⟩

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

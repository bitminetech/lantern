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

def pathScoresLog (e : Env) (a : Args) : List Event := [
    quiet e 108,
    quiet e 112,
    quiet e 116,
    rwEvent e 120 false (a.state+boundary a.preset a.fork) 8,
    quiet e 124,
    quiet e 128,
    quiet e 132]

theorem runScores (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e (profile a) 108 u s)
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
    (g29 : s.reg 29 = addr (a.curr))
    (g30 : s.reg 30 = addr (a.scores)) :
    ∃ v t, Ready e (profile a) (if failed a 6 then 416 else 136) v t ∧
      Segment e u s v t (pathScoresLog e a) ∧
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
  have h0 : Ready e (profile a) 108 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = m := orig
  obtain ⟨u1,s1,h1,p0,z0⟩ := writeReg h0 (by decide) (by decide) (high 16 (match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 668 | .mainElectra => 668 | .mainGloas => 668 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 3 | .miniElectra => 3 | .miniGloas => 3))
    (by generalize profile a = pr;cases pr <;> decide) (decode108 (profile a) _ h0.board) (lantern_validator_room.retireGpr h0.agree h0.board 4 _ 16 _ (run_UTYPE_LUI _ (match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 668 | .mainElectra => 668 | .mainGloas => 668 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 3 | .miniElectra => 3 | .miniGloas => 3) 16)) rfl 16 (by decide)
    ((((match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 668 | .mainElectra => 668 | .mainGloas => 668 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 3 | .miniElectra => 3 | .miniGloas => 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have x0 : s1.reg 16 = addr (((match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 668 | .mainElectra => 668 | .mainGloas => 668 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 3 | .miniElectra => 3 | .miniGloas => 3) : BitVec 20).toNat * 4096) := by rw [z0.value];generalize profile a = pp;cases pp <;> rfl
  have m0 := z0.mem
  have k1 := k0.put z0 (by unfold Guard;decide)
  have b1 : s1.mem = m := by rw [m0];exact b0
  obtain ⟨u2,s2,h2,p1,z1⟩ := writeReg h1 (by decide) (by decide) (addi 16 16 (match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 600 | .mainElectra => 600 | .mainGloas => 648 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 2136 | .miniElectra => 2136 | .miniGloas => 2184))
    (by generalize profile a = pr;cases pr <;> decide) (decode112 (profile a) _ h1.board) (lantern_validator_room.retireAddi _ _ h1.agree h1.board 16 16 (match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 600 | .mainElectra => 600 | .mainGloas => 648 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 2136 | .miniElectra => 2136 | .miniGloas => 2184)) rfl 16 (by decide)
    (s1.reg 16 + ((match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 600 | .mainElectra => 600 | .mainGloas => 648 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 2136 | .miniElectra => 2136 | .miniGloas => 2184) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have x1 : s2.reg 16 = addr (boundary a.preset a.fork) := by rw [z1.value,x0];unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
  have m1 := z1.mem
  have k2 := k1.put z1 (by unfold Guard;decide)
  have b2 : s2.mem = m := by rw [m1];exact b1
  obtain ⟨u3,s3,h3,p2,z2⟩ := writeReg h2 (by decide) (by decide) (alu 16 10 16 .ADD)
    (by generalize profile a = pr;cases pr <;> decide) (decode116 (profile a) _ h2.board) (lantern_validator_room.retireAdd _ _ h2.agree h2.board 16 10 16) rfl 16 (by decide)
    (s2.reg 10 + s2.reg 16) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have x2 : s3.reg 16 = addr (a.state+boundary a.preset a.fork) := by rw [z2.value,z1.other 10 (by decide),z0.other 10 (by decide),g10,x1];exact plusAddr _ _ _ rfl
  have m2 := z2.mem
  have k3 := k2.put z2 (by unfold Guard;decide)
  have b3 : s3.mem = m := by rw [m2];exact b2
  obtain ⟨u4,s4,h4,p3,z3⟩ := load8 h3 (by decide) (by decide)
    16 (by decide) 16 0 (by generalize profile a = pr;cases pr <;> decide) (decode120 (profile a) _ h3.board) (a.state+boundary a.preset a.fork) (stopLoc he hf).fit (stopLoc he hf).al
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((stopLoc he hf).rd q hq)) (by rw [x2];exact plusAddr _ 0 _ rfl)
  have x3 : s4.reg 16 = addr (a.stop) :=
    z3.value.trans (congrArg addr (show readLE s3.mem (a.state+boundary a.preset a.fork) 8 = a.stop from (by rw [b3];exact (he.extra hf).stopEq)))
  have m3 := z3.mem
  have k4 := k3.put z3 (by unfold Guard;decide)
  have b4 : s4.mem = m := by rw [m3];exact b3
  obtain ⟨u5,s5,h5,p4,z4⟩ := writeReg h4 (by decide) (by decide) (alu 16 16 30 .SUB)
    (by generalize profile a = pr;cases pr <;> decide) (decode124 (profile a) _ h4.board) (lantern_validator_room.retireSub _ _ h4.agree h4.board 16 16 30) rfl 16 (by decide)
    (s4.reg 16 - s4.reg 30) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s5.reg 16 = addr ((a.stop-a.scores)) := by rw [z4.value,x3,z3.other 30 (by decide),z2.other 30 (by decide),z1.other 30 (by decide),z0.other 30 (by decide),g30];exact minusAddr (by have := bounds he;have := extraBounds he hf;omega)
  have m4 := z4.mem
  have k5 := k4.put z4 (by unfold Guard;decide)
  have b5 : s5.mem = m := by rw [m4];exact b4
  obtain ⟨u6,s6,h6,p5,z5⟩ := writeReg h5 (by decide) (by decide) (shift 16 16 3 .SRLI)
    (by generalize profile a = pr;cases pr <;> decide) (decode128 (profile a) _ h5.board) (lantern_validator_room.retireSrl _ _ h5.agree h5.board 16 16 (3 : BitVec 6)) rfl 16 (by decide)
    (s5.reg 16 >>> (3 : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  have x5 : s6.reg 16 = addr ((a.stop-a.scores)/8) := by rw [z5.value,x4];exact divAddr 3 (by have := bounds he;have := extraBounds he hf;omega)
  have m5 := z5.mem
  have k6 := k5.put z5 (by unfold Guard;decide)
  have b6 : s6.mem = m := by rw [m5];exact b5
  obtain ⟨u7,s7,h7,p6,m6,r6⟩ := jump132 h6 (failed a 6) (by rw [x5,z5.other 15 (by decide),z4.other 15 (by decide),z3.other 15 (by decide),z2.other 15 (by decide),z1.other 15 (by decide),z0.other 15 (by decide),g15,ltAddr he.countLt,ltAddr (by have := bounds he;have := extraBounds he hf;omega)];rfl)
  have k7 : Held e s7 := fun d h nd => (r6 _).trans (k6 d h nd)
  have b7 : s7.mem = m := by rw [m6];exact b6
  exact ⟨_,
    _,
    h7,
    ((((((p0.join p1).join p2).join p3).join p4).join p5).join p6),
    k7,
    b7,
    by rw [r6 10,z5.other 10 (by decide),z4.other 10 (by decide),z3.other 10 (by decide),z2.other 10 (by decide),z1.other 10 (by decide),z0.other 10 (by decide),g10],
    by rw [r6 11,z5.other 11 (by decide),z4.other 11 (by decide),z3.other 11 (by decide),z2.other 11 (by decide),z1.other 11 (by decide),z0.other 11 (by decide),g11],
    by rw [r6 12,z5.other 12 (by decide),z4.other 12 (by decide),z3.other 12 (by decide),z2.other 12 (by decide),z1.other 12 (by decide),z0.other 12 (by decide),g12],
    by rw [r6 13,z5.other 13 (by decide),z4.other 13 (by decide),z3.other 13 (by decide),z2.other 13 (by decide),z1.other 13 (by decide),z0.other 13 (by decide),g13],
    by rw [r6 14,z5.other 14 (by decide),z4.other 14 (by decide),z3.other 14 (by decide),z2.other 14 (by decide),z1.other 14 (by decide),z0.other 14 (by decide),g14],
    by rw [r6 15,z5.other 15 (by decide),z4.other 15 (by decide),z3.other 15 (by decide),z2.other 15 (by decide),z1.other 15 (by decide),z0.other 15 (by decide),g15],
    by rw [r6 17,z5.other 17 (by decide),z4.other 17 (by decide),z3.other 17 (by decide),z2.other 17 (by decide),z1.other 17 (by decide),z0.other 17 (by decide),g17],
    by rw [r6 5,z5.other 5 (by decide),z4.other 5 (by decide),z3.other 5 (by decide),z2.other 5 (by decide),z1.other 5 (by decide),z0.other 5 (by decide),g5],
    by rw [r6 6,z5.other 6 (by decide),z4.other 6 (by decide),z3.other 6 (by decide),z2.other 6 (by decide),z1.other 6 (by decide),z0.other 6 (by decide),g6],
    by rw [r6 7,z5.other 7 (by decide),z4.other 7 (by decide),z3.other 7 (by decide),z2.other 7 (by decide),z1.other 7 (by decide),z0.other 7 (by decide),g7],
    by rw [r6 28,z5.other 28 (by decide),z4.other 28 (by decide),z3.other 28 (by decide),z2.other 28 (by decide),z1.other 28 (by decide),z0.other 28 (by decide),g28],
    by rw [r6 29,z5.other 29 (by decide),z4.other 29 (by decide),z3.other 29 (by decide),z2.other 29 (by decide),z1.other 29 (by decide),z0.other 29 (by decide),g29],
    by rw [r6 30,z5.other 30 (by decide),z4.other 30 (by decide),z3.other 30 (by decide),z2.other 30 (by decide),z1.other 30 (by decide),z0.other 30 (by decide),g30]⟩

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

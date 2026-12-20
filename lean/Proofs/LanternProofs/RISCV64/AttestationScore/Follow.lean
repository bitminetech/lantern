import LanternProofs.AttestationScore.Backend
import LanternProofs.RISCV64.AttestationScore.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.AttestationScore

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockFollow (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → (backend e m a).follow i n w j p s →
    ∃ t, (backend e m a).walkTest i n w j p t ∧ (backend e m a).segment s t (ticksFollow .riscv64) := by
  intro s i n w j p hi hj hp hs
  let s196 := s.cpu
  let u196 := s.sail
  obtain ⟨h196,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨u200,s200,h200,p196,v196,k196,m196⟩ := writeReg h196 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 5,.Regidx 30,.Regidx 30,lantern_store_size.mulOp))) (wide196 _) (decode196 _ _ h196.ready.board)
    (retireTimes h196.ready 30 30 5) rfl 30 (by decide) (addr (offset a j)) (by change cpuPut (cpuAdvance s196 4) 30 (mult_to_bits_half (l := 64) .Signed .Signed (s196.reg 30) (s196.reg 5) .Low) = _;rw [arg12,arg7,lowMul,← BitVec.ofNat_mul] <;> rfl) rfl
  obtain ⟨u204,s204,h204,p200,v200,k200,m200⟩ := writeReg h200 (by decide) (by decide) (alu 30 30 14 .ADD) (wide200 _) (decode200 _ _ h200.ready.board)
    (lantern_store_size.retireAdd _ _ h200.ready.agree h200.ready.board _ _ _) rfl 30 (by decide) (addr (node a j)) (by change cpuPut (cpuAdvance s200 4) 30 (s200.reg 30 + s200.reg 14) = _;rw [v196,((k196 14 (by decide)).trans arg3),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u176,s176,h176,p204,k204,m204⟩ := jumpStep h204 (by decide) (by decide) (jump (-28)) (wide204 _) (decode204 _ _ h204.ready.board)
    (ProduceInSlashing.retireJump _ _ h204.ready.agree h204.ready.board (-28) (by decide) (h204.ready.even (by decide) (by decide))) 176 rfl (by
      change (({s204 with pc := s204.pc + (-28 : Addr)} : CPU)) = _
      rw [h204.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u176,s176⟩,⟨h176,
      ((k204 11).trans ((k200 11 (by decide)).trans ((k196 11 (by decide)).trans arg0))),
      ((k204 12).trans ((k200 12 (by decide)).trans ((k196 12 (by decide)).trans arg1))),
      ((k204 13).trans ((k200 13 (by decide)).trans ((k196 13 (by decide)).trans arg2))),
      ((k204 14).trans ((k200 14 (by decide)).trans ((k196 14 (by decide)).trans arg3))),
      ((k204 15).trans ((k200 15 (by decide)).trans ((k196 15 (by decide)).trans arg4))),
      ((k204 16).trans ((k200 16 (by decide)).trans ((k196 16 (by decide)).trans arg5))),
      ((k204 17).trans ((k200 17 (by decide)).trans ((k196 17 (by decide)).trans arg6))),
      ((k204 5).trans ((k200 5 (by decide)).trans ((k196 5 (by decide)).trans arg7))),
      ((k204 6).trans ((k200 6 (by decide)).trans ((k196 6 (by decide)).trans arg8))),
      ((k204 7).trans ((k200 7 (by decide)).trans ((k196 7 (by decide)).trans arg9))),
      ((k204 28).trans ((k200 28 (by decide)).trans ((k196 28 (by decide)).trans arg10))),
      ((k204 29).trans ((k200 29 (by decide)).trans ((k196 29 (by decide)).trans arg11))),
      ((k204 30).trans v200),
      ((k204 31).trans ((k200 31 (by decide)).trans ((k196 31 (by decide)).trans arg13))),
      ((m204.trans (m200.trans m196))).trans mem⟩,
    (p196.join (p200.join p204))⟩

end Lantern.Proofs.RISCV64.AttestationScore

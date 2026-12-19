import LanternProofs.SlotsRoom
import LanternProofs.RISCV64.SlotsRoom.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.SlotsRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockRegistry (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, Cursor m a h [] → (backend e m a).atTrailer h s →
    ∃ t, (backend e m a).scratchAt h t ∧ (backend e m a).segment s t (registryLoad a h .riscv64) := by
  intro s h cur hs
  let s160 := s.cpu
  let u160 := s.sail
  obtain ⟨h160,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨u164,s164,h164,p160,v160,k160,m160⟩ := loadInput ha he h160 (by decide) (by decide) 7 15 8 (by decide) (tailWide (by decide) (by decide)) (decode160 _ _ h160.ready.board)
    (cur.endWord he (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 8) (a.reg) (cur.trailer.reg)
  obtain ⟨u168,s168,h168,p164,v164,k164,m164⟩ := writeReg h164 (by decide) (by decide) (alu 7 10 7 .ADD) (tailWide (by decide) (by decide)) (decode164 _ _ h164.ready.board)
    (lantern_store_size.retireAdd _ _ h164.ready.agree h164.ready.board _ _ _) rfl 7 (by decide) (addr (a.state+a.reg)) (by change cpuPut (cpuAdvance s164 4) 7 (s164.reg 10 + s164.reg 7) = _;rw [((k160 10 (by decide)).trans arg0),v160,addrPlus] <;> rfl) rfl
  obtain ⟨u172,s172,h172,p168,v168,k168,m168⟩ := loadInput ha he h168 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode168 _ _ h168.ready.board)
    (he.regWord) (by rw [v164];exact BitVec.add_zero _) (a.validators) (he.countEq)
  obtain ⟨u176,s176,h176,p172,v172,k172,m172⟩ := loadInput ha he h172 (by decide) (by decide) 28 15 16 (by decide) (tailWide (by decide) (by decide)) (decode172 _ _ h172.ready.board)
    (cur.endWord he (by decide) (by decide)) (by rw [((k168 15 (by decide)).trans ((k164 15 (by decide)).trans ((k160 15 (by decide)).trans arg2)))];exact addrPlus _ 16) (rate a.preset a.fork) (cur.trailer.rateEq)
  obtain ⟨u180,s180,h180,p176,v176,k176,m176⟩ := writeReg h176 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 5,.Regidx 28,.Regidx 28,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode176 _ _ h176.ready.board)
    (retireTimes h176.ready 28 28 5) rfl 28 (by decide) (addr (rate a.preset a.fork*a.epochs)) (by change cpuPut (cpuAdvance s176 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s176.reg 28) (s176.reg 5) .Low) = _;rw [v172,((k172 5 (by decide)).trans ((k168 5 (by decide)).trans ((k164 5 (by decide)).trans ((k160 5 (by decide)).trans arg4)))),lowMul,addrMul] <;> rfl) rfl
  obtain ⟨u184,s184,h184,p180,v180,k180,m180⟩ := writeReg h180 (by decide) (by decide) (alu 28 28 7 .ADD) (tailWide (by decide) (by decide)) (decode180 _ _ h180.ready.board)
    (lantern_store_size.retireAdd _ _ h180.ready.agree h180.ready.board _ _ _) rfl 28 (by decide) (addr (a.projected)) (by change cpuPut (cpuAdvance s180 4) 28 (s180.reg 28 + s180.reg 7) = _;rw [v176,((k176 7 (by decide)).trans ((k172 7 (by decide)).trans v168)),addrPlus,Nat.add_comm (rate a.preset a.fork * a.epochs) a.validators] <;> rfl) rfl
  exact ⟨⟨u184,s184⟩,⟨h184,
      ((k180 10 (by decide)).trans ((k176 10 (by decide)).trans ((k172 10 (by decide)).trans ((k168 10 (by decide)).trans ((k164 10 (by decide)).trans ((k160 10 (by decide)).trans arg0)))))),
      ((k180 14 (by decide)).trans ((k176 14 (by decide)).trans ((k172 14 (by decide)).trans ((k168 14 (by decide)).trans ((k164 14 (by decide)).trans ((k160 14 (by decide)).trans arg1)))))),
      ((k180 15 (by decide)).trans ((k176 15 (by decide)).trans ((k172 15 (by decide)).trans ((k168 15 (by decide)).trans ((k164 15 (by decide)).trans ((k160 15 (by decide)).trans arg2)))))),
      ((k180 29 (by decide)).trans ((k176 29 (by decide)).trans ((k172 29 (by decide)).trans ((k168 29 (by decide)).trans ((k164 29 (by decide)).trans ((k160 29 (by decide)).trans arg3)))))),
      ((k180 5 (by decide)).trans ((k176 5 (by decide)).trans ((k172 5 (by decide)).trans ((k168 5 (by decide)).trans ((k164 5 (by decide)).trans ((k160 5 (by decide)).trans arg4)))))),
      v180,
      ((m180.trans (m176.trans (m172.trans (m168.trans (m164.trans m160)))))).trans mem⟩,
    (p160.join (p164.join (p168.join (p172.join (p176.join p180)))))⟩

end Lantern.Proofs.RISCV64.SlotsRoom

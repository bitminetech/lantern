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

theorem blockBeginScan (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, Pending m a → (backend e m a).pending s →
    ∃ t, (backend e m a).scanning (a.state+a.current) a.sizes.length (a.current-a.prior) t ∧
      (backend e m a).segment s t (Lantern.Reference.SlotsRoom.beginScan a .riscv64) := by
  intro s v hs
  let s216 := s.cpu
  let u216 := s.sail
  obtain ⟨h216,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨u220,s220,h220,p216,v216,k216,m216⟩ := writeReg h216 (by decide) (by decide) (alu 7 10 7 .ADD) (tailWide (by decide) (by decide)) (decode216 _ _ h216.ready.board)
    (lantern_store_size.retireAdd _ _ h216.ready.agree h216.ready.board _ _ _) rfl 7 (by decide) (addr (a.state+a.prev)) (by change cpuPut (cpuAdvance s216 4) 7 (s216.reg 10 + s216.reg 7) = _;rw [arg0,arg1,addrPlus] <;> rfl) rfl
  obtain ⟨u224,s224,h224,p220,v220,k220,m220⟩ := loadInput ha he h220 (by decide) (by decide) 28 7 0 (by decide) (tailWide (by decide) (by decide)) (decode220 _ _ h220.ready.board)
    (show Grant a false (a.state+a.prev) from v.refWord (i:=0) he (by decide) (by decide)) (by rw [v216];exact BitVec.add_zero _) (a.prior) (v.prior)
  obtain ⟨u228,s228,h228,p224,v224,k224,m224⟩ := loadInput ha he h224 (by decide) (by decide) 11 7 16 (by decide) (tailWide (by decide) (by decide)) (decode224 _ _ h224.ready.board)
    (v.refWord (i:=16) he (by decide) (by decide)) (by rw [((k220 7 (by decide)).trans v216)];exact addrPlus _ 16) (a.current) (v.current)
  obtain ⟨u232,s232,h232,p228,v228,k228,m228⟩ := loadInput ha he h228 (by decide) (by decide) 12 7 24 (by decide) (tailWide (by decide) (by decide)) (decode228 _ _ h228.ready.board)
    (v.refWord (i:=24) he (by decide) (by decide)) (by rw [((k224 7 (by decide)).trans ((k220 7 (by decide)).trans v216))];exact addrPlus _ 24) (a.sizes.length) (v.count)
  obtain ⟨u236,s236,h236,p232,v232,k232,m232⟩ := writeReg h232 (by decide) (by decide) (alu 29 11 28 .SUB) (tailWide (by decide) (by decide)) (decode232 _ _ h232.ready.board)
    (lantern_validator_room.retireSub _ _ h232.ready.agree h232.ready.board 29 11 28) rfl 29 (by decide) (addr (a.current-a.prior)) (by change cpuPut (cpuAdvance s232 4) 29 (s232.reg 11 - s232.reg 28) = _;rw [((k228 11 (by decide)).trans v224),((k228 28 (by decide)).trans ((k224 28 (by decide)).trans v220)),addrMinus v.ordered] <;> rfl) rfl
  obtain ⟨u240,s240,h240,p236,v236,k236,m236⟩ := writeReg h236 (by decide) (by decide) (alu 11 10 11 .ADD) (tailWide (by decide) (by decide)) (decode236 _ _ h236.ready.board)
    (lantern_store_size.retireAdd _ _ h236.ready.agree h236.ready.board _ _ _) rfl 11 (by decide) (addr (a.state+a.current)) (by change cpuPut (cpuAdvance s236 4) 11 (s236.reg 10 + s236.reg 11) = _;rw [((k232 10 (by decide)).trans ((k228 10 (by decide)).trans ((k224 10 (by decide)).trans ((k220 10 (by decide)).trans ((k216 10 (by decide)).trans arg0))))),((k232 11 (by decide)).trans ((k228 11 (by decide)).trans v224)),addrPlus] <;> rfl) rfl
  exact ⟨⟨u240,s240⟩,⟨h240,
      ((k236 14 (by decide)).trans ((k232 14 (by decide)).trans ((k228 14 (by decide)).trans ((k224 14 (by decide)).trans ((k220 14 (by decide)).trans ((k216 14 (by decide)).trans arg3)))))),
      ((k236 5 (by decide)).trans ((k232 5 (by decide)).trans ((k228 5 (by decide)).trans ((k224 5 (by decide)).trans ((k220 5 (by decide)).trans ((k216 5 (by decide)).trans arg2)))))),
      v236,
      ((k236 12 (by decide)).trans ((k232 12 (by decide)).trans v228)),
      ((k236 29 (by decide)).trans v232),
      ((m236.trans (m232.trans (m228.trans (m224.trans (m220.trans m216)))))).trans mem⟩,
    (p216.join (p220.join (p224.join (p228.join (p232.join p236)))))⟩

end Lantern.Proofs.RISCV64.SlotsRoom

import LanternProofs.BlockRoom.Backend
import LanternProofs.RISCV64.BlockRoom.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.BlockRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockCurStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .phase0 → (backend e m a).curStart s →
    ∃ t, (backend e m a).newTest (a.state+a.first 32) a.current.length (a.extent-a.first 32) t ∧ (backend e m a).segment s t (ticksCurStart a .riscv64) := by
  intro s hp hs
  let s800 := s.cpu
  let u800 := s.sail
  obtain ⟨h800,arg0,arg1,arg2,mem⟩ := hs
  have vr := he.registry (phaseLegacy a hp)
  have vn := vr.current hp
  obtain ⟨u804,s804,h804,p800,v800,k800,m800⟩ := loadInput ha he h800 (by decide) (by decide) 6 15 32 (by decide) (tailWide (by decide) (by decide)) (decode800 _ _ h800.ready.board)
    (he.tableWord 32 (by decide) (by decide)) (by rw [arg1];exact addrPlus _ 32) (a.field 32) (he.layout 32 (by decide) (by decide))
  obtain ⟨u808,s808,h808,p804,v804,k804,m804⟩ := writeReg h804 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode804 _ _ h804.ready.board)
    (lantern_store_size.retireAdd _ _ h804.ready.agree h804.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 32)) (by change cpuPut (cpuAdvance s804 4) 6 (s804.reg 6 + s804.reg 10) = _;rw [v800,((k800 10 (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u812,s812,h812,p808,v808,k808,m808⟩ := loadInput ha he h808 (by decide) (by decide) 7 10 0 (by decide) (tailWide (by decide) (by decide)) (decode808 _ _ h808.ready.board)
    (he.sizeWord) (by rw [((k804 10 (by decide)).trans ((k800 10 (by decide)).trans arg0))];exact BitVec.add_zero _) (a.extent) (he.stateSize)
  obtain ⟨u816,s816,h816,p812,v812,k812,m812⟩ := loadInput ha he h812 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode812 _ _ h812.ready.board)
    (vn.start.word he) (by rw [((k808 6 (by decide)).trans v804)];exact BitVec.add_zero _) (a.first 32) (vn.start.value)
  obtain ⟨u820,s820,h820,p816,v816,k816,m816⟩ := writeReg h816 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode816 _ _ h816.ready.board)
    (lantern_validator_room.retireSub _ _ h816.ready.agree h816.ready.board 7 7 28) rfl 7 (by decide) (addr (a.extent-a.first 32)) (by change cpuPut (cpuAdvance s816 4) 7 (s816.reg 7 - s816.reg 28) = _;rw [((k812 7 (by decide)).trans v808),v812,addrMinus (Nat.le_trans (Nat.le_add_right _ _) vn.live)] <;> rfl) rfl
  obtain ⟨u824,s824,h824,p820,v820,k820,m820⟩ := loadInput ha he h820 (by decide) (by decide) 29 6 8 (by decide) (tailWide (by decide) (by decide)) (decode820 _ _ h820.ready.board)
    (vn.word he) (by rw [((k816 6 (by decide)).trans ((k812 6 (by decide)).trans ((k808 6 (by decide)).trans v804)))];exact addrPlus _ 8) (a.current.length) (vn.count)
  obtain ⟨u828,s828,h828,p824,v824,k824,m824⟩ := writeReg h824 (by decide) (by decide) (alu 28 28 10 .ADD) (tailWide (by decide) (by decide)) (decode824 _ _ h824.ready.board)
    (lantern_store_size.retireAdd _ _ h824.ready.agree h824.ready.board _ _ _) rfl 28 (by decide) (addr (a.state+a.first 32)) (by change cpuPut (cpuAdvance s824 4) 28 (s824.reg 28 + s824.reg 10) = _;rw [((k820 28 (by decide)).trans ((k816 28 (by decide)).trans v812)),((k820 10 (by decide)).trans ((k816 10 (by decide)).trans ((k812 10 (by decide)).trans ((k808 10 (by decide)).trans ((k804 10 (by decide)).trans ((k800 10 (by decide)).trans arg0)))))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  exact ⟨⟨u828,s828⟩,⟨h828,
      ((k824 5 (by decide)).trans ((k820 5 (by decide)).trans ((k816 5 (by decide)).trans ((k812 5 (by decide)).trans ((k808 5 (by decide)).trans ((k804 5 (by decide)).trans ((k800 5 (by decide)).trans arg2))))))),
      v824,
      ((k824 29 (by decide)).trans v820),
      ((k824 7 (by decide)).trans ((k820 7 (by decide)).trans v816)),
      ((m824.trans (m820.trans (m816.trans (m812.trans (m808.trans (m804.trans m800))))))).trans mem⟩,
    (p800.join (p804.join (p808.join (p812.join (p816.join (p820.join p824))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom

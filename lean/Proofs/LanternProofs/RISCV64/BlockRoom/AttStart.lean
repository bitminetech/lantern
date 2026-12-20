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

theorem blockAttStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .phase0 → (backend e m a).attStart s →
    ∃ t, (backend e m a).oldTest (a.state+a.first 24) a.prior.length (a.space 24) t ∧ (backend e m a).segment s t (ticksAttStart a .riscv64) := by
  intro s hp hs
  let s724 := s.cpu
  let u724 := s.sail
  obtain ⟨h724,arg0,arg1,arg2,mem⟩ := hs
  have vr := he.registry (phaseLegacy a hp)
  have vn := vr.prior hp
  obtain ⟨u728,s728,h728,p724,v724,k724,m724⟩ := loadInput ha he h724 (by decide) (by decide) 5 11 248 (by decide) (tailWide (by decide) (by decide)) (decode724 _ _ h724.ready.board)
    (he.bodyWord (p:=a.body+248) (by omega) (by have := he.bodyHeader;omega) (by have := he.bodyAligned;omega)) (by rw [arg1];exact addrPlus _ 248) (a.growth.attestations) (vr.attestations hp)
  obtain ⟨u732,s732,h732,p728,v728,k728,m728⟩ := writeReg h728 (by decide) (by decide) (addi 6 0 424) (tailWide (by decide) (by decide)) (decode728 _ _ h728.ready.board)
    (lantern_store_size.retireAddi _ _ h728.ready.agree h728.ready.board _ _ _) rfl 6 (by decide) (addr 424) (rfl) rfl
  obtain ⟨u736,s736,h736,p732,v732,k732,m732⟩ := writeReg h732 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 6,.Regidx 5,.Regidx 5,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode732 _ _ h732.ready.board)
    (retireTimes h732.ready 5 5 6) rfl 5 (by decide) (addr (a.attBytes)) (by change cpuPut (cpuAdvance s732 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed (s732.reg 5) (s732.reg 6) .Low) = _;rw [((k728 5 (by decide)).trans v724),v728,lowMul,addrMul,← attStride] <;> rfl) rfl
  obtain ⟨u740,s740,h740,p736,v736,k736,m736⟩ := loadInput ha he h736 (by decide) (by decide) 6 15 24 (by decide) (tailWide (by decide) (by decide)) (decode736 _ _ h736.ready.board)
    (he.tableWord 24 (by decide) (by decide)) (by rw [((k732 15 (by decide)).trans ((k728 15 (by decide)).trans ((k724 15 (by decide)).trans arg2)))];exact addrPlus _ 24) (a.field 24) (he.layout 24 (by decide) (by decide))
  obtain ⟨u744,s744,h744,p740,v740,k740,m740⟩ := writeReg h740 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode740 _ _ h740.ready.board)
    (lantern_store_size.retireAdd _ _ h740.ready.agree h740.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 24)) (by change cpuPut (cpuAdvance s740 4) 6 (s740.reg 6 + s740.reg 10) = _;rw [v736,((k736 10 (by decide)).trans ((k732 10 (by decide)).trans ((k728 10 (by decide)).trans ((k724 10 (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u748,s748,h748,p744,v744,k744,m744⟩ := loadInput ha he h744 (by decide) (by decide) 7 15 32 (by decide) (tailWide (by decide) (by decide)) (decode744 _ _ h744.ready.board)
    (he.tableWord 32 (by decide) (by decide)) (by rw [((k740 15 (by decide)).trans ((k736 15 (by decide)).trans ((k732 15 (by decide)).trans ((k728 15 (by decide)).trans ((k724 15 (by decide)).trans arg2)))))];exact addrPlus _ 32) (a.field 32) (he.layout 32 (by decide) (by decide))
  obtain ⟨u752,s752,h752,p748,v748,k748,m748⟩ := writeReg h748 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode748 _ _ h748.ready.board)
    (lantern_store_size.retireAdd _ _ h748.ready.agree h748.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 32)) (by change cpuPut (cpuAdvance s748 4) 7 (s748.reg 7 + s748.reg 10) = _;rw [v744,((k744 10 (by decide)).trans ((k740 10 (by decide)).trans ((k736 10 (by decide)).trans ((k732 10 (by decide)).trans ((k728 10 (by decide)).trans ((k724 10 (by decide)).trans arg0)))))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u756,s756,h756,p752,v752,k752,m752⟩ := loadInput ha he h752 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode752 _ _ h752.ready.board)
    ((vr.current hp).start.word he) (by rw [v748];exact BitVec.add_zero _) (a.first 32) ((vr.current hp).start.value)
  obtain ⟨u760,s760,h760,p756,v756,k756,m756⟩ := loadInput ha he h756 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode756 _ _ h756.ready.board)
    (vn.start.word he) (by rw [((k752 6 (by decide)).trans ((k748 6 (by decide)).trans ((k744 6 (by decide)).trans v740)))];exact BitVec.add_zero _) (a.first 24) (vn.start.value)
  obtain ⟨u764,s764,h764,p760,v760,k760,m760⟩ := writeReg h760 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode760 _ _ h760.ready.board)
    (lantern_validator_room.retireSub _ _ h760.ready.agree h760.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 24)) (by change cpuPut (cpuAdvance s760 4) 7 (s760.reg 7 - s760.reg 28) = _;rw [((k756 7 (by decide)).trans v752),v756,addrMinus (Nat.le_trans (Nat.le_add_right _ _) vn.live)] <;> rfl) rfl
  obtain ⟨u768,s768,h768,p764,v764,k764,m764⟩ := loadInput ha he h764 (by decide) (by decide) 29 6 8 (by decide) (tailWide (by decide) (by decide)) (decode764 _ _ h764.ready.board)
    (vn.word he) (by rw [((k760 6 (by decide)).trans ((k756 6 (by decide)).trans ((k752 6 (by decide)).trans ((k748 6 (by decide)).trans ((k744 6 (by decide)).trans v740)))))];exact addrPlus _ 8) (a.prior.length) (vn.count)
  obtain ⟨u772,s772,h772,p768,v768,k768,m768⟩ := writeReg h768 (by decide) (by decide) (alu 28 28 10 .ADD) (tailWide (by decide) (by decide)) (decode768 _ _ h768.ready.board)
    (lantern_store_size.retireAdd _ _ h768.ready.agree h768.ready.board _ _ _) rfl 28 (by decide) (addr (a.state+a.first 24)) (by change cpuPut (cpuAdvance s768 4) 28 (s768.reg 28 + s768.reg 10) = _;rw [((k764 28 (by decide)).trans ((k760 28 (by decide)).trans v756)),((k764 10 (by decide)).trans ((k760 10 (by decide)).trans ((k756 10 (by decide)).trans ((k752 10 (by decide)).trans ((k748 10 (by decide)).trans ((k744 10 (by decide)).trans ((k740 10 (by decide)).trans ((k736 10 (by decide)).trans ((k732 10 (by decide)).trans ((k728 10 (by decide)).trans ((k724 10 (by decide)).trans arg0))))))))))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  exact ⟨⟨u772,s772⟩,⟨h772,
      ((k768 10 (by decide)).trans ((k764 10 (by decide)).trans ((k760 10 (by decide)).trans ((k756 10 (by decide)).trans ((k752 10 (by decide)).trans ((k748 10 (by decide)).trans ((k744 10 (by decide)).trans ((k740 10 (by decide)).trans ((k736 10 (by decide)).trans ((k732 10 (by decide)).trans ((k728 10 (by decide)).trans ((k724 10 (by decide)).trans arg0)))))))))))),
      ((k768 15 (by decide)).trans ((k764 15 (by decide)).trans ((k760 15 (by decide)).trans ((k756 15 (by decide)).trans ((k752 15 (by decide)).trans ((k748 15 (by decide)).trans ((k744 15 (by decide)).trans ((k740 15 (by decide)).trans ((k736 15 (by decide)).trans ((k732 15 (by decide)).trans ((k728 15 (by decide)).trans ((k724 15 (by decide)).trans arg2)))))))))))),
      ((k768 5 (by decide)).trans ((k764 5 (by decide)).trans ((k760 5 (by decide)).trans ((k756 5 (by decide)).trans ((k752 5 (by decide)).trans ((k748 5 (by decide)).trans ((k744 5 (by decide)).trans ((k740 5 (by decide)).trans ((k736 5 (by decide)).trans v732))))))))),
      v768,
      ((k768 29 (by decide)).trans v764),
      ((k768 7 (by decide)).trans ((k764 7 (by decide)).trans v760)),
      ((m768.trans (m764.trans (m760.trans (m756.trans (m752.trans (m748.trans (m744.trans (m740.trans (m736.trans (m732.trans (m728.trans m724)))))))))))).trans mem⟩,
    (p724.join (p728.join (p732.join (p736.join (p740.join (p744.join (p748.join (p752.join (p756.join (p760.join (p764.join p768)))))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom

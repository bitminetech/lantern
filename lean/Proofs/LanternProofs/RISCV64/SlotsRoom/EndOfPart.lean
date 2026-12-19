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

theorem blockEndOfPart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → (backend e m a).atEnd h steps z s →
    ∃ t, (backend e m a).atUsed h steps z t ∧ (backend e m a).segment s t (checkEnd a h z .riscv64) := by
  intro s h steps z rs cur hs
  let s96 := s.cpu
  let u96 := s.sail
  obtain ⟨h96,arg0,arg1,arg2,arg3,arg4,arg5,arg6,mem⟩ := hs
  obtain ⟨u100,s100,h100,p96,v96,k96,m96⟩ := loadInput ha he h96 (by decide) (by decide) 28 15 8 (by decide) (tailWide (by decide) (by decide)) (decode96 _ _ h96.ready.board)
    (cur.tableWord he (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 8) (z.row.following) (cur.loaded.following)
  obtain ⟨u104,s104,h104,p100,v100,k100,m100⟩ := writeReg h100 (by decide) (by decide) (alu 28 10 28 .ADD) (tailWide (by decide) (by decide)) (decode100 _ _ h100.ready.board)
    (lantern_store_size.retireAdd _ _ h100.ready.agree h100.ready.board _ _ _) rfl 28 (by decide) (addr (a.state+z.row.following)) (by change cpuPut (cpuAdvance s100 4) 28 (s100.reg 10 + s100.reg 28) = _;rw [((k96 10 (by decide)).trans arg0),v96,addrPlus] <;> rfl) rfl
  obtain ⟨u108,s108,h108,p104,v104,k104,m104⟩ := loadInput ha he h104 (by decide) (by decide) 28 28 0 (by decide) (tailWide (by decide) (by decide)) (decode104 _ _ h104.ready.board)
    (cur.followingWord he) (by rw [v100];exact BitVec.add_zero _) (z.last) (cur.valid.lastEq)
  exact ⟨⟨u108,s108⟩,⟨h108,
      ((k104 10 (by decide)).trans ((k100 10 (by decide)).trans ((k96 10 (by decide)).trans arg0))),
      ((k104 14 (by decide)).trans ((k100 14 (by decide)).trans ((k96 14 (by decide)).trans arg1))),
      ((k104 15 (by decide)).trans ((k100 15 (by decide)).trans ((k96 15 (by decide)).trans arg2))),
      ((k104 29 (by decide)).trans ((k100 29 (by decide)).trans ((k96 29 (by decide)).trans arg3))),
      ((k104 5 (by decide)).trans ((k100 5 (by decide)).trans ((k96 5 (by decide)).trans arg4))),
      ((k104 11 (by decide)).trans ((k100 11 (by decide)).trans ((k96 11 (by decide)).trans arg5))),
      ((k104 7 (by decide)).trans ((k100 7 (by decide)).trans ((k96 7 (by decide)).trans arg6))),
      v104,
      ((m104.trans (m100.trans m96))).trans mem⟩,
    (p96.join (p100.join p104))⟩

end Lantern.Proofs.RISCV64.SlotsRoom

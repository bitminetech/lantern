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

theorem blockUsed (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → (backend e m a).atUsed h steps z s →
    ∃ t, (backend e m a).atNeed h steps z t ∧ (backend e m a).segment s t (checkUsed a h z .riscv64) := by
  intro s h steps z rs cur hs
  let s108 := s.cpu
  let u108 := s.sail
  obtain ⟨h108,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,mem⟩ := hs
  have room := cur.valid.room
  obtain ⟨u112,s112,h112,p108,v108,k108,m108⟩ := writeReg h108 (by decide) (by decide) (alu 7 10 7 .ADD) (tailWide (by decide) (by decide)) (decode108 _ _ h108.ready.board)
    (lantern_store_size.retireAdd _ _ h108.ready.agree h108.ready.board _ _ _) rfl 7 (by decide) (addr (a.state+z.row.field)) (by change cpuPut (cpuAdvance s108 4) 7 (s108.reg 10 + s108.reg 7) = _;rw [arg0,arg6,addrPlus] <;> rfl) rfl
  obtain ⟨u116,s116,h116,p112,v112,k112,m112⟩ := loadInput ha he h112 (by decide) (by decide) 30 7 0 (by decide) (tailWide (by decide) (by decide)) (decode112 _ _ h112.ready.board)
    (cur.offsetWord he) (by rw [v108];exact BitVec.add_zero _) (z.first) (cur.valid.firstEq)
  obtain ⟨u120,s120,h120,p116,v116,k116,m116⟩ := writeReg h116 (by decide) (by decide) (alu 28 28 30 .SUB) (tailWide (by decide) (by decide)) (decode116 _ _ h116.ready.board)
    (lantern_validator_room.retireSub _ _ h116.ready.agree h116.ready.board 28 28 30) rfl 28 (by decide) (addr (z.last-z.first)) (by change cpuPut (cpuAdvance s116 4) 28 (s116.reg 28 - s116.reg 30) = _;rw [((k112 28 (by decide)).trans ((k108 28 (by decide)).trans arg7)),v112,addrMinus (show z.first ≤ z.last by omega)] <;> rfl) rfl
  obtain ⟨u124,s124,h124,p120,v120,k120,m120⟩ := loadInput ha he h120 (by decide) (by decide) 30 7 8 (by decide) (tailWide (by decide) (by decide)) (decode120 _ _ h120.ready.board)
    (cur.countWord he) (by rw [((k116 7 (by decide)).trans ((k112 7 (by decide)).trans v108))];exact addrPlus _ 8) (z.count) (cur.valid.countEq)
  obtain ⟨u128,s128,h128,p124,v124,k124,m124⟩ := loadInput ha he h124 (by decide) (by decide) 31 15 16 (by decide) (tailWide (by decide) (by decide)) (decode124 _ _ h124.ready.board)
    (cur.tableWord he (by decide) (by decide)) (by rw [((k120 15 (by decide)).trans ((k116 15 (by decide)).trans ((k112 15 (by decide)).trans ((k108 15 (by decide)).trans arg2))))];exact addrPlus _ 16) (z.row.stride) (cur.loaded.stride)
  obtain ⟨u132,s132,h132,p128,v128,k128,m128⟩ := writeReg h128 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 31,.Regidx 30,.Regidx 30,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode128 _ _ h128.ready.board)
    (retireTimes h128.ready 30 30 31) rfl 30 (by decide) (addr (z.used)) (by change cpuPut (cpuAdvance s128 4) 30 (mult_to_bits_half (l := 64) .Signed .Signed (s128.reg 30) (s128.reg 31) .Low) = _;rw [((k124 30 (by decide)).trans v120),v124,lowMul,addrMul] <;> rfl) rfl
  obtain ⟨u136,s136,h136,p132,v132,k132,m132⟩ := writeReg h132 (by decide) (by decide) (alu 28 28 30 .SUB) (tailWide (by decide) (by decide)) (decode132 _ _ h132.ready.board)
    (lantern_validator_room.retireSub _ _ h132.ready.agree h132.ready.board 28 28 30) rfl 28 (by decide) (addr (z.free)) (by change cpuPut (cpuAdvance s132 4) 28 (s132.reg 28 - s132.reg 30) = _;rw [((k128 28 (by decide)).trans ((k124 28 (by decide)).trans ((k120 28 (by decide)).trans v116))),v128,addrMinus (show z.used ≤ z.last-z.first by omega)] <;> rfl) rfl
  exact ⟨⟨u136,s136⟩,⟨h136,
      ((k132 10 (by decide)).trans ((k128 10 (by decide)).trans ((k124 10 (by decide)).trans ((k120 10 (by decide)).trans ((k116 10 (by decide)).trans ((k112 10 (by decide)).trans ((k108 10 (by decide)).trans arg0))))))),
      ((k132 14 (by decide)).trans ((k128 14 (by decide)).trans ((k124 14 (by decide)).trans ((k120 14 (by decide)).trans ((k116 14 (by decide)).trans ((k112 14 (by decide)).trans ((k108 14 (by decide)).trans arg1))))))),
      ((k132 15 (by decide)).trans ((k128 15 (by decide)).trans ((k124 15 (by decide)).trans ((k120 15 (by decide)).trans ((k116 15 (by decide)).trans ((k112 15 (by decide)).trans ((k108 15 (by decide)).trans arg2))))))),
      ((k132 29 (by decide)).trans ((k128 29 (by decide)).trans ((k124 29 (by decide)).trans ((k120 29 (by decide)).trans ((k116 29 (by decide)).trans ((k112 29 (by decide)).trans ((k108 29 (by decide)).trans arg3))))))),
      ((k132 5 (by decide)).trans ((k128 5 (by decide)).trans ((k124 5 (by decide)).trans ((k120 5 (by decide)).trans ((k116 5 (by decide)).trans ((k112 5 (by decide)).trans ((k108 5 (by decide)).trans arg4))))))),
      ((k132 11 (by decide)).trans ((k128 11 (by decide)).trans ((k124 11 (by decide)).trans ((k120 11 (by decide)).trans ((k116 11 (by decide)).trans ((k112 11 (by decide)).trans ((k108 11 (by decide)).trans arg5))))))),
      v132,
      ((m132.trans (m128.trans (m124.trans (m120.trans (m116.trans (m112.trans m108))))))).trans mem⟩,
    (p108.join (p112.join (p116.join (p120.join (p124.join (p128.join p132))))))⟩

end Lantern.Proofs.RISCV64.SlotsRoom

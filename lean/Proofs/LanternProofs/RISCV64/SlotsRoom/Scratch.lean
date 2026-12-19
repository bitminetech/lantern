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

theorem blockScratch (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, Cursor m a h [] → a.need < cap → (backend e m a).scratchAt h s →
    ∃ t, (if a.need ≤ a.available then (backend e m a).epochAt h t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (scratchCheck a h .riscv64) := by
  intro s h cur small hs
  let s184 := s.cpu
  let u184 := s.sail
  obtain ⟨h184,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨u188,s188,h188,p184,v184,k184,m184⟩ := loadInput ha he h184 (by decide) (by decide) 7 15 24 (by decide) (tailWide (by decide) (by decide)) (decode184 _ _ h184.ready.board)
    (cur.endWord he (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 24) (8*lists a.fork) (cur.trailer.scale)
  obtain ⟨u192,s192,h192,p188,v188,k188,m188⟩ := writeReg h188 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 7,.Regidx 28,.Regidx 28,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode188 _ _ h188.ready.board)
    (retireTimes h188.ready 28 28 7) rfl 28 (by decide) (addr (a.projected*(8*lists a.fork))) (by change cpuPut (cpuAdvance s188 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s188.reg 28) (s188.reg 7) .Low) = _;rw [((k184 28 (by decide)).trans arg5),v184,lowMul,addrMul] <;> rfl) rfl
  obtain ⟨u196,s196,h196,p192,v192,k192,m192⟩ := loadInput ha he h192 (by decide) (by decide) 7 15 32 (by decide) (tailWide (by decide) (by decide)) (decode192 _ _ h192.ready.board)
    (cur.endWord he (by decide) (by decide)) (by rw [((k188 15 (by decide)).trans ((k184 15 (by decide)).trans arg2))];exact addrPlus _ 32) (base a.preset a.fork) (cur.trailer.fixed)
  have eq : a.projected * (8*lists a.fork)+base a.preset a.fork = a.need := by
    rw [← scratchEq,Args.projected,Nat.add_comm a.validators]
  obtain ⟨u200,s200,h200,p196,v196,k196,m196⟩ := writeReg h196 (by decide) (by decide) (alu 28 28 7 .ADD) (tailWide (by decide) (by decide)) (decode196 _ _ h196.ready.board)
    (lantern_store_size.retireAdd _ _ h196.ready.agree h196.ready.board _ _ _) rfl 28 (by decide) (addr (a.need)) (by change cpuPut (cpuAdvance s196 4) 28 (s196.reg 28 + s196.reg 7) = _;rw [((k192 28 (by decide)).trans v188),v192,addrPlus,eq] <;> rfl) rfl
  by_cases ok : a.need ≤ a.available
  · simp only [ite_eq_left ok]
    obtain ⟨u204,s204,h204,p200,k200,m200⟩ := jumpStep h200 (by decide) (by decide) (br 29 28 80 .BLTU) (tailWide (by decide) (by decide)) (decode200 _ _ h200.ready.board)
      (lantern_store_size.retireBltu _ _ h200.ready.agree h200.ready.board 29 28 (80) (by apply access0_of_mod2; change (s200.pc + addr 80).toNat%2 = 0;rw [h200.ready.pc,BitVec.add_assoc,addrPlus,pcNat h200.ready.code (by decide)];have := h200.ready.code.aligned;omega)) 204 rfl (by
        change (if decide ((s200.reg 29).toNat < (s200.reg 28).toNat) then ({s200 with pc := s200.pc + (80 : Addr)} : CPU) else cpuAdvance s200 4) = _
        simp only [decide_eq_false (show ¬(s200.reg 29).toNat < (s200.reg 28).toNat by rw [((k196 29 (by decide)).trans ((k192 29 (by decide)).trans ((k188 29 (by decide)).trans ((k184 29 (by decide)).trans arg3)))),v196,addrNat (he.availableLt),addrNat (small)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s200.pc + 4#64 = e.base + addr 204 := advanceAt h200.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u204,s204⟩,⟨h204,
        ((k200 10).trans ((k196 10 (by decide)).trans ((k192 10 (by decide)).trans ((k188 10 (by decide)).trans ((k184 10 (by decide)).trans arg0))))),
        ((k200 15).trans ((k196 15 (by decide)).trans ((k192 15 (by decide)).trans ((k188 15 (by decide)).trans ((k184 15 (by decide)).trans arg2))))),
        ((k200 5).trans ((k196 5 (by decide)).trans ((k192 5 (by decide)).trans ((k188 5 (by decide)).trans ((k184 5 (by decide)).trans arg4))))),
        ((k200 14).trans ((k196 14 (by decide)).trans ((k192 14 (by decide)).trans ((k188 14 (by decide)).trans ((k184 14 (by decide)).trans arg1))))),
        ((m200.trans (m196.trans (m192.trans (m188.trans m184))))).trans mem⟩,
      (p184.join (p188.join (p192.join (p196.join p200))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u280,s280,h280,p200,k200,m200⟩ := jumpStep h200 (by decide) (by decide) (br 29 28 80 .BLTU) (tailWide (by decide) (by decide)) (decode200 _ _ h200.ready.board)
      (lantern_store_size.retireBltu _ _ h200.ready.agree h200.ready.board 29 28 (80) (by apply access0_of_mod2; change (s200.pc + addr 80).toNat%2 = 0;rw [h200.ready.pc,BitVec.add_assoc,addrPlus,pcNat h200.ready.code (by decide)];have := h200.ready.code.aligned;omega)) 280 rfl (by
        change (if decide ((s200.reg 29).toNat < (s200.reg 28).toNat) then ({s200 with pc := s200.pc + (80 : Addr)} : CPU) else cpuAdvance s200 4) = _
        simp only [decide_eq_true (show (s200.reg 29).toNat < (s200.reg 28).toNat by rw [((k196 29 (by decide)).trans ((k192 29 (by decide)).trans ((k188 29 (by decide)).trans ((k184 29 (by decide)).trans arg3)))),v196,addrNat (he.availableLt),addrNat (small)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h200.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u280,s280⟩,⟨h280,
        ((m200.trans (m196.trans (m192.trans (m188.trans m184))))).trans mem⟩,
      (p184.join (p188.join (p192.join (p196.join p200))))⟩

end Lantern.Proofs.RISCV64.SlotsRoom

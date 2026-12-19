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

theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (if a.floor ≤ a.available then (backend e m a).floorOk t else (backend e m a).failed t) ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.first a .riscv64) := by
  intro s  hs
  let s0 := s.cpu
  let u0 := s.sail
  obtain ⟨h0,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  let d := reloc e.base a
  obtain ⟨u4,s4,h4,p0,v0,k0,m0⟩ := writeReg h0 (by decide) (by decide)
    (tablePC d.hi) (wide0 _) (decode0 _ _ h0.ready.board)
    (retireUpper _ _ h0.ready.agree h0.ready.board _) rfl 15 (by decide)
    (s0.pc + (d.hi.append (0#12)).signExtend 64) rfl rfl
  obtain ⟨u8,s8,h8,p4,v4,k4,m4⟩ := writeReg h4 (by decide) (by decide)
    (addi 15 15 d.lo) (wide4 _) (decode4 _ _ h4.ready.board)
    (lantern_store_size.retireAddi _ _ h4.ready.agree h4.ready.board 15 15 d.lo) rfl 15 (by decide)
    (addr a.table) (by
      change cpuPut (cpuAdvance s4 4) 15 (s4.reg 15 + d.lo.signExtend 64) = _
      rw [v0,show s0.pc = e.base from h0.ready.pc.trans (BitVec.add_zero _),ha.1.reach]) rfl
  obtain ⟨u12,s12,h12,p8,v8,k8,m8⟩ := loadInput ha he h8 (by decide) (by decide) 29 12 0 (by decide) (tailWide (by decide) (by decide)) (decode8 _ _ h8.ready.board)
    (he.scratchWord) (by rw [((k4 12 (by decide)).trans ((k0 12 (by decide)).trans arg2))];exact BitVec.add_zero _) (a.available) (he.scratchSize)
  obtain ⟨u16,s16,h16,p12,v12,k12,m12⟩ := loadInput ha he h12 (by decide) (by decide) 30 13 0 (by decide) (tailWide (by decide) (by decide)) (decode12 _ _ h12.ready.board)
    (he.extraWord) (by rw [((k8 13 (by decide)).trans ((k4 13 (by decide)).trans ((k0 13 (by decide)).trans arg3)))];exact BitVec.add_zero _) (a.floor) (he.floorEq)
  by_cases ok : a.floor ≤ a.available
  · simp only [ite_eq_left ok]
    obtain ⟨u20,s20,h20,p16,k16,m16⟩ := jumpStep h16 (by decide) (by decide) (br 29 30 264 .BLTU) (tailWide (by decide) (by decide)) (decode16 _ _ h16.ready.board)
      (lantern_store_size.retireBltu _ _ h16.ready.agree h16.ready.board 29 30 (264) (by apply access0_of_mod2; change (s16.pc + addr 264).toNat%2 = 0;rw [h16.ready.pc,BitVec.add_assoc,addrPlus,pcNat h16.ready.code (by decide)];have := h16.ready.code.aligned;omega)) 20 rfl (by
        change (if decide ((s16.reg 29).toNat < (s16.reg 30).toNat) then ({s16 with pc := s16.pc + (264 : Addr)} : CPU) else cpuAdvance s16 4) = _
        simp only [decide_eq_false (show ¬(s16.reg 29).toNat < (s16.reg 30).toNat by rw [((k12 29 (by decide)).trans v8),v12,addrNat (he.availableLt),addrNat (he.floorLt)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s16.pc + 4#64 = e.base + addr 20 := advanceAt h16.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u20,s20⟩,⟨h20,
        ((k16 10).trans ((k12 10 (by decide)).trans ((k8 10 (by decide)).trans ((k4 10 (by decide)).trans ((k0 10 (by decide)).trans arg0))))),
        ((k16 14).trans ((k12 14 (by decide)).trans ((k8 14 (by decide)).trans ((k4 14 (by decide)).trans ((k0 14 (by decide)).trans arg4))))),
        ((k16 15).trans ((k12 15 (by decide)).trans ((k8 15 (by decide)).trans v4))),
        ((k16 29).trans ((k12 29 (by decide)).trans v8)),
        ((k16 11).trans ((k12 11 (by decide)).trans ((k8 11 (by decide)).trans ((k4 11 (by decide)).trans ((k0 11 (by decide)).trans arg1))))),
        ((m16.trans (m12.trans (m8.trans (m4.trans m0))))).trans mem⟩,
      (p0.join (p4.join (p8.join (p12.join p16))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u280,s280,h280,p16,k16,m16⟩ := jumpStep h16 (by decide) (by decide) (br 29 30 264 .BLTU) (tailWide (by decide) (by decide)) (decode16 _ _ h16.ready.board)
      (lantern_store_size.retireBltu _ _ h16.ready.agree h16.ready.board 29 30 (264) (by apply access0_of_mod2; change (s16.pc + addr 264).toNat%2 = 0;rw [h16.ready.pc,BitVec.add_assoc,addrPlus,pcNat h16.ready.code (by decide)];have := h16.ready.code.aligned;omega)) 280 rfl (by
        change (if decide ((s16.reg 29).toNat < (s16.reg 30).toNat) then ({s16 with pc := s16.pc + (264 : Addr)} : CPU) else cpuAdvance s16 4) = _
        simp only [decide_eq_true (show (s16.reg 29).toNat < (s16.reg 30).toNat by rw [((k12 29 (by decide)).trans v8),v12,addrNat (he.availableLt),addrNat (he.floorLt)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h16.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u280,s280⟩,⟨h280,
        ((m16.trans (m12.trans (m8.trans (m4.trans m0))))).trans mem⟩,
      (p0.join (p4.join (p8.join (p12.join p16))))⟩

end Lantern.Proofs.RISCV64.SlotsRoom

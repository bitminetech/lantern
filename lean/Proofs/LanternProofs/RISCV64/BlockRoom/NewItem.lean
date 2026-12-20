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

theorem blockNewItem (ha : admitted e m a) (he : Entry m a) :
    ∀ {s p n ns left}, Walk m a p (n::ns) → n ≤ left → (backend e m a).newItem p ns.length left s →
    ∃ t, (backend e m a).newTest (p+n) ns.length (left-n) t ∧ (backend e m a).segment s t (ticksNewItem p .riscv64) := by
  intro s p n ns left w hl hs
  let s832 := s.cpu
  let u832 := s.sail
  obtain ⟨h832,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨u836,s836,h836,p832,v832,k832,m832⟩ := loadInput ha he h832 (by decide) (by decide) 6 28 0 (by decide) (tailWide (by decide) (by decide)) (decode832 _ _ h832.ready.board)
    (w.word he) (by rw [arg1];exact BitVec.add_zero _) (n) (w.read)
  obtain ⟨u840,s840,h840,p836,v836,k836,m836⟩ := writeReg h836 (by decide) (by decide) (alu 7 7 6 .SUB) (tailWide (by decide) (by decide)) (decode836 _ _ h836.ready.board)
    (lantern_validator_room.retireSub _ _ h836.ready.agree h836.ready.board 7 7 6) rfl 7 (by decide) (addr (left-n)) (by change cpuPut (cpuAdvance s836 4) 7 (s836.reg 7 - s836.reg 6) = _;rw [((k832 7 (by decide)).trans arg3),v832,addrMinus hl] <;> rfl) rfl
  obtain ⟨u844,s844,h844,p840,v840,k840,m840⟩ := writeReg h840 (by decide) (by decide) (alu 28 28 6 .ADD) (tailWide (by decide) (by decide)) (decode840 _ _ h840.ready.board)
    (lantern_store_size.retireAdd _ _ h840.ready.agree h840.ready.board _ _ _) rfl 28 (by decide) (addr (p+n)) (by change cpuPut (cpuAdvance s840 4) 28 (s840.reg 28 + s840.reg 6) = _;rw [((k836 28 (by decide)).trans ((k832 28 (by decide)).trans arg1)),((k836 6 (by decide)).trans v832),addrPlus] <;> rfl) rfl
  have dec : addr (ns.length+1) - addr 1 = addr ns.length := by rw [← addrPlus,BitVec.add_sub_cancel]
  obtain ⟨u848,s848,h848,p844,v844,k844,m844⟩ := writeReg h844 (by decide) (by decide) (addi 29 29 4095) (tailWide (by decide) (by decide)) (decode844 _ _ h844.ready.board)
    (lantern_store_size.retireAddi _ _ h844.ready.agree h844.ready.board _ _ _) rfl 29 (by decide) (addr ns.length) (by
      change cpuPut (cpuAdvance s844 4) 29 (s844.reg 29 + (-addr 1)) = _
      rw [((k840 29 (by decide)).trans ((k836 29 (by decide)).trans ((k832 29 (by decide)).trans arg2))),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s844 4) 29) (dec)) rfl
  obtain ⟨u828,s828,h828,p848,k848,m848⟩ := jumpStep h848 (by decide) (by decide) (jump (-20)) (tailWide (by decide) (by decide)) (decode848 _ _ h848.ready.board)
    (ProduceInSlashing.retireJump _ _ h848.ready.agree h848.ready.board (-20) (by decide) (h848.ready.even (by decide) (by decide))) 828 rfl (by
      change (({s848 with pc := s848.pc + (-20 : Addr)} : CPU)) = _
      rw [h848.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u828,s828⟩,⟨h828,
      ((k848 5).trans ((k844 5 (by decide)).trans ((k840 5 (by decide)).trans ((k836 5 (by decide)).trans ((k832 5 (by decide)).trans arg0))))),
      ((k848 28).trans ((k844 28 (by decide)).trans v840)),
      ((k848 29).trans v844),
      ((k848 7).trans ((k844 7 (by decide)).trans ((k840 7 (by decide)).trans v836))),
      ((m848.trans (m844.trans (m840.trans (m836.trans m832))))).trans mem⟩,
    (p832.join (p836.join (p840.join (p844.join p848))))⟩

end Lantern.Proofs.RISCV64.BlockRoom

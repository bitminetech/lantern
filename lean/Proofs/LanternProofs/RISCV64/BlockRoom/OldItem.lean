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

theorem blockOldItem (ha : admitted e m a) (he : Entry m a) :
    ∀ {s p n ns left}, Walk m a p (n::ns) → n ≤ left → (backend e m a).oldItem p ns.length left s →
    ∃ t, (backend e m a).oldTest (p+n) ns.length (left-n) t ∧ (backend e m a).segment s t (ticksOldItem p .riscv64) := by
  intro s p n ns left w hl hs
  let s776 := s.cpu
  let u776 := s.sail
  obtain ⟨h776,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨u780,s780,h780,p776,v776,k776,m776⟩ := loadInput ha he h776 (by decide) (by decide) 6 28 0 (by decide) (tailWide (by decide) (by decide)) (decode776 _ _ h776.ready.board)
    (w.word he) (by rw [arg3];exact BitVec.add_zero _) (n) (w.read)
  obtain ⟨u784,s784,h784,p780,v780,k780,m780⟩ := writeReg h780 (by decide) (by decide) (alu 7 7 6 .SUB) (tailWide (by decide) (by decide)) (decode780 _ _ h780.ready.board)
    (lantern_validator_room.retireSub _ _ h780.ready.agree h780.ready.board 7 7 6) rfl 7 (by decide) (addr (left-n)) (by change cpuPut (cpuAdvance s780 4) 7 (s780.reg 7 - s780.reg 6) = _;rw [((k776 7 (by decide)).trans arg5),v776,addrMinus hl] <;> rfl) rfl
  obtain ⟨u788,s788,h788,p784,v784,k784,m784⟩ := writeReg h784 (by decide) (by decide) (alu 28 28 6 .ADD) (tailWide (by decide) (by decide)) (decode784 _ _ h784.ready.board)
    (lantern_store_size.retireAdd _ _ h784.ready.agree h784.ready.board _ _ _) rfl 28 (by decide) (addr (p+n)) (by change cpuPut (cpuAdvance s784 4) 28 (s784.reg 28 + s784.reg 6) = _;rw [((k780 28 (by decide)).trans ((k776 28 (by decide)).trans arg3)),((k780 6 (by decide)).trans v776),addrPlus] <;> rfl) rfl
  have dec : addr (ns.length+1) - addr 1 = addr ns.length := by rw [← addrPlus,BitVec.add_sub_cancel]
  obtain ⟨u792,s792,h792,p788,v788,k788,m788⟩ := writeReg h788 (by decide) (by decide) (addi 29 29 4095) (tailWide (by decide) (by decide)) (decode788 _ _ h788.ready.board)
    (lantern_store_size.retireAddi _ _ h788.ready.agree h788.ready.board _ _ _) rfl 29 (by decide) (addr ns.length) (by
      change cpuPut (cpuAdvance s788 4) 29 (s788.reg 29 + (-addr 1)) = _
      rw [((k784 29 (by decide)).trans ((k780 29 (by decide)).trans ((k776 29 (by decide)).trans arg4))),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s788 4) 29) (dec)) rfl
  obtain ⟨u772,s772,h772,p792,k792,m792⟩ := jumpStep h792 (by decide) (by decide) (jump (-20)) (tailWide (by decide) (by decide)) (decode792 _ _ h792.ready.board)
    (ProduceInSlashing.retireJump _ _ h792.ready.agree h792.ready.board (-20) (by decide) (h792.ready.even (by decide) (by decide))) 772 rfl (by
      change (({s792 with pc := s792.pc + (-20 : Addr)} : CPU)) = _
      rw [h792.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u772,s772⟩,⟨h772,
      ((k792 10).trans ((k788 10 (by decide)).trans ((k784 10 (by decide)).trans ((k780 10 (by decide)).trans ((k776 10 (by decide)).trans arg0))))),
      ((k792 15).trans ((k788 15 (by decide)).trans ((k784 15 (by decide)).trans ((k780 15 (by decide)).trans ((k776 15 (by decide)).trans arg1))))),
      ((k792 5).trans ((k788 5 (by decide)).trans ((k784 5 (by decide)).trans ((k780 5 (by decide)).trans ((k776 5 (by decide)).trans arg2))))),
      ((k792 28).trans ((k788 28 (by decide)).trans v784)),
      ((k792 29).trans v788),
      ((k792 7).trans ((k788 7 (by decide)).trans ((k784 7 (by decide)).trans v780))),
      ((m792.trans (m788.trans (m784.trans (m780.trans m776))))).trans mem⟩,
    (p776.join (p780.join (p784.join (p788.join p792))))⟩

end Lantern.Proofs.RISCV64.BlockRoom

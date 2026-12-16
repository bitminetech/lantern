import LanternProofs.RISCV64.DbDiffer.Ops

noncomputable section
namespace Lantern.Proofs.RISCV64.DbDiffer

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU}

def resultLog (e : Env) (a : Args) := quiet e 92 :: finishLog e a

theorem publishFlag (he : Entry m a) (ha : admitted e m a)
    (h : Ready e 92 u s) (v : Addr) (val : s.reg 29 = v)
    (eq : flag v = ref m a) : Runs e m a u s (ref m a) (resultLog e a) := by
  refine putStep ha h _ (by decide) (by decide) (by decide) (decode92 u h.board)
    rfl 29 (by decide) (addr (flag v)) [] ?_ _ ?_
  · have hz : s.reg 0 = 0 := rfl
    have cmp : (if (s.reg 0).toNat < (s.reg 29).toNat then (1 : Addr) else 0) = addr (flag v) := by
      rw [hz,val,show (0 : Addr).toNat = 0 from rfl]
      by_cases hv : v = 0
      · rw [hv]; rfl
      · have hp : 0 < v.toNat := Nat.pos_of_ne_zero (fun heq => hv (BitVec.eq_of_toNat_eq heq))
        rw [ite_eq_left hp,flag,ite_eq_right hv] <;> rfl
    obtain ⟨w,rt,bd,ag,sys⟩ := AppNameIs.retireGpr h.agree h.board 4 (alu 29 0 29 .SLTU) 29 _
      (exec_RTYPE _ s (h.agree.regs.next _) 29 0 29 .SLTU)
    rw [← cmp]
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro w t ht _ result _
  rw [← eq]
  exact found ha he w t ht _ (flag_bound v) result

end Lantern.Proofs.RISCV64.DbDiffer

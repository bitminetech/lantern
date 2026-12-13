import LanternProofs.RISCV64.lantern_pubkey_cache_init.Prefix

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open lantern_pubkey_cache_size (evenMask)

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

inductive Exit
  | fitted
  | overflow
  | short

def Exit.first : Exit → Fin 42
  | .fitted => ⟨36, by decide⟩
  | .overflow => ⟨38, by decide⟩
  | .short => ⟨40, by decide⟩

def Exit.last : Exit → Fin 42
  | .fitted => ⟨37, by decide⟩
  | .overflow => ⟨39, by decide⟩
  | .short => ⟨41, by decide⟩

def Exit.status : Exit → Nat
  | .fitted => 0
  | .overflow => 4
  | .short => 1

def Exit.start (x : Exit) : Nat := 4 * x.first.val

def Exit.events (e : Env) (x : Exit) : List Event := [plain e x.start, plain e (x.start + 4)]

structure Ret (e : Env) (p : Preset) (x : Exit) (c : Cursor e.canRead p e.base x.start) where
  final : Final
  walk : SailWalk e.canRead c.m c.s final.sail final.cpu (x.events e)
  ret : Returned e final
  system : SystemRegistersAgree c.m final.sail
  status : (final.cpu.reg 10).toNat = x.status
  memory : final.cpu.mem = c.s.mem

theorem replayReturn {e : Env} {m mem : Reference.Memory} {a : Args}
    (ha : admitted e m a) (x : Exit) (c : Cursor e.canRead a.preset e.base x.start)
    (h : Unchanged e mem c.s) : Nonempty (Ret e a.preset x c) := by
  let ins := addi 10 0 (BitVec.ofNat 12 x.status)
  have ar : (BitVec.ofNat 12 x.status).signExtend 64 = addr x.status := by cases x <;> decide
  obtain ⟨t⟩ := takePut c x.first rfl (ins := ins) (by cases x <;> cases a.preset <;> rfl)
    10 (addr x.status) (retireAddi _ _ c.agree c.board 10 0 (BitVec.ofNat 12 x.status))
    (by
      change cpuPut (cpuAdvance c.s 4) 10 (c.s.reg 0 + (BitVec.ofNat 12 x.status).signExtend 64) = _
      rw [ar, show c.s.reg 0 = 0#64 from rfl, BitVec.zero_add])
  have hnext := h.put t (fun _ hr => hr.2.2.2.1)
  have hra : t.next.s.reg 1 = e.cpu.reg 1 := hnext.saved 1 (by unfold kept; decide)
  obtain ⟨mf, hret, _, agf, hsys⟩ := retireReturn t.next.m t.next.s t.next.agree t.next.board
    (by rw [hra]; exact ha.2.raEven)
  have hp : t.next.s.pc = e.base + addr (4 * x.last.val) := by
    have eq : x.start + 4 = 4 * x.last.val := by cases x <;> decide
    rw [← eq]
    exact t.next.pc
  have lookup : (instructions a.preset)[x.last.val]! = returnInst := by cases x <;> cases a.preset <;> rfl
  have hstep := stepHere t.next.agree t.next.board t.next.placed x.last hp (lookup.symm ▸ hret)
  rw [lookup] at hstep
  let sf := cpuStep t.next.s returnInst
  have retpc : sf.pc = e.cpu.reg 1 := by
    change t.next.s.reg 1 &&& ~~~(1#64) = _
    rw [hra]
    exact evenMask _ ha.2.raEven
  have saved : Returned e ⟨mf, sf⟩ := by
    refine ⟨retpc, ?_⟩
    intro r hr
    have hk : ∀ k : Fin lp64dPreservedRegs.length, kept (BitVec.ofNat 5 lp64dPreservedRegs[k.val]) := by unfold kept; decide
    obtain ⟨k, h, rfl⟩ := List.getElem_of_mem hr
    exact hnext.saved _ (hk ⟨k, h⟩)
  refine ⟨⟨⟨mf, sf⟩, ?_, saved, t.transition.system.trans hsys, ?_, t.memory⟩⟩
  · apply (t.transition.segment rfl (eventAt c ins h.sp (access := []) rfl)).extend
    rw [← eventAt t.next returnInst hnext.sp (access := []) rfl]
    exact .last rfl hstep rfl agf
  · change (t.next.s.reg 10).toNat = _
    rw [t.get (by decide)]
    cases x <;> decide

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

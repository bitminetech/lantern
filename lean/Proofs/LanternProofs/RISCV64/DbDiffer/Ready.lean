import LanternProofs.RISCV64.AppendPendingDeposit.Commit
import LanternProofs.RISCV64.DbDiffer.Steps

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

theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e i u s)
    (ins : instruction) (room : i+4 ≤ 104) (align : i%2 = 0)
    (wide : isRVC (half i) = false) (decode : Dec32 u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 28 ∨ rd = 29 ∨ rd = 30 ∨ rd = 31)
    (v : Addr) (data : List DataAccess)
    (exec : ∃ w, (retireScalar 4 ins).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w (cpuPut (cpuAdvance s 4) rd v) ∧ SystemRegistersAgree u w ∧
      cpuStep s ins = cpuPut (cpuAdvance s 4) rd v ∧ accesses s ins = data)
    (log : List Event)
    (next : ∀ w t, Ready e (i+4) w t → t.mem = s.mem → t.reg rd = v →
      (∀ k, k ≠ rd → t.reg k = s.reg k) → Runs e m a w t (ref m a) log) :
    Runs e m a u s (ref m a) (⟨pcAt e i,e.cpu.reg 2,data,none⟩ :: log) := by
  have code : Placed e.canRead e.base s.mem := h.code ha
  obtain ⟨w,rt,bd,ag,sys,cpu,acc⟩ := exec
  have step := step32 h.agree h.board code i align room h.pc ins wide decode rt
  let t := cpuPut (cpuAdvance s 4) rd v
  have obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ⟨pcAt e i,e.cpu.reg 2,data,none⟩ := by
    rw [h.pc,h.sp,acc]
  have ready : Ready e (i+4) w t := h.update rd v (by rcases dst with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) ag bd
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t ready (by unfold t;rw [cpuPut_mem];rfl) (putSelf s 4 rd v hn) (fun k => putOther s 4 rd k v)
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i : Nat}

theorem Ready.even (h : Ready e i u s) (ha : admitted e m a)
    (align : i%2=0) (lim : i+4 ≤ 104) : s.pc.toNat % 2 = 0 := by
  have p := h.code ha
  have := p.aligned
  rw [h.pc,pcAt,pcNat p (by omega)]
  omega

theorem branch (ha : admitted e m a) (h : Ready e i u s) (op : instruction)
    (lim : i+4 ≤ 104) (align : i%2=0)
    (wide : isRVC (half i) = false) (dec : Dec32 u i op)
    (nr : isRetIns op = false) (na : accesses s op = []) (j : Nat)
    (rt : ∃ w, (retireScalar 4 op).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w {s with pc := pcAt e j} ∧ SystemRegistersAgree u w ∧
      cpuStep s op = {s with pc := pcAt e j})
    (log : List Event) (next : ∀ w, Ready e j w {s with pc := pcAt e j} →
      Runs e m a w {s with pc := pcAt e j} (ref m a) log) : Runs e m a u s (ref m a) (quiet e i :: log) := by
  obtain ⟨w,rt,bd,ag,sys,cpu⟩ := rt
  have step := step32 h.agree h.board (h.code ha) i align lim h.pc op wide dec rt
  have obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = quiet e i :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,na,rfl⟩
  obtain ⟨f,wk,abi,sys',rest⟩ := next w ⟨rfl,h.mem,h.saved,ag,bd⟩
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩

end Lantern.Proofs.RISCV64.DbDiffer

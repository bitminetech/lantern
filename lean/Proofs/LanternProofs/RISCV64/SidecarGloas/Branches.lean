import LanternProofs.RISCV64.lantern_seen_size.Retire
import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_size.Retire
import LanternProofs.RISCV64.SidecarGloas.Publish

noncomputable section

namespace Lantern.Proofs.RISCV64.SidecarGloas

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 460000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses retireBne retireBltu retireAdd alu)

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,8⟩],none⟩
theorem branchEq {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e a i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 50) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half a.preset i) = false) (decode : Dec32 a.preset u i (br r y delta .BEQ))
    (pc : addr i + delta.signExtend 64 = addr j)
    (result : Nat) (log : List Event)
    (next : ∀ v t, Ready e a (if s.reg r = s.reg y then j else i+4) v t →
      (∀ k, t.reg k = s.reg k) → Runs e m a v t result log) :
    Runs e m a u s result (quiet e i :: log) := by
  have code : Placed a.preset e.canRead e.base s.mem := placed he ha h
  have evenPc : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcAt,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := NodeStreamList.retireBeq u s h.agree h.board r y delta even evenPc
  have step := step32 h.agree h.board code i align room h.pc (br r y delta .BEQ) wide decode rt
  let t := cpuStep s (br r y delta .BEQ)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r y delta .BEQ),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if s.reg r = s.reg y then j else i+4)} := by
    change (if decide (s.reg r = s.reg y) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [decide_eq_true_eq]
    by_cases z : s.reg r = s.reg y
    · rw [ite_eq_left z,ite_eq_left z,dest]
    · rw [ite_eq_right z,ite_eq_right z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
  have ready : Ready e a (if s.reg r = s.reg y then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.mem,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩

theorem branchNe {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e a i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 50) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half a.preset i) = false) (decode : Dec32 a.preset u i (br r y delta .BNE))
    (pc : addr i + delta.signExtend 64 = addr j)
    (result : Nat) (log : List Event)
    (next : ∀ v t, Ready e a (if s.reg r ≠ s.reg y then j else i+4) v t →
      (∀ k, t.reg k = s.reg k) → Runs e m a v t result log) :
    Runs e m a u s result (quiet e i :: log) := by
  have code : Placed a.preset e.canRead e.base s.mem := placed he ha h
  have evenPc : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcAt,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := retireBne u s h.agree h.board r y delta even evenPc
  have step := step32 h.agree h.board code i align room h.pc (br r y delta .BNE) wide decode rt
  let t := cpuStep s (br r y delta .BNE)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r y delta .BNE),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if s.reg r ≠ s.reg y then j else i+4)} := by
    change (if decide (s.reg r ≠ s.reg y) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [decide_eq_true_eq]
    by_cases z : s.reg r ≠ s.reg y
    · rw [ite_eq_left z,ite_eq_left z,dest]
    · rw [ite_eq_right z,ite_eq_right z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
  have ready : Ready e a (if s.reg r ≠ s.reg y then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.mem,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩

theorem branchGe {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e a i u s)
    (r y : Reg) (delta : BitVec 13) (j : Nat)
    (room : i+4 ≤ 50) (align : i%2 = 0) (even : (delta.signExtend 64).toNat % 2 = 0)
    (wide : isRVC (half a.preset i) = false) (decode : Dec32 a.preset u i (br r y delta .BGEU))
    (pc : addr i + delta.signExtend 64 = addr j)
    (result : Nat) (log : List Event)
    (next : ∀ v t, Ready e a (if (s.reg y).toNat ≤ (s.reg r).toNat then j else i+4) v t →
      (∀ k, t.reg k = s.reg k) → Runs e m a v t result log) :
    Runs e m a u s result (quiet e i :: log) := by
  have code : Placed a.preset e.canRead e.base s.mem := placed he ha h
  have evenPc : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcAt,pcNat code (by omega)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bd,ag,sys⟩ := lantern_seen_size.retireBgeu u s h.agree h.board r y delta even evenPc
  have step := step32 h.agree h.board code i align room h.pc (br r y delta .BGEU) wide decode rt
  let t := cpuStep s (br r y delta .BGEU)
  have obs : (⟨s.pc,s.reg 2,accesses s (br r y delta .BGEU),none⟩ : Event) = quiet e i := by
    rw [h.pc,h.sp];rfl
  have eq : t = {s with pc := pcAt e (if (s.reg y).toNat ≤ (s.reg r).toNat then j else i+4)} := by
    change (if decide ((s.reg y).toNat ≤ (s.reg r).toNat) then {s with pc := s.pc + delta.signExtend 64}
      else cpuAdvance s 4) = _
    have dest : s.pc + delta.signExtend 64 = pcAt e j := by
      rw [h.pc,pcAt,BitVec.add_assoc,pc];rfl
    simp only [decide_eq_true_eq]
    by_cases z : (s.reg y).toNat ≤ (s.reg r).toNat
    · rw [ite_eq_left z,ite_eq_left z,dest]
    · rw [ite_eq_right z,ite_eq_right z]
      exact congrArg (fun p => {s with pc := p}) (advanceAt (s := s) (i := i) h.pc 4)
  have ready : Ready e a (if (s.reg y).toNat ≤ (s.reg r).toNat then j else i+4) v t := by
    refine ⟨by rw [eq],by rw [eq];exact h.mem,?_,ag,bd⟩
    rw [eq];exact h.saved
  obtain ⟨f,w,abi,sys',rest⟩ := next v t ready (by rw [eq];intro k;rfl)
  exact ⟨f,toNext (e := e) step ready.agree rfl rfl obs w,abi,sys.trans sys',rest⟩

theorem putStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {i : Nat} {u : SailMachine} {s : CPU} (h : Ready e a i u s)
    (ins : instruction) (room : i+4 ≤ 50) (align : i%2 = 0)
    (wide : isRVC (half a.preset i) = false) (decode : Dec32 a.preset u i ins)
    (nr : isRetIns ins = false) (rd : Reg) (dst : rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 11)
    (v : Addr) (data : List DataAccess)
    (exec : ∃ w, (retireScalar 4 ins).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w (cpuPut (cpuAdvance s 4) rd v) ∧ SystemRegistersAgree u w ∧
      cpuStep s ins = cpuPut (cpuAdvance s 4) rd v ∧ accesses s ins = data)
    (result : Nat) (log : List Event)
    (next : ∀ w t, Ready e a (i+4) w t → t.reg rd = v →
      (∀ k, k ≠ rd → t.reg k = s.reg k) → Runs e m a w t result log) :
    Runs e m a u s result (⟨pcAt e i,e.cpu.reg 2,data,none⟩ :: log) := by
  have code : Placed a.preset e.canRead e.base s.mem := placed he ha h
  obtain ⟨w,rt,bd,ag,sys,cpu,acc⟩ := exec
  have step := step32 h.agree h.board code i align room h.pc ins wide decode rt
  let t := cpuPut (cpuAdvance s 4) rd v
  have obs : (⟨s.pc,s.reg 2,accesses s ins,none⟩ : Event) = ⟨pcAt e i,e.cpu.reg 2,data,none⟩ := by
    rw [h.pc,h.sp,acc]
  have ready : Ready e a (i+4) w t := by
    refine ⟨?_,?_,?_,ag,bd⟩
    · unfold t;rcases dst with rfl|rfl|rfl|rfl <;> exact advanceAt (s:=s) (i:=i) h.pc 4
    · unfold t;rcases dst with rfl|rfl|rfl|rfl <;> exact h.mem
    intro r h5 h6 h7 h11
    apply Eq.trans _ (h.saved r h5 h6 h7 h11)
    apply putOther
    rcases dst with rfl|rfl|rfl|rfl <;> assumption
  have hn : rd ≠ 0 := by rcases dst with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨f,wk,abi,sys',rest⟩ := next w t ready (putSelf s 4 rd v hn) (fun k => putOther s 4 rd k v)
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩


theorem yes {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {u : SailMachine} {s : CPU} (h : Ready e a 40 u s) :
    Runs e m a u s 1 (quiet e 40 :: finishLog e a 42) := by
  obtain ⟨w,rt,bd,ag,sys⟩ := lantern_seen_size.retireCLi u s h.agree h.board 5 1
  have step := step16 h.agree h.board (placed he ha h) 40 (by decide) (by decide) h.pc (by decide)
    one (by cases a.preset <;> decide) (decode40 a.preset _ h.board) rt
  let t := cpuPut (cpuAdvance s 2) 5 1
  have H : Ready e a 42 w t := by
    refine ⟨advanceAt (s:=s) (i:=40) h.pc 2,h.mem,?_,ag,bd⟩
    intro r h5 h6 h7 h11
    exact (putOther s 2 5 r 1 h5).trans (h.saved r h5 h6 h7 h11)
  obtain ⟨f,wk,abi,sys',rest⟩ := found ha he w t H 1 (by decide) (putSelf s 2 5 1 (by decide))
  have obs : (⟨s.pc,s.reg 2,accesses s one,none⟩ : Event) = quiet e 40 := by
    rw [h.pc,h.sp];rfl
  exact ⟨f,toNext (e := e) step H.agree rfl rfl obs wk,abi,sys.trans sys',rest⟩

end Lantern.Proofs.RISCV64.SidecarGloas

import LanternProofs.ARM64.lantern_sidecar_time.Ops
import LanternProofs.SidecarTime.Arithmetic

namespace Lantern.ARM64.lantern_sidecar_time

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep addRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

open Lantern.Proofs.SidecarTime
open Lantern.Proofs.ARM64.lantern_app_store_slot (cmpStep subZ subC)

theorem cmpZ (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = true ↔ x = y := by
  rw [subZ, beq_iff_eq]
  bv_omega

theorem selectCap {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (if ConditionHolds .EQ (AddWithCarry64 (addr (x*y/2^64)) (~~~(0 : BitVec 64)) true).2
      then addr (x*y) else addr top) = addr (sat (x*y)) := by
  simp only [ConditionHolds,cmpZ]
  exact capHigh hx hy

theorem selectSum {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (if ConditionHolds .CS (AddWithCarry64 (addr x) (addr y) false).2
      then addr top else addr (x+y)) = addr (sat (x+y)) := by
  simp only [ConditionHolds,addWithCarry64_false_c,exactWord hx,exactWord hy,decide_eq_true_eq]
  exact capTest _

theorem csetFuture (m : Lantern.Reference.Memory) (a : Args) :
    (if ConditionHolds .CS (AddWithCarry64 (addr (sat (field m a 24 + field m a 32)))
        (~~~(addr (sat (field m a 0 * field m a 8 + field m a 16)))) true).2
      then 0 else 1 : BitVec 64) = if later m a then 1 else 0 := by
  simp only [ConditionHolds,subC,exactWord (capLt _),decide_eq_true_eq,later,← Nat.not_lt,ite_not]

theorem skipEarly (m : Lantern.Reference.Memory) (a : Args) :
    (if ConditionHolds .CC (AddWithCarry64 (addr (sat (field m a 40 * field m a 48)))
        (~~~(addr (field m a 0))) true).2
      then addr top else addr (sat (field m a 40 * field m a 48))) = addr (flag m a) := by
  simp only [ConditionHolds,subC,exactWord (capLt _),exactWord (fieldLt _ _ _), Bool.not_eq_true',
    decide_eq_false_iff_not,Nat.not_le,flag]
  split <;> rfl

theorem csetEpoch {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) :
    (if ConditionHolds .EQ (AddWithCarry64 (addr (flag m a)) (~~~(addr top)) true).2
      then 0 else 1 : BitVec 64) = if finalizedHit m a then 1 else 0 := by
  have h : addr (flag m a) = addr top ↔ flag m a = top := by
    rw [BitVec.toNat_eq,exactWord (flagLt _ _),exactWord (by decide : top < 2^64)]
  simp only [ConditionHolds,cmpZ,h,← flagNe he,Ne,ite_not]

theorem codeAfterStore {e : Env} (h : Image e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 120 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 120 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

def atStep (e : Env) (a : Args) (i : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, match i with
    | 1 => [⟨false, addr (a.view + 0), 8⟩]
    | 2 => [⟨false, addr (a.view + 8), 8⟩]
    | 7 => [⟨false, addr (a.view + 16), 8⟩]
    | 10 => [⟨false, addr (a.view + 24), 8⟩]
    | 11 => [⟨false, addr (a.view + 32), 8⟩]
    | 16 => [⟨false, addr (a.view + 40), 8⟩]
    | 17 => [⟨false, addr (a.view + 48), 8⟩]
    | 27 => [⟨true, addr a.out, 8⟩]
    | _ => [], none⟩

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29].map (atStep e a)

theorem entryRead {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {off : Nat} (hf : off + 8 ≤ viewBytes) :
    e.state.mem.canRead (addr (a.view + off)) 8 = true :=
  canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (addr_within_sub he.viewFit hf hj))

theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (IsFutureSlot.u64At_lt m p)]


abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 30}
    (hi : Image e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn instrs[i.val]! = false)
    (noCall : isCall instrs[i.val]! = false)
    (step : e.prog.evalInst instrs[i.val]! s = t)
    (observed : event instrs[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent instrs[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

end Lantern.ARM64.lantern_sidecar_time

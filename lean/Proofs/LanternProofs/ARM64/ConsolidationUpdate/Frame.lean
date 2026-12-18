import LanternProofs.ConsolidationCall
import LanternProofs.ARM64.ConsolidationUpdate.Program

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


def later (a : Args) := decide (a.fork = Fork.gloas)
def target (e : Env) (a : Args) := e.base + (if later a then 208#64 else 208#64)
def program (e : Env) (a : Args) := Program.ofWords e.base (linkedWords a.preset (later a) e.base (target e a))
def inst (e : Env) (a : Args) (i : Nat) : Instr :=
  if i = 7 then .bl ((callImm (e.base+28#64) (target e a)).signExtend 64 <<< 2)
  else (ops a.preset (later a))[i]!

def low (e : Env) := e.state.sp.toNat - 64
abbrev atPC (e : Env) (i : Nat) := e.base + addr (4*i)
def tmp (e : Env) := low e + 48

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 196
  prog : e.prog = program e a
  mkEvent : e.mkEvent = lantern_get_total_active_balance.mkEvent
  reach : CallReach (e.base + 28) (target e a)
  name : e.calleeName (target e a) = (if later a then "lantern_get_consolidation_churn_limit"
    else "lantern_get_consolidation_churn_limit")
  loaded : (program e a).CodeLoaded e.state.mem

abbrev admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Image e a ∧ Admissible (argsList a) 224 (readable a) (writable .consolidation a) e m

theorem fetch (hm : Image e a) (hload : (program e a).CodeLoaded s.mem) (i : Fin 49)
    (hpc : s.pc = atPC e i.val) : e.prog.fetchMem s.mem s.pc = some (inst e a i.val) := by
  have lt : i.val < (linkedArr a.preset (later a) e.base (target e a)).size := by
    rw [size];exact i.isLt
  rw [hm.prog,hpc]
  have hw := fetch_word_at e.base (linkedArr a.preset (later a) e.base (target e a)) s.mem hload ⟨i.val,lt⟩
  exact hw.trans (decoded a.preset (later a) e.base (target e a) i)

theorem forward (h : s.pc = atPC e i) : s.advancePC.pc = atPC e (i+1) := by
  change s.pc + 4#64 = _
  rw [h,atPC,atPC,Nat.mul_add,Nat.mul_one,addr,addr,BitVec.ofNat_add,BitVec.add_assoc]

theorem dwalk_shift_bind {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d k : Nat} {s m f : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalk prog mkEv d s m evs1) (w2 : DWalk prog mkEv k m f evs2) :
    DWalk prog mkEv (d + k + 1) s f (evs1 ++ evs2) := by
  induction w1 with
  | @last s i run fetched isret alive =>
    rw [List.singleton_append]
    have hdepth : depthAfter i (0 + k + 1) = k := by
      have hnc : isCall i = false := by cases i <;> simp_all [isReturn, isCall]
      simp [depthAfter, isret, hnc]
    exact .step run fetched (by omega) (by rw [hdepth]; exact w2)
  | @step d s mid i evs run fetched inner rest ih =>
    rw [List.cons_append]
    have hdepth : depthAfter i (d + k + 1) = depthAfter i d + k + 1 := by
      have hsh := depthAfter_shift i d (k + 1) inner
      omega
    exact .step run fetched (by omega) (by rw [hdepth]; exact ih w2)


theorem lowFit (_ha : admitted e m a) : Fits (low e) 64 := by
  have := e.state.sp.isLt
  unfold low Fits
  omega

theorem lowAligned (ha : admitted e m a) : low e % 16 = 0 := by
  have := ha.2.spAligned
  unfold low
  omega

theorem localStack (ha : admitted e m a) {q : Reference.Address} (h : Within (low e) 64 q) : stack e q := by
  have := ha.2.stackRoom
  rw [stack,ha.2.stackBytes]
  unfold low Within at *
  omega

theorem localByte (ha : admitted e m a) (hi : i+n ≤ 64) {q : Reference.Address}
    (h : Within (low e+i) n q) : stack e q := by
  apply localStack ha
  unfold Within at *
  omega

theorem localFit (ha : admitted e m a) (hi : i+n ≤ 64) : Fits (low e+i) n := by
  have := lowFit ha
  unfold Fits at *
  omega

theorem lowAddr (ha : admitted e m a) : e.state.sp + (-64#64) = addr (low e) := by
  have := ha.2.stackRoom
  have z : e.state.sp.toNat = low e + 64 := by unfold low;omega
  have eq : e.state.sp = addr (low e) + 64#64 := by
    rw [show 64#64 = addr 64 from rfl,← BitVec.ofNat_add,← z];simp
  rw [eq,BitVec.add_assoc]
  exact BitVec.add_zero _

structure Ready (e : Env) (i : Nat) (s : State) : Prop where
  pc : s.pc = atPC e i
  running : s.status = .Running
  sp : s.sp = addr (low e)
  saved : ∀ j, 18 ≤ j → j ≤ 28 → get s j = get e.state j
  stable : Stable e s.mem

theorem Ready.loaded (ha : admitted e m a) (h : Ready e i s) :
    (program e a).CodeLoaded s.mem := by
  apply h.stable.keep ha.1.loaded (Nat.le_refl _)
  have len : (program e a).code.length = 196 := by
    rw [program,ofWords_code_length,linkedWords,Array.length_toList,size]
  rw [len,ha.1.size]
  exact Nat.le_refl _

end Lantern.Proofs.ARM64.ConsolidationUpdate

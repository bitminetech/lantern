import LanternProofs.ARM64.CheckpointBlock.Resume


namespace Lantern.Proofs.ARM64.CheckpointBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CheckpointBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Proofs.ARM64.lantern_app_store_slot (event get put getPutSame getPutOther getPc getNext pcAt advancePcAt)
open BuilderPaymentQuorum (canRead_of_perm_mono canWrite_of_perm_eq codeLoaded_of_mem_eq)
open Lantern.Reference.Ancestor (index target)

variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : BitVec 64} {mem : Arm64.Memory} {xs : List (Nat × Lantern.Reference.Address)}

variable {s t : State}

open Lantern.ARM64.Ancestor (floatingState)

def endIx (bad : Bool) : Nat := if bad then 12 else 9

def ending (bad g : Bool) (e : Contract.Env) : List Event :=
  [⟨pcAt e (endIx bad),low g e,[⟨false,low g e + addr 0,8⟩,⟨false,low g e + addr 8,8⟩],none⟩,
   ⟨pcAt e (endIx bad+1),e.state.sp,[],none⟩]

theorem Exit.canRead (ex : Exit g e s) (v : Valid g e m a)
    (d : Nat) (hd : d+8 ≤ depth g) : s.mem.canRead (low g e + addr d) 8 = true := by
  apply canRead_of_perm_mono ex.perm ex.lazy
  exact canRead8_of_canRead1 _ _ fun j hj => (v.stackPerm _ (cellIn v d hd j hj)).1

def restored (e : Contract.Env) (s : State) :=
  (put (put (s.writeReg64 .sp e.state.sp) 29 (get e.state 29)) 30 (get e.state 30)).advancePC

theorem restore (ex : Exit g e s) (v : Valid g e m a) :
    e.prog.evalInst (pop g) s = restored e s := by
  have ha : checkAddrSPAligned s (.PostIndex .sp (addr (depth g))) = true :=
    alignedSP (by rw [ex.sp];exact lowAligned v)
  have ea : evalAddrMode s (.PostIndex .sp (addr (depth g))) =
      (low g e,some (.sp,e.state.sp)) := by simp [evalAddrMode,State.readReg64,ex.sp,low]; bv_omega
  have d0 : 0+8 ≤ depth g := by cases g <;> decide
  have d1 : 8+8 ≤ depth g := by cases g <;> decide
  have r0 := ex.canRead v 0 d0
  have r1 := ex.canRead v 8 d1
  have fp := slotRead (lowFit v) d0 ex.slots (val := get e.state 29) (by simp [saved,lantern_app_store_slot.get,lantern_app_store_slot.r])
  have lr := slotRead (lowFit v) d1 ex.slots (val := get e.state 30) (by simp [saved,lantern_app_store_slot.get,lantern_app_store_slot.r])
  change s.mem.read64 (low g e + 8#64) = _ at lr
  change s.mem.canRead (low g e + 8#64) 8 = true at r1
  rw [show low g e + addr 0 = low g e from BitVec.add_zero _] at fp r0
  simp only [Program.evalInst,pop,execInstWithSvc,execLdp,ha,ea,MemWidth.bytes,r0,r1,
    Arm64.Memory.readSized,fp,lr,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  rfl

theorem finish (bad : Bool) (h : Layout g e a c) (v : Valid g e m a) (ex : Exit g e s) (pc : s.pc = pcAt e (endIx bad)) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (ending bad g e) ∧ f.mem = s.mem ∧ get f 0 = get s 0 ∧
      Returned e f ∧ floatingState f = floatingState e.state := by
  have fe : e.prog.fetchMem s.mem s.pc = some (pop g) := by
    cases bad <;> cases g
    · exact fetch h ex.loaded 9 (by decide) pc _ (decf9 _ _)
    · exact fetch h ex.loaded 9 (by decide) pc _ (dect9 _ _)
    · exact fetch h ex.loaded 12 (by decide) pc _ (decf12 _ _)
    · exact fetch h ex.loaded 12 (by decide) pc _ (dect12 _ _)
  let r := restored e s
  have pr : r.pc = pcAt e (endIx bad+1) := advancePcAt (s := s) pc
  have fr : e.prog.fetchMem r.mem r.pc = some last := by
    cases bad <;> cases g
    · exact fetch (s := r) h ex.loaded 10 (by decide) pr _ (decf10 _ _)
    · exact fetch (s := r) h ex.loaded 10 (by decide) pr _ (dect10 _ _)
    · exact fetch (s := r) h ex.loaded 13 (by decide) pr _ (decf13 _ _)
    · exact fetch (s := r) h ex.loaded 13 (by decide) pr _ (dect13 _ _)
  have lr : get r 30 = ret e := by
    simp only [r,restored,getNext,getPutSame _ 30 _ (by decide)]
    rfl
  let f := r.setPC (ret e)
  have lastOk : e.prog.evalInst last r = f := by
    change r.setPC (get r 30) = _; rw [lr]
  have done := DWalk.last (s := r) (prog := e.prog) (mkEv := e.mkEvent)
    ex.run fr rfl (by rw [lastOk]; exact ex.run)
  have obs : e.mkEvent last r = ⟨pcAt e (endIx bad+1),e.state.sp,[],none⟩ := by
    rw [h.events]; exact (Event.mk.injEq ..).mpr ⟨pr,rfl,rfl,rfl⟩
  rw [lastOk,obs] at done
  refine ⟨f,?_,rfl,rfl,⟨rfl,rfl,?_,?_⟩,ex.fp⟩
  · apply one (s := s) (t := r) ex.run fe rfl 0 rfl (restore ex v) _ _ _ done
    rw [h.events]
    refine (Event.mk.injEq ..).mpr ⟨pc,ex.sp,?_,rfl⟩
    dsimp only [dataAccesses,pop,evalAddrMode,State.readReg64]
    rw [ex.sp]
    simp [addr,MemWidth.bytes]
  · intro j lo hi
    by_cases eq : j = 29
    · subst j; rfl
    change get f j = get e.state j
    have le : j ≤ 28 := by omega
    simp only [f,r,restored,getPc,getNext,regKeep (by omega : 18 ≤ j) le 30 (by decide),
      regKeep (by omega : 18 ≤ j) le 29 (by decide)]
    exact ex.kept j (by omega) le
  · exact ex.kept 18 (by decide) (by decide)

end Lantern.Proofs.ARM64.CheckpointBlock

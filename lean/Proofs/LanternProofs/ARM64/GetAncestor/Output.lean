import LanternProofs.ARM64.GetAncestor.Finish


namespace Lantern.Proofs.ARM64.GetAncestor

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetAncestor Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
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

def suffix (g : Bool) (e : Contract.Env) (a : Args) (ok : Bool) : List Event :=
  if g then ending true e else
  ⟨pcAt e 13,low false e,[],none⟩ ::
    (if ok then [⟨pcAt e 14,low false e,[⟨false,low false e + addr 40,8⟩],none⟩,
                 ⟨pcAt e 15,low false e,[⟨false,low false e + addr 48,8⟩],none⟩] else []) ++
    ⟨pcAt e 16,low false e,[],none⟩ ::
    (if ok then [⟨pcAt e 17,low false e,[⟨false,low false e + addr 56,8⟩],none⟩,
                 ⟨pcAt e 18,low false e,[⟨true,addr a.out,8⟩],none⟩] else []) ++ ending false e

def Done (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (t : State) :=
  ∃ f, DWalk e.prog e.mkEvent 0 t f (suffix g e a (decide ((get t 0).toNat = 0))) ∧
    Returned e f ∧ floatingState f = floatingState e.state ∧
    result m a (get f 0).toNat f.mem.read8 ∧
    ∀ x, ¬Writable a x → ¬stack e x → f.mem.read8 x = m x

theorem cb (p : Program) (s : State) :
    p.evalInst branch s =
      if (get s 0).toNat = 0 then s.advancePC else s.setPC (s.pc + 12#64) := by
  have test : (s.readReg64 (.gpr 0#5) == 0#64) = true ↔ (get s 0).toNat = 0 := by
    rw [beq_iff_eq]
    exact ⟨fun h => congrArg BitVec.toNat h,fun h => BitVec.eq_of_toNat_eq h⟩
  by_cases hz : (s.readReg64 (.gpr 0#5) == 0#64) = true
  · rw [ite_eq_left (test.mp hz)]
    simp [branch,Program.evalInst,execInstWithSvc,State.readReg,hz]
  · rw [ite_eq_right (mt test.mpr hz)]
    simp [branch,Program.evalInst,execInstWithSvc,State.readReg,hz]

theorem reload (v : Valid false e m a) (ex : Exit false e t)
    (r d : Nat) (hd : d+8 ≤ 64) :
    e.prog.evalInst (read r .sp (addr d)) t =
      (put t r (t.mem.read64 (low false e + addr d))).advancePC := by
  have ea : evalAddrMode t (.Offset .sp (addr d)) = (low false e + addr d,none) := by
    dsimp only [evalAddrMode,State.readReg64];rw [ex.sp]
  have al : checkAddrSPAligned t (.Offset .sp (addr d)) = true :=
    alignedSP (by rw [ex.sp]; exact lowAligned v)
  have ok := ex.canRead v d hd
  simp only [read,Program.evalInst,execInstWithSvc,execLdr,ea,al,ok,MemWidth.bytes,
    Arm64.Memory.readSized,Bool.not_true,Bool.false_eq_true,↓reduceIte,State.writeReg]

theorem publish (v : Valid false e m a) (he : Entry m a) (ex : Exit false e t)
    (dst : get t 3 = addr a.out) (val : BitVec 64) (src : get t 1 = val) :
    e.prog.evalInst (write 1 (argReg 3) 0) t =
      (t.setMem (t.mem.write64 (addr a.out) val)).advancePC := by
  have can : t.mem.canWrite (addr a.out) 8 = true := by
    rw [canWrite_of_perm_eq ex.perm]
    apply canWrite8_of_canWrite1
    intro j hj
    rw [← BitVec.ofNat_add]
    exact (v.writePerm _ (byte he.outFits (Nat.le_refl _) (Nat.add_le_add_left (minWidth a) _) hj)).2
  have ea : evalAddrMode t (.Offset (argReg 3) 0) = (addr a.out,none) := by
    change (get t 3 + 0#64,none) = _; rw [dst,BitVec.add_zero]
  change t.readReg64 (argReg 1) = val at src
  unfold argReg at ea src
  simp only [write,Program.evalInst,execInstWithSvc,execStr,ea,can,src,argReg,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,Arm64.Memory.writeSized,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg]

theorem update (h : Layout false e a c) (v : Valid false e m a)
    (he : Entry m a) (ex : Exit false e t) (val : BitVec 64) :
    Exit false e (t.setMem (t.mem.write64 (addr a.out) val)).advancePC := by
  have fit : Fits a.out 8 := by have := he.outFits;have := minWidth a; unfold Fits at *;omega
  have sub : ∀ x, Within a.out 8 x → Writable a x := by
    have := minWidth a;unfold Writable Within;intros;omega
  refine ⟨ex.run,ex.sp,ex.kept,ex.fp,?_,fun x => (perm_write64 ..).trans (ex.perm x),
    fun x hx => isLazyFree_write64_false _ _ _ _ (ex.lazy x hx),?_⟩
  · intro x hx
    have hd : x.1+8 ≤ depth false := by
      simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> simp [depth]
    refine (word (location (lowFit v) hd).2 (Nat.le_refl _) (Nat.le_refl _) ?_).trans (ex.slots x hx)
    intro q hq
    apply read8_write64_outside _ _ fit
    exact fun w => (v.stackApart q (lowStack v (by unfold Within loc at *;omega))).2.2 (sub q w)
  · exact BuilderPaymentQuorum.codeLoaded_write64_outside (base := e.base) (len := e.textBytes)
      ex.loaded (by rw [h.code];rfl) (by rw [h.code,ofWords_code_length,Array.length_toList,length,h.text])
      _ _ fit (fun q w => v.dataApart q (sub q w))

end Lantern.Proofs.ARM64.GetAncestor

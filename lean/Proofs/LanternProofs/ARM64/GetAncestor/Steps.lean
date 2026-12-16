import LanternProofs.ARM64.GetAncestor.Prepared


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

theorem Frame.load (h : Layout g e a c) (v : Valid g e m a) (f : Frame g e m mem xs) :
    e.prog.CodeLoaded mem := by
  refine codeLoaded_of_mem_eq v.loaded (fun i hi => ?_) f.perm f.lazy
  rw [v.memory]
  apply f.outside
  intro hs
  apply (v.stackApart _ hs).1
  have hb : e.prog.base = e.base := by rw [h.code]; rfl
  have hs' : e.prog.code.length = e.textBytes := by
    rw [h.code,ofWords_code_length,Array.length_toList,length,h.text]
  rw [hs'] at hi
  have hp := v.placed
  unfold image Within
  rw [hb,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem Frame.canWrite (v : Valid g e m a) (f : Frame g e m mem xs)
    (d : Nat) (hd : d+8 ≤ depth g) : mem.canWrite (low g e + addr d) 8 = true := by
  rw [canWrite_of_perm_eq f.perm]
  exact canWrite8_of_canWrite1 _ _ fun j hj => (v.stackPerm _ (cellIn v d hd j hj)).2

theorem Frame.loadInput (v : Valid g e m a) (f : Frame g e m mem xs)
    {base : Nat} (hf : Fits base 8) (hr : ∀ x, Within base 8 x → Readable a x) :
    mem.canRead (addr base) 8 = true ∧ mem.read64 (addr base) = addr (u64At m base) := by
  constructor
  · apply canRead_of_perm_mono f.perm f.lazy
    apply canRead8_of_canRead1
    intro j hj
    rw [← BitVec.ofNat_add]
    exact v.readPerm _ (hr _ (byte hf (Nat.le_refl _) (Nat.le_refl _) hj))
  · apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At mem mem.read8 (fun _ => rfl),
      addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)]
    exact word hf (Nat.le_refl _) (Nat.le_refl _) (fun _ q => f.inputs v _ (hr _ q))

theorem alignedSP (h : s.sp.toNat % 16 = 0) : checkRegSPAligned s .sp = true := by
  unfold checkRegSPAligned
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, h]; rfl

abbrev Seq (e : Contract.Env) (s t : State) (ev : Event) (d : Nat := 0) :=
  ∀ f l, DWalk e.prog e.mkEvent d t f l → DWalk e.prog e.mkEvent 0 s f (ev::l)

theorem one {i : Instr} (running : s.status = .Running)
    (fetchI : e.prog.fetchMem s.mem s.pc = some i)
    (flat : isReturn i = false) (d : Nat) (depthOk : depthAfter i 0 = d)
    (eq : e.prog.evalInst i s = t) {ev : Event} (obs : e.mkEvent i s = ev) :
    Seq e s t ev d := by
  intro f l walk
  rw [← obs]
  exact DWalk.step running fetchI (by simp [flat]) (by rw [eq,depthOk];exact walk)

theorem pushStep (g : Bool) (p : Program) (s : State) (sp : BitVec 64)
    (al : s.sp.toNat % 16 = 0) (eq : s.sp - addr (depth g) = sp)
    (wa : s.mem.canWrite (sp + addr 0) 8 = true) (wb : s.mem.canWrite (sp + addr 8) 8 = true) :
    p.evalInst (push g) s =
      ((s.setMem ((s.mem.write64 (sp + addr 0) (get s 29)).write64
        (sp + addr 8) (get s 30))).writeReg64 .sp sp).advancePC := by
  have hsp : checkAddrSPAligned s (.PreIndex .sp (-addr (depth g))) = true := alignedSP al
  have ea : evalAddrMode s (.PreIndex .sp (-addr (depth g))) = (sp,some (.sp,sp)) := by
    dsimp only [evalAddrMode,State.readReg64]
    rw [show s.sp + -addr (depth g) = sp by rw [← eq];bv_omega]
  have z : sp + addr 0 = sp := BitVec.add_zero _
  rw [z] at wa ⊢
  change s.mem.canWrite (sp + 8#64) 8 = true at wb
  simp only [push,Program.evalInst,execInstWithSvc,execStp,hsp,ea,wa,wb,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,Arm64.Memory.writeSized]
  rfl

theorem strStep (p : Program) (s : State) (r : Nat) (d : Nat) (sp val : BitVec 64)
    (al : s.sp.toNat % 16 = 0) (eq : s.sp = sp) (value : get s r = val)
    (can : s.mem.canWrite (sp + addr d) 8 = true) :
    p.evalInst (write r .sp (addr d)) s =
      (s.setMem (s.mem.write64 (sp + addr d) val)).advancePC := by
  have hsp : checkAddrSPAligned s (.Offset .sp (addr d)) = true := alignedSP al
  have ea : evalAddrMode s (.Offset .sp (addr d)) = (sp + addr d,none) := by
    dsimp only [evalAddrMode,State.readReg64]; rw [eq]
  change s.readReg64 (argReg r) = val at value
  simp only [write,Program.evalInst,execInstWithSvc,execStr,hsp,ea,can,value,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,Arm64.Memory.writeSized]

theorem regStep (p : Program) (s : State) (r : Nat) (base val : BitVec 64)
    (eq : get s r = base) (can : s.mem.canRead base 8 = true) (w : s.mem.read64 base = val) :
    p.evalInst (read r (argReg r) 0) s = (put s r val).advancePC := by
  change s.readReg64 (argReg r) = base at eq
  have ea : evalAddrMode s (.Offset (argReg r) 0) = (base,none) := by
    simp [evalAddrMode,eq]
  unfold argReg at ea
  simp only [read,Program.evalInst,execInstWithSvc,execLdr,ea,can,w,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,MemWidth.bytes,Arm64.Memory.readSized,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,argReg,State.writeReg]
  rfl

theorem ptr29 (p : Program) (s : State) :
    p.evalInst (ptr 29 0) s = (put s 29 (s.sp + addr 0)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,ptr,execAddSubImm,State.readReg,State.readReg64,
    evalAddSub,addWithCarry64_false_res,State.writeReg,put,argReg,
    show BitVec.zeroExtend 64 (0#12 : BitVec 12) = 0#64 from rfl]
  <;> rfl

theorem ptr1 (p : Program) (s : State) :
    p.evalInst (ptr 1 16) s = (put s 1 (s.sp + addr 16)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,ptr,execAddSubImm,State.readReg,State.readReg64,
    evalAddSub,addWithCarry64_false_res,State.writeReg,put,argReg,
    show BitVec.zeroExtend 64 (16#12 : BitVec 12) = 16#64 from rfl]
  <;> rfl

theorem ptr2 (p : Program) (s : State) :
    p.evalInst (ptr 2 32) s = (put s 2 (s.sp + addr 32)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,ptr,execAddSubImm,State.readReg,State.readReg64,
    evalAddSub,addWithCarry64_false_res,State.writeReg,put,argReg,
    show BitVec.zeroExtend 64 (32#12 : BitVec 12) = 32#64 from rfl]
  <;> rfl

theorem ptr3 (p : Program) (s : State) :
    p.evalInst (ptr 3 40) s = (put s 3 (s.sp + addr 40)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,ptr,execAddSubImm,State.readReg,State.readReg64,
    evalAddSub,addWithCarry64_false_res,State.writeReg,put,argReg,
    show BitVec.zeroExtend 64 (40#12 : BitVec 12) = 40#64 from rfl]
  <;> rfl

end Lantern.Proofs.ARM64.GetAncestor

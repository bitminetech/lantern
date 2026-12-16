import LanternProofs.ARM64.ValidatorReward.Cursor

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

variable {i : Nat}

theorem move (v : Admit e m a) (C : Cursor e m a s i) {x : Instr} {ac : List DataAccess}
    {d : BitVec 5} {z : BitVec 64}
    (hd : Decoded (early a) a.preset i x) (nr : isReturn x = false) (nc : isCall x = false)
    (ev : mkEvent x s = ⟨s.pc,s.sp,ac,none⟩) (small : d.toNat < 18)
    (step : let f := e.prog.evalInst x s
            f.pc = s.pc + 4#64 ∧ f.mem = s.mem ∧ f.status = s.status ∧ f.sp = s.sp ∧
            f.pstate = s.pstate ∧ f.readReg64 (.gpr d) = z ∧
            ∀ k : BitVec 5, k ≠ d → f.readReg64 (.gpr k) = s.readReg64 (.gpr k)) :
    ∃ t, Cursor e m a t (i+1) ∧ Prefix e s t [atStep e a i ac] ∧ t.readReg64 (.gpr d) = z ∧
      ∀ k : BitVec 5, k ≠ d → t.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
  obtain ⟨pc,mem,run,sp,_,val,rest⟩ := step
  exact ⟨_,tick C small pc mem run sp rest,one v C hd nr nc ev,val,rest⟩

theorem mkEvent_ldr_off (s : Arm64.State) (rt rn : BitVec 5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea) :
    mkEvent (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      ⟨s.pc, s.sp, [⟨false, ea, 8⟩], none⟩ := by
  dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent, dataAccesses, evalAddrMode, MemWidth.bytes]
  rw [hea]

theorem mkEvent_ldr_reg (s : Arm64.State) (rt rn rm : BitVec 5) (ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) = ea) :
    mkEvent (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s =
      ⟨s.pc, s.sp, [⟨false, ea, 8⟩], none⟩ := by
  dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent, dataAccesses, evalAddrMode, extendVal, MemWidth.bytes]
  rw [BitVec.shiftLeft_zero, hea]

theorem mkEvent_str_off (s : Arm64.State) (rt rn : BitVec 5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea) :
    mkEvent (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s =
      ⟨s.pc, s.sp, [⟨true, ea, 8⟩], none⟩ := by
  dsimp only [mkEvent,lantern_get_total_active_balance.mkEvent, dataAccesses, evalAddrMode, MemWidth.bytes]
  rw [hea]


def argTrace (e : Env) (a : Args) :=
  let i := start (early a)
  [atStep e a i [⟨false,addr (frameBase e a + 16),8⟩,⟨false,addr (frameBase e a + 24),8⟩],
   atStep e a (i+1) [⟨false,addr a.index,8⟩]]

theorem loadArgs (v : Admit e m a) (ent : Entry m a) (p : Ready e m a s) :
    ∃ u, Cursor e m a u (start (early a)+2) ∧ Prefix e s u (argTrace e a) ∧
      u.readReg64 (.gpr 0#5) = addr a.state ∧ u.readReg64 (.gpr 1#5) = addr (idx m a) := by
  have C : Cursor e m a s (start (early a)) :=
    ⟨p.run,p.pc,p.sp,p.preserved,p.kept,p.frame,p.value,p.upper,p.pos⟩
  have h1 := slotCanRead v p.frame (k:=16) (by decide)
  have h2 := slotCanRead v p.frame (k:=24) (by decide)
  have off : s.sp + 16#64 = addr (frameBase e a + 16) := by rw [p.sp];exact frameAddress e a 16
  have off' : s.sp + 16#64 + 8#64 = addr (frameBase e a + 24) := by
    rw [BitVec.add_assoc,p.sp];exact frameAddress e a 24
  let t := ((s.writeReg64 (.gpr 0#5) (addr a.state)).writeReg64 (.gpr 1#5) (addr a.index)).advancePC
  have step : e.prog.evalInst popArgs s = t := by
    simp only [popArgs, Program.evalInst,execInstWithSvc,execLdp]
    rw [show checkAddrSPAligned s (.Offset .sp 16#64) = true from C.al v]
    simp only [evalAddrMode,State.readReg64,MemWidth.bytes,Bool.false_eq_true,ite_false]
    rw [off',off]
    have w1 : s.mem.read64 (addr (frameBase e a + 16)) = addr a.state := p.kept 2 (by decide)
    have w2 : s.mem.read64 (addr (frameBase e a + 24)) = addr a.index := p.kept 3 (by decide)
    simp only [Arm64.Memory.readSized,h1,h2,w1,w2,Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false];rfl
  have hd : Decoded (early a) a.preset (start (early a)) popArgs :=
    ⟨by cases early a <;> cases a.preset <;> decide,decpopArgs _ _⟩
  have ct : Cursor e m a t (start (early a)+1) := by
    refine ⟨p.run,?_,p.sp,?_,p.kept,p.frame,p.value,p.upper,p.pos⟩
    · change s.pc + 4#64 = _
      rw [p.pc,advancePc,Nat.mul_succ]
    · intro j lo hi
      have ne (k : Nat) (h : k < 2) : BitVec.ofNat 5 j ≠ BitVec.ofNat 5 k := by
        intro eq
        have := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
        omega
      unfold t argReg
      rw [BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (ne 1 (by decide)),
        writeReg64_readReg64_diff _ _ _ _ (ne 0 (by decide))]
      exact p.preserved _ lo hi
  have path := one (ac:=[⟨false,addr (frameBase e a + 16),8⟩,⟨false,addr (frameBase e a + 24),8⟩])
      v C hd rfl rfl (by
        simp only [mkEvent,lantern_get_total_active_balance.mkEvent,popArgs,dataAccesses,evalAddrMode,State.readReg64,MemWidth.bytes,Bool.false_eq_true,ite_false]
        rw [off',off])
  rw [step] at path
  have atIndex : t.readReg64 (.gpr 1#5) + 0#64 = addr a.index := by rw [BitVec.add_zero];rfl
  obtain ⟨can,val⟩ := publicWord v ct ent.fits (fun _ hp => .inr hp)
  have dx : Decoded (early a) a.preset (start (early a)+1) readIndex :=
    ⟨by cases early a <;> cases a.preset <;> decide,decreadIndex _ _⟩
  obtain ⟨u,cu,path',u1,rest⟩ := move (d:=1#5) v ct dx rfl rfl
    (mkEvent_ldr_off t 1 1 _ _ atIndex) (by decide) (BaseReward.step_ldr_off _ _ _ _ (by decide) _ _ atIndex can)
  exact ⟨u,cu,Prefix.append path path',rest 0 (by decide),u1.trans val⟩

end Lantern.Proofs.ARM64.ValidatorReward

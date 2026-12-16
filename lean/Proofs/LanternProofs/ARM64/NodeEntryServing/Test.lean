import LanternProofs.ARM64.NodeEntryServing.Leave

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

variable {i : Nat}
theorem assign (v : Admit e m a) (c : Cursor e m a s i) {x : Instr} {ac : List DataAccess}
    {d : BitVec 5} {z : BitVec 64}
    (hd : Decoded i x) (nr : isReturn x = false) (nc : isCall x = false)
    (ev : mkEvent x s = ⟨s.pc,s.sp,ac,none⟩) (small : d.toNat < 18)
    (step : e.prog.evalInst x s = (s.writeReg64 (.gpr d) z).advancePC) :
    ∃ t, Cursor e m a t (i+1) ∧ Prefix e s t [atStep e a i ac] ∧ t.mem = s.mem ∧
      t.pstate = s.pstate ∧ t.readReg64 (.gpr d) = z ∧
      ∀ k : BitVec 5, k ≠ d → t.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
  have p := one v c hd nr nc ev
  rw [step] at p
  have rest (k : BitVec 5) (hk : k ≠ d) :
      (s.writeReg64 (.gpr d) z).advancePC.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
    rw [BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ hk]
  refine ⟨(s.writeReg64 (.gpr d) z).advancePC,tick c small rfl rfl rfl rfl rest,p,rfl,rfl,?_,rest⟩
  rw [BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by intro eq;rw [eq] at small;revert small;decide)]

theorem jump (v : Admit e m a) (c : Cursor e m a s i) {x : Instr} {j : Nat}
    (hd : Decoded i x) (nr : isReturn x = false) (nc : isCall x = false)
    (ev : mkEvent x s = ⟨s.pc,s.sp,[],none⟩)
    (step : let t := e.prog.evalInst x s
            t.pc = wrapperPC e (4*j) ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
            ∀ k, t.readReg64 (.gpr k) = s.readReg64 (.gpr k)) :
    ∃ t, Cursor e m a t j ∧ Prefix e s t [atStep e a i] ∧ t.mem = s.mem ∧
      ∀ k, t.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
  obtain ⟨pc,mem,run,sp,reg⟩ := step
  exact ⟨_,⟨run.trans c.run,pc,sp.trans c.sp,fun j lo hi => (reg _).trans (c.preserved j lo hi),
    by unfold SavedWords;rw [mem];exact c.kept,by rw [mem];exact c.frame,by rw [mem];exact c.outside⟩,
    one v c hd nr nc ev,mem,reg⟩


theorem reload {k : Nat} {d : BitVec 5} (v : Admit e m a) (c : Cursor e m a s i)
    (hd : Decoded i (.ldr .W64 .X64 false (.gpr d) (.Offset .sp (addr k))))
    (small : d.toNat < 18) (fit : k+8 ≤ 48) :
    ∃ t, Cursor e m a t (i+1) ∧ Prefix e s t [atStep e a i [⟨false,cell e a k,8⟩]] ∧ t.mem = s.mem ∧
      t.readReg64 (.gpr d) = s.mem.read64 (cell e a k) ∧
      ∀ j : BitVec 5, j ≠ d → t.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
  have ad : s.readReg64 .sp + addr k = cell e a k := by
    change s.sp + addr k = _;rw [c.sp];exact frameAddress e a k
  have st := loadWord e.prog s d .sp (addr k) (c.al v) (by rw [ad];exact slotCanRead v c.frame fit)
  rw [ad] at st
  obtain ⟨t,C,P,M,_,V,R⟩ := assign (ac:=[⟨false,cell e a k,8⟩]) v c hd rfl rfl
    (by rw [← ad];rfl) small st
  exact ⟨t,C,P,M,V,R⟩

def testTrace (e : Env) (a : Args) :=
  [atStep e a 8 [⟨false,cell e a 40,8⟩],atStep e a 9 [⟨false,addr a.out,8⟩],atStep e a 10]

theorem test (v : Admit e m a) (ent : Entry m a) (c : Cursor e m a s 8) (slots : Slots e a s)
    {b : Nat} (held : HoldsU64 s.mem.read8 a.out b) :
    ∃ t, Cursor e m a t (if b = 0 then 11 else 16) ∧ Prefix e s t (testTrace e a) ∧
      t.mem = s.mem ∧ t.readReg64 (argReg 0) = s.readReg64 (argReg 0) ∧ t.readReg64 (argReg 3) = addr a.out := by
  obtain ⟨s9,c9,p8,m8,v8,r8⟩ := reload (k:=40) (d:=3#5) v c ⟨by decide,dec8⟩ (by decide) (by decide)
  have ad : s9.readReg64 (.gpr 3#5) + 0#64 = addr a.out := by rw [v8,BitVec.add_zero];exact slots.out
  have can : s9.mem.canRead (addr a.out) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact c9.frame.readPerm _ (v.entry.writePerm _ (BaseReward.within_of_add ent.outFits hj)).1
  have st := loadWord e.prog s9 9#5 (.gpr 3#5) 0#64 (c9.al v) (by rwa [ad])
  rw [ad] at st
  obtain ⟨u,cu,p9,m9,_,v9,r9⟩ := assign (x:=i9) (ac:=[⟨false,addr a.out,8⟩]) v c9 ⟨by decide,dec9⟩ rfl rfl
    (ValidatorReward.mkEvent_ldr_off s9 9 3 _ _ ad) (by decide) st
  have eq : u.readReg64 (.gpr 9#5) = 0 ↔ b = 0 := by
    rw [v9,m8,← BitVec.toNat_inj,read64_toNat_eq_u64At _ _ (fun _ => rfl),held.2];rfl
  have step : e.prog.evalInst i10 u =
      if u.readReg64 (.gpr 9#5) = 0 then u.advancePC else u.setPC (u.pc+24) := by
    by_cases h : u.readReg64 (.gpr 9#5) = 0 <;> simp [i10,Program.evalInst,execInstWithSvc,State.readReg,h]
  obtain ⟨t,C,P,M,R⟩ := jump (x:=i10) (j:=if b = 0 then 11 else 16) v cu ⟨by decide,dec10⟩ rfl rfl rfl (by
    rw [step];simp only [eq];split <;> refine ⟨?_,rfl,rfl,rfl,fun _ => rfl⟩
    · change u.pc+4#64 = _;rw [cu.pc,advancePc]
    · change u.pc+24#64 = _;rw [cu.pc];unfold wrapperPC addr;bv_omega)
  refine ⟨t,C,p8.append (p9.append P),M.trans (m9.trans m8),?_,?_⟩
  · exact (R 0#5).trans ((r9 _ (by decide)).trans (r8 _ (by decide)))
  · exact (R 3#5).trans ((r9 _ (by decide)).trans (v8.trans slots.out))

end Lantern.Proofs.ARM64.NodeEntryServing

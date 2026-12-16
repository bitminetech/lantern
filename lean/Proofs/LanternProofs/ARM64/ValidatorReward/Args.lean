import LanternProofs.ARM64.ValidatorReward.Save

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

theorem evalStoreSp (prog : Program) (s : State) (rt : Reg) (off : Lantern.Reference.Address)
    (hal : s.spAligned = true) (hp : s.mem.canWrite (s.sp + off) 8 = true) :
    prog.evalInst (.str .X64 rt (.Offset .sp off)) s =
      ({ s with mem := s.mem.write64 (s.sp + off) (s.readReg64 rt) }).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStr]
  rw [show checkAddrSPAligned s (.Offset .sp off) = true from hal]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

def savedArgs (e : Env) (a : Args) : List Event :=
  [row e a 8 [⟨true,addr (frameBase e a+16),8⟩,⟨true,addr (frameBase e a+24),8⟩],
   row e a 12 [⟨true,addr (frameBase e a+32),8⟩]]

theorem evalPair (prog : Program) (s : State) (hal : s.spAligned = true)
    (hw : s.mem.canWrite (s.sp + addr 16) 8 = true)
    (hw' : s.mem.canWrite (s.sp + addr 16 + 8#64) 8 = true) :
    prog.evalInst i2 s =
      (s.setMem ((s.mem.write64 (s.sp + addr 16) (s.readReg64 (.gpr 0#5))).write64
        (s.sp + addr 16 + 8#64) (s.readReg64 (.gpr 1#5)))).advancePC := by
  dsimp only [i2,Arm64.Program.evalInst,execInstWithSvc,execStp]
  rw [show checkAddrSPAligned s (.Offset .sp 16#64) = true from hal]
  dsimp only [evalAddrMode,State.readReg64,MemWidth.bytes]
  change s.mem.canWrite (s.sp + 16#64) 8 = true at hw
  change s.mem.canWrite (s.sp + 16#64 + 8#64) 8 = true at hw'
  simp only [hw,hw',Bool.and_self,Bool.not_true,Bool.false_eq_true,ite_false]
  rfl

def value (e : Env) (a : Args) (k : Nat) : BitVec 64 :=
  match k with
  | 0 => e.state.readReg64 (.gpr 29#5)
  | 1 => e.state.readReg64 (.gpr 30#5)
  | 2 => addr a.state
  | 3 => addr a.index
  | _ => addr a.out

def saved (e : Env) (a : Args) (m : Arm64.Memory) (n : Nat := 5) :=
  ∀ k, k < n → m.read64 (addr (frameBase e a + 8*k)) = value e a k

theorem saved.add {e m a mem n} (ha : Admit e m a) (old : saved e a mem n) (lt : n < 5) :
    saved e a (mem.write64 (addr (frameBase e a+8*n)) (value e a n)) (n+1) := by
  intro k hk
  have fits := slotFits ha (k:=8*n) (by omega)
  by_cases eq : k = n
  · subst k;exact readStored _ _ _ fits
  rw [readBeforeWrite _ _ fits (slotFits ha (k:=8*k) (by omega)) (.inl (by omega))]
  exact old k (by omega)

theorem save {e m a} (ha : Admit e m a) :
    ∃ f, Prefix e e.state f (saveTrace e a ++ savedArgs e a) ∧ f.pc = wrapperPC e 16 ∧
      f.sp = addr (frameBase e a) ∧ f.status = .Running ∧ FrameMemory e m f.mem ∧
      saved e a f.mem ∧
      (∀ j : BitVec 5, j ≠ 29#5 → f.readReg64 (.gpr j) = e.state.readReg64 (.gpr j)) ∧
      floatingState f = floatingState e.state := by
  obtain ⟨s,_,pref,_,pc,sp,run,hm,fp,regs,fl,rfl⟩ := setFrameReg ha
  have initial : saved e a s.mem 2 := by
    intro k hk
    have x := fp k hk
    match k with
    | 0 | 1 => exact x
    | _+2 => omega
  let b := frameBase e a
  let mem1 := s.mem.write64 (addr (b+16)) (addr a.state)
  let mem2 := mem1.write64 (addr (b+24)) (addr a.index)
  let t := (s.setMem mem2).advancePC
  let f := (t.setMem (mem2.write64 (addr (b+32)) (addr a.out))).advancePC
  have hw := slotCanWrite ha hm (k:=16) (by decide)
  have hw' := slotCanWrite ha hm (k:=24) (by decide)
  have ha1 : s.sp + addr 16 = addr (b+16) := by rw [sp,frameAddress]
  have ha2 : s.sp + addr 16 + 8#64 = addr (b+24) := by rw [ha1];exact nextWord e a 16
  have x0 : s.readReg64 (.gpr 0#5) = addr a.state := (regs _ (by decide)).trans (ha.entry.argRegs 0 (by simp [argsList]))
  have x1 : s.readReg64 (.gpr 1#5) = addr a.index := (regs _ (by decide)).trans (ha.entry.argRegs 1 (by simp [argsList]))
  have eq : e.prog.evalInst i2 s = t := by
    rw [evalPair _ _ (frameSpAligned ha sp) (ha1 ▸ hw) (ha2 ▸ hw'),ha2,ha1,x0,x1]
  have first := flatOne ha.matching hm.loaded run pc (by decide) (by cases early a <;> cases a.preset <;> decide) (dec2 (early a) a.preset) rfl rfl eq
  have h1 : FrameMemory e m (s.setMem mem1).mem := hm.store ha (k:=16) (by decide) _
  have h2 : FrameMemory e m t.mem := h1.store ha (k:=24) (by decide) _
  have pct : t.pc = wrapperPC e 12 := by change s.pc + 4#64 = _;rw [pc,advancePc]
  have spt : t.sp = addr b := sp
  have ha3 : t.sp + addr 32 = addr (b+32) := by rw [spt];exact frameAddress _ _ _
  have x3 : t.readReg64 (.gpr 3#5) = addr a.out := (regs 3#5 (by decide)).trans (ha.entry.argRegs 3 (by simp [argsList]))
  have eq' : e.prog.evalInst i3 t = f := by
    unfold i3
    change t.sp + 32#64 = _ at ha3
    rw [evalStoreSp _ _ _ _ (frameSpAligned ha spt) (ha3 ▸ slotCanWrite ha h2 (k:=32) (by decide)),ha3,x3]
    rfl
  have second := flatOne ha.matching h2.loaded run pct (by decide) (by cases early a <;> cases a.preset <;> decide) (dec3 (early a) a.preset) rfl rfl eq'
  have log : [e.mkEvent i2 s,e.mkEvent i3 t] = savedArgs e a := by
    rw [ha.matching.mkEvent]
    change ([⟨s.pc,s.sp,[⟨true,s.sp+addr 16,8⟩,⟨true,s.sp+addr 16+8#64,8⟩],none⟩,
      ⟨t.pc,t.sp,[⟨true,t.sp+addr 32,8⟩],none⟩] : List Event) = _
    rw [ha2,ha1,ha3,pc,pct,spt,sp]
    rfl
  refine ⟨f,?_,?_,sp,run,h2.store ha (k:=32) (by decide) _,?_,regs,fl⟩
  · rw [←log];exact pref.append (first.append second)
  · change t.pc + 4#64 = _;rw [pct,advancePc]
  · exact ((initial.add ha (by decide)).add ha (by decide)).add ha (by decide)

end Lantern.Proofs.ARM64.ValidatorReward

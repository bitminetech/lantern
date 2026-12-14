import LanternProofs.ARM64.lantern_is_merge_transition_complete.Scan

/-! The ARM64 header decisions are resolved by their actual linked conditional branches. -/
namespace Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

abbrev Prefix (e : Env) (s f : State) (ev : List Event) : Prop :=
  ∀ final tail, DWalk e.prog e.mkEvent 0 f final tail →
    DWalk e.prog e.mkEvent 0 s final (ev ++ tail)

theorem Prefix.append {e : Env} {s t f : State} {pre post : List Event}
    (hp : Prefix e s t pre) (hq : Prefix e t f post) : Prefix e s f (pre ++ post) := by
  intro final tail h
  rw [List.append_assoc]
  exact hp final _ (hq final tail h)

theorem flatOne {e : Env} {p : Preset} {s f : State} {off : Nat} {i : Instr}
    (hm : Match p e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hpc : s.pc = wrapperPC e off) (hal : off % 4 = 0) (hsz : off / 4 < (linkedWords p).size)
    (hd : Arm64.decode (linkedWords p)[off / 4]! = some i)
    (hnr : isReturn i = false) (hdp : isCall i = false) (hv : e.prog.evalInst i s = f) :
    Prefix e s f [e.mkEvent i s] := by
  intro final tail h
  have hfetch : e.prog.fetchMem s.mem s.pc = some i :=
    (wrapperFetch hm hc hal hsz hpc).trans hd
  exact dwalk_flat_step hr hfetch hnr hdp (hv.symm ▸ h)

def atMain (p : Preset) (off : Nat) : Nat := off - (if p = .minimal then 8 else 0)

inductive Gate where
  | packed
  | words
  | shared

def gateAt (p : Preset) (g : Gate) : Nat := atMain p (match g with
  | .packed => 0x50
  | .words => 0x70
  | .shared => 0x9c)

def gateDisp : Gate → Nat
  | .packed => 0x4c
  | .words => 0x2c
  | .shared => 0x20

def gateInstr (g : Gate) : Instr := .cbz .W64 false (.gpr 0) (addr (gateDisp g))

theorem evalCbz (prog : Program) (s : State) (r : Reg) (b : Bool) (d : Lantern.Reference.Address) :
    prog.evalInst (.cbz .W64 b r d) s =
      if (if b then (s.readReg64 r == 0#64) != true else s.readReg64 r == 0#64) then
        s.setPC (s.pc + d) else s.advancePC := rfl

theorem afterOffset (e : Env) (off d : Nat) :
    wrapperPC e off + addr d = wrapperPC e (off + d) := by
  change e.base + 64#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 d =
    e.base + 64#64 + BitVec.ofNat 64 (off + d)
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem gate {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (ha : Admit e m a) (hf : InFrame e m a s) (g : Gate)
    (hp : s.pc = wrapperPC e (gateAt a.preset g)) (v : Lantern.Reference.Address)
    (hv : s.readReg64 (.gpr 0) = v) :
    ∃ f ev, Prefix e s f ev ∧ ev.length = 1 ∧ InFrame e m a f ∧ f.mem = s.mem ∧
      f.readReg64 (.gpr 0) = v ∧
      f.pc = wrapperPC e (gateAt a.preset g + (if v = 0 then gateDisp g else 4)) ∧
      ev = [row e (gateAt a.preset g)] := by
  let next := if v = 0 then gateDisp g else 4
  let f := s.setPC (wrapperPC e (gateAt a.preset g + next))
  have hstep : e.prog.evalInst (gateInstr g) s = f := by
    rw [gateInstr, evalCbz, hv]
    change (if v == 0#64 then s.setPC (s.pc + addr (gateDisp g)) else s.advancePC) = f
    by_cases hz : v = 0
    · have hb : (v == 0#64) = true := beq_iff_eq.mpr hz
      rw [hb]
      simp only [ite_true, f, next, hz, hp, afterOffset]
    · have hb : (v == 0#64) = false := beq_false_of_ne hz
      rw [hb]
      simp only [Bool.false_eq_true, ite_false, hz, f, next]
      change s.setPC (s.pc + 4#64) = _
      rw [hp, advancePc]
  refine ⟨f, [e.mkEvent (gateInstr g) s],
    flatOne ha.matching hf.loaded hf.running hp (by cases a.preset <;> cases g <;> decide)
      (by cases a.preset <;> cases g <;> decide) (by cases a.preset <;> cases g <;> decide)
      rfl rfl hstep,
    rfl, ⟨hf.sp, hf.header, hf.running, hf.preserved, hf.readPerm, hf.writePerm, hf.loaded, hf.reserved, hf.floating⟩, rfl, hv, rfl, ?_⟩
  rw [ha.matching.mkEvent]
  change ([(⟨s.pc, s.sp, [], none⟩ : Event)]) = _
  rw [hp, hf.sp]
  rfl

def extraTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  [row e (atMain a.preset 0x74) [⟨false, addr (headerBase m a + 0x1c8), 8⟩],
   row e (atMain a.preset 0x78), row e (atMain a.preset 0x7c)]

def loadExtra : Instr := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 0x1c8)
def clearFlag : Instr := .moveWide .W64 .MOVZ (.gpr 0) 0 0
def skipExtra : Instr := .cbz .W64 true (.gpr 9) 0x20

private theorem evalLoadExtra (prog : Program) (s : State)
    (hp : s.mem.canRead (s.readReg64 (.gpr 19) + 0x1c8#64) 8 = true) :
    prog.evalInst loadExtra s =
      (s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 (.gpr 19) + 0x1c8#64))).advancePC := by
  dsimp only [loadExtra, Arm64.Program.evalInst, execInstWithSvc, execLdr]
  rw [show checkAddrSPAligned s (.Offset (.gpr 19) 0x1c8) = true from rfl]
  change (if !s.mem.canRead (s.readReg64 (.gpr 19) + 0x1c8#64) 8 then
    s.setStatus (.Exception "permission fault") else
    (s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 (.gpr 19) + 0x1c8#64))).advancePC) = _
  rw [hp]
  rfl

theorem checkExtra {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (he : Entry m a) (ha : Admit e m a) (hf : InFrame e m a s) (hp : s.pc = wrapperPC e (atMain a.preset 0x74)) :
    ∃ f ev, Prefix e s f ev ∧ ev.length = 3 ∧ InFrame e m a f ∧ f.mem = s.mem ∧
      f.readReg64 (.gpr 0) = 0 ∧
      f.pc = wrapperPC e (atMain a.preset (if extraCount m a = 0 then 0x80 else 0x9c)) ∧
      ev = extraTrace e m a := by
  let b := headerBase m a + 0x1c8
  let n := extraCount m a
  have hfit : Fits b 8 := he.subHeaderFits (by decide : 0x1c8 + 8 ≤ headerFixed)
  have hr (q : Lantern.Reference.Address) (hq : Within b 8 q) : readable m a q :=
    he.headerReadable (by decide : 0x1c8 + 8 ≤ headerFixed) q hq
  have haddr : s.readReg64 (.gpr 19) + 0x1c8#64 = addr b := by
    rw [hf.header]
    exact (BitVec.ofNat_add _ _).symm
  have hcan : s.mem.canRead (addr b) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    have hq := within_addr hfit hj
    have hsum : addr b + addr j = addr (b + j) := (BitVec.ofNat_add _ _).symm
    rw [← hsum] at hq
    exact hf.readPerm _ (ha.entry.readPerm _ (hr _ hq))
  have hvalue : s.mem.read64 (addr b) = addr n := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl)]
    have hval : u64At s.mem.read8 b = n := by
      apply AllZero.readLE_agree
      intro i hi
      have hread := hr _ (within_addr hfit hi)
      exact hf.preserved _ (fun h => (ha.entry.stackApart _ h).2.1 hread)
    rw [hval, BitVec.toNat_ofNat]
    have hlt : n < 2 ^ 64 := Nat.lt_of_le_of_lt he.extraLimit (UInt64.toNat_lt _)
    rw [Nat.mod_eq_of_lt hlt]
  let s₁ := (s.writeReg64 (.gpr 9) (addr n)).advancePC
  let s₂ := (s₁.writeReg64 (.gpr 0) 0).advancePC
  let f := s₂.setPC (wrapperPC e (atMain a.preset (if n = 0 then 0x80 else 0x9c)))
  have h₁ : e.prog.evalInst loadExtra s = s₁ := by rw [evalLoadExtra _ _ (haddr ▸ hcan), haddr, hvalue]
  have h₂ : e.prog.evalInst clearFlag s₁ = s₂ := by rw [clearFlag, evalMovez]; rfl
  have p₁ : s₁.pc = wrapperPC e (atMain a.preset 0x78) := by
    change s.pc + 4#64 = _
    rw [hp, advancePc]
    cases a.preset <;> rfl
  have p₂ : s₂.pc = wrapperPC e (atMain a.preset 0x7c) := by
    change s₁.pc + 4#64 = _
    rw [p₁, advancePc]
    cases a.preset <;> rfl
  have hreg : s₂.readReg64 (.gpr 9) = addr n := by
    change ((s₁.writeReg64 (.gpr 0) 0).readReg64 (.gpr 9)) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
    change (s.writeReg64 (.gpr 9) (addr n)).readReg64 (.gpr 9) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]
  have h₃ : e.prog.evalInst skipExtra s₂ = f := by
    rw [skipExtra, evalCbz, hreg]
    have hsmall : n < 2^64 := Nat.lt_of_le_of_lt he.extraLimit (UInt64.toNat_lt _)
    by_cases hn : n = 0
    · simp only [hn, f, show addr 0 = 0#64 from rfl, beq_self_eq_true, bne_self_eq_false,
        Bool.false_eq_true, ite_false, ite_true]
      change s₂.setPC (s₂.pc + 4#64) = _
      rw [p₂, advancePc]
      cases a.preset <;> rfl
    · have haddr : addr n ≠ 0#64 := by
        intro ht
        apply hn
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall] using congrArg BitVec.toNat ht
      simp only [beq_false_of_ne haddr, f, hn, ite_false, ite_true, show (false != true) = true from rfl]
      change (s₂.setPC (s₂.pc + 0x20#64)) = _
      rw [p₂, afterOffset]
      cases a.preset <;> rfl
  refine ⟨f, _, (flatOne ha.matching hf.loaded hf.running hp (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl h₁).append
    ((flatOne ha.matching (show e.prog.CodeLoaded s₁.mem from hf.loaded)
      (show s₁.status = .Running from hf.running) p₁ (by cases a.preset <;> decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl h₂).append
      (flatOne ha.matching (show e.prog.CodeLoaded s₂.mem from hf.loaded)
        (show s₂.status = .Running from hf.running) p₂ (by cases a.preset <;> decide)
        (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl h₃)),
    rfl, ?_, rfl, ?_, rfl, ?_⟩
  · refine ⟨hf.sp, ?_, hf.running, hf.preserved, hf.readPerm, hf.writePerm, hf.loaded, ?_, hf.floating⟩
    · change ((s₁.writeReg64 (.gpr 0) 0).readReg64 (.gpr 19)) = _
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
      change (s.writeReg64 (.gpr 9) (addr n)).readReg64 (.gpr 19) = _
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), hf.header]
    · change ((s₁.writeReg64 (.gpr 0) 0).readReg64 (.gpr 18)) = _
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
      change (s.writeReg64 (.gpr 9) (addr n)).readReg64 (.gpr 18) = _
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact hf.reserved
  · change (s₁.writeReg64 (.gpr 0) 0).readReg64 (.gpr 0) = _
    rw [writeReg64_readReg64_same _ _ (by decide)]
  · rw [ha.matching.mkEvent]
    have hAddr : (evalAddrMode s (.Offset (.gpr 19) 0x1c8)).1 =
        addr (headerBase m a + 0x1c8) := by
      change s.readReg64 (.gpr 19) + 0x1c8#64 = _
      rw [hf.header]
      exact (BitVec.ofNat_add _ _).symm
    have hs₁ : s₁.sp = addr (frameBase e) := hf.sp
    have hs₂ : s₂.sp = addr (frameBase e) := hf.sp
    simp only [extraTrace, row, lantern_all_zero.event, loadExtra, clearFlag, skipExtra, dataAccesses,
      MemWidth.bytes, hp, hf.sp, p₁, p₂, hs₁, hs₂, hAddr] <;> rfl

end Lantern.Proofs.ARM64.lantern_is_merge_transition_complete

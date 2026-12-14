import X86.Effects
import LanternProofs.X86_64.lantern_is_merge_transition_complete.Flow

/-! Restore the actual frame and retire the caller's return. -/
namespace Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 15000
set_option maxHeartbeats 7500000

def popOffset (n : Nat) : Nat := if n ≤ 4 then 0xd6 + 2 * n else 0xdf + (n - 5)

def popLength (n : Nat) : Nat := if n < 4 then 2 else 1

def restoreInstr (n : Nat) : Instr :=
  ⟨.pop .q (.reg savedRegisters[5 - n]!), popLength n⟩

theorem restoreDecoded (p : Preset) (n : Fin 6) :
    instrAt p (popOffset n) = some (restoreInstr n) ∧
    popOffset n + (restoreInstr n).len ≤ 225 ∧ popOffset n < 225 ∧
    popOffset n + popLength n = popOffset (n.val + 1) ∧ savedRegisters[5 - n.val]! ≠ .rsp := by
  cases p <;> decide +revert

structure Restore (e : Env) (m : Memory) (a : Args) (imageState : Cpu) (n : Nat) (s : Cpu) : Prop where
  pc : s.rip = e.base + addr (popOffset n)
  sp : s.regs.get .rsp = addr (saveSlot e (5 - n)) + (if n = 6 then 8 else 0)
  regs : ∀ k < n, s.regs.get savedRegisters[5 - k]! = e.cpu.regs.get savedRegisters[5 - k]!
  status : s.regs.get .rax = 0
  slots : ∀ k < 6, s.mem.readSize .q (addr (saveSlot e k)) = e.cpu.regs.get savedRegisters[k]!
  returnWord : preservedWord s.mem e.cpu.mem (origin e)
  mem : s.mem = imageState.mem
  loaded : loaded a.preset e.base s.mem
  live : Live s
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem savedRegisterDistinct (i j : Fin 6) :
    i ≠ j → savedRegisters[5 - i.val]! ≠ savedRegisters[5 - j.val]! := by decide +revert

private theorem savedRegistersNotStatus (i : Fin 6) :
    savedRegisters[5 - i.val]! ≠ .rax := by decide +revert

private theorem savedRegsAll (g : GPR) (h : g ∈ sysvCalleeSaved) :
    ∃ n < 6, savedRegisters[5 - n]! = g := by
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨0, by decide, rfl⟩

private theorem popStep {e : Env} {m : Memory} {a : Args} (ha : Admit e m a)
    {imageState s : Cpu} {n : Nat} (hn : n < 6) (h : Restore e m a imageState n s) :
    ∃ t, Lantern.Models.X86_64.Run e.fetch s [(e.base + addr (popOffset n), restoreInstr n)] t ∧
      Restore e m a imageState (n + 1) t ∧
      Observed e s [(e.base + addr (popOffset n), restoreInstr n)]
        [⟨false, addr (saveSlot e (5 - n)), 8⟩] := by
  let g := savedRegisters[5 - n]!
  let t : Cpu := { s with
    regs := (s.regs.set .rsp (s.regs.get .rsp + 8)).set g (e.cpu.regs.get g)
    rip := s.rip + addr (popLength n) }
  have hd := restoreDecoded a.preset ⟨n, hn⟩
  have hno : n ≠ 6 := by omega
  have hs : s.regs.get .rsp = addr (saveSlot e (5 - n)) := by simpa [hno] using h.sp
  have hg : GPR.rsp ≠ g := Ne.symm hd.2.2.2.2
  have hstep : X86.step (restoreInstr n) s = t := by
    change X86.step ⟨.pop .q (.reg g), _⟩ s = t
    rw [step_pop_reg .q g h.live hg]
    simp only [Value.writeView_q, Size.bytes]
    have hv : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.regs.get g := by
      rw [hs]
      exact h.slots _ (by omega)
    rw [hv]
    rfl
  have hf := wrapperFetch ha.matching h.loaded h.pc hd.1 hd.2.1 hd.2.2.1
  have hr : Lantern.Models.X86_64.Run e.fetch s [(s.rip, restoreInstr n)] t :=
    .step h.live hf (hstep ▸ .nil _)
  have hobs : Observed e s [(e.base + addr (popOffset n), restoreInstr n)]
      [⟨false, addr (saveSlot e (5 - n)), 8⟩] := by
    apply Observed.one
    · change [DataAccess.mk false (s.regs.get .rsp) 8] = _
      rw [hs]
    · have hroom := (originRoom ha).1
      have hslot : saveSlot e (5 - n) = origin e - 8 * (6 - n) := by
        unfold saveSlot stackBase
        omega
      rw [hs, hslot]
      exact stackHeight ha (by omega)
  refine ⟨t, by simpa only [h.pc] using hr, ⟨?_, ?_, ?_, ?_, h.slots, h.returnWord, h.mem,
    h.loaded, h.live, h.direction, h.fp⟩, hobs⟩
  · change s.rip + addr (popLength n) = _
    rw [h.pc, BitVec.add_assoc, ← BitVec.ofNat_add, hd.2.2.2.1]
  · change ((s.regs.set .rsp _).set g _).get .rsp = _
    rw [regs_set_ne _ _ _ hg.symm, regs_set_same, hs]
    by_cases hlast : n + 1 = 6
    · have h5 : n = 5 := by omega
      subst n
      rfl
    · have hslot : saveSlot e (5 - n) + 8 = saveSlot e (5 - (n + 1)) := by
        unfold saveSlot
        omega
      rw [ite_eq_right hlast]
      change addr (saveSlot e (5 - n)) + 8#64 = addr (saveSlot e (5 - (n + 1))) + 0#64
      rw [BitVec.add_zero]
      exact (BitVec.ofNat_add _ _).symm.trans (congrArg addr hslot)
  · intro k hk
    change ((s.regs.set .rsp _).set g _).get savedRegisters[5-k]! = _
    by_cases heq : k = n
    · subst k
      exact regs_set_same _ _ _
    · have hkn : k < n := by omega
      have hnot : savedRegisters[5-k]! ≠ g :=
        savedRegisterDistinct ⟨k, by omega⟩ ⟨n, hn⟩ (fun hz => heq (congrArg Fin.val hz))
      have hsp : savedRegisters[5-k]! ≠ .rsp := (restoreDecoded a.preset ⟨k, by omega⟩).2.2.2.2
      rw [regs_set_ne _ _ _ hnot.symm, regs_set_ne _ _ _ hsp.symm, h.regs k hkn]
  · change ((s.regs.set .rsp _).set g _).get .rax = _
    rw [regs_set_ne _ _ _ (savedRegistersNotStatus ⟨n, hn⟩),
      regs_set_ne _ _ _ (by decide), h.status]

def restoredTrace (e : Env) (n : Nat) : List (Val × Instr) :=
  (List.range n).map fun k => (e.base + addr (popOffset k), restoreInstr k)

def restoredAccess (e : Env) (n : Nat) : List DataAccess :=
  (List.range n).map fun k => ⟨false, addr (saveSlot e (5 - k)), 8⟩

theorem restorePrefix {e : Env} {m : Memory} {a : Args} {start : Cpu} (ha : Admit e m a)
    (h : Restore e m a start 0 start) (n : Nat) (hn : n ≤ 6) :
    ∃ t, Lantern.Models.X86_64.Run e.fetch start (restoredTrace e n) t ∧ Restore e m a start n t ∧
      Observed e start (restoredTrace e n) (restoredAccess e n) := by
  induction n with
  | zero => exact ⟨start, .nil _, h, Observed.nil _ _⟩
  | succ n ih =>
    obtain ⟨s, hs, h, hsobs⟩ := ih (by omega)
    obtain ⟨t, hstep, ht, htobs⟩ := popStep ha (by omega : n < 6) h
    refine ⟨t, ?_, ht, ?_⟩
    · simpa only [restoredTrace, List.range_succ, List.map_append, List.map_singleton] using hs.append hstep
    · simpa only [restoredTrace, restoredAccess, List.range_succ, List.map_append, List.map_singleton]
        using Observed.append hs hsobs htobs

def returnPlan (e : Env) : Plan :=
  ⟨restoredTrace e 6 ++ [(e.base + addr 0xe0, ⟨.ret, 1⟩)],
   restoredAccess e 6 ++ [⟨false, addr (origin e), 8⟩]⟩

theorem returnFromFrame {e : Env} {m : Memory} {a : Args} {s : Cpu} (ha : Admit e m a)
    (h : Restore e m a s 0 s) :
    ∃ t trace, Lantern.Models.X86_64.Run e.fetch s trace t ∧ closes 0 trace = true ∧ trace.length = 7 ∧
      Contract.Returned e t ∧ t.regs.get .rax = 0 ∧ t.mem = s.mem ∧ Live t ∧
      floatingState t = floatingState e.cpu ∧ Follows e s trace (returnPlan e) := by
  obtain ⟨u, hr, hu, hpreObs⟩ := restorePrefix ha h 6 (by decide)
  have hsp : u.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hu.sp]
    change addr (saveSlot e 0) + 8#64 = _
    rw [saveSlotAddr ha (by decide)]
    change e.cpu.regs.get .rsp - 8#64 + 8#64 = _
    bv_omega
  have hf : Fits (origin e) 8 := (originRoom ha).2
  have haddr : addr (origin e) = e.cpu.regs.get .rsp := by
    unfold origin addr
    exact BitVec.ofNat_toNat 64 _
  have hw : u.mem.readSize .q (u.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hsp, ← haddr]
    exact sameWord hf hu.returnWord
  have hc : canonical (u.readMem .q (u.regs.get .rsp)) = true := by
    change canonical (u.mem.readSize .q (u.regs.get .rsp)) = true
    rw [hw]
    exact ha.entry.returnCanonical
  let i : Instr := ⟨.ret, 1⟩
  let t := X86.step i u
  have ht : t = { u with regs := u.regs.set .rsp (e.cpu.regs.get .rsp + 8)
                         rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) } := by
    unfold t i
    rw [step_ret_taken hu.live hc, hsp]
    change { u with regs := u.regs.set .rsp _
                    rip := u.mem.readSize .q (e.cpu.regs.get .rsp) } = _
    rw [← hsp, hw, hsp]
    simp only [Value.writeView_q, Bool.false_eq_true, ite_false]
  have hd : instrAt a.preset 0xe0 = some i := by cases a.preset <;> decide
  have hfetch := wrapperFetch ha.matching hu.loaded (show u.rip = e.base + addr 0xe0 from hu.pc)
    hd (by decide) (by decide)
  have hrun : Lantern.Models.X86_64.Run e.fetch u [(u.rip, i)] t := .step hu.live hfetch (.nil _)
  have hwhole := hr.append hrun
  rw [show u.rip = e.base + addr 0xe0 from hu.pc] at hwhole
  have hcl : closes 0 (restoredTrace e 6 ++ [(e.base + addr 0xe0, i)]) = true := by
    apply closes_append_ret _ rfl
    intro p hp
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
    exact ⟨rfl, rfl⟩
  have hretObs : Observed e u [(u.rip, i)] [⟨false, addr (origin e), 8⟩] := by
    apply Observed.one
    · change [DataAccess.mk false (u.regs.get .rsp) 8] = _
      rw [hsp, haddr]
    · rw [hsp, BitVec.add_comm, BitVec.add_sub_cancel]
      decide
  have hobs := Observed.append hr hpreObs hretObs
  rw [show u.rip = e.base + addr 0xe0 from hu.pc] at hobs
  refine ⟨t, _, hwhole, hcl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, hobs⟩
  · refine ⟨by rw [ht], ?_, ?_, ?_⟩
    · rw [ht]
      change (u.regs.set .rsp _).get .rsp = _
      exact regs_set_same _ _ _
    · intro g hg
      obtain ⟨k, hk, hkg⟩ := savedRegsAll g hg
      rw [ht]
      change (u.regs.set .rsp _).get g = _
      have hn : g ≠ GPR.rsp := by
        rw [← hkg]
        exact (restoreDecoded a.preset ⟨k, hk⟩).2.2.2.2
      rw [regs_set_ne _ _ _ hn.symm, ← hkg, hu.regs k hk]
    · rw [ht]
      exact hu.direction
  · rw [ht]
    change (u.regs.set .rsp _).get .rax = _
    rw [regs_set_ne _ _ _ (by decide), hu.status]
  · rw [ht]
    exact hu.mem
  · rw [ht]
    exact hu.live
  · rw [ht]
    exact hu.fp

def invertFlag : Instr := ⟨.bin .xor .d (.reg .rax) (.imm 1), 3⟩

def loadOutput : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 32 }), 5⟩

def storeOutput : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩

def releaseFrame : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩

def storePlan (e : Env) (a : Args) : Plan :=
  ⟨[(e.base + addr 0xc5, invertFlag), (e.base + addr 0xc8, loadOutput),
    (e.base + addr 0xcd, storeOutput), (e.base + addr 0xd0, clearRax),
    (e.base + addr 0xd2, releaseFrame)],
   [⟨false, addr (outputSlot e), 8⟩, ⟨true, addr a.out, 8⟩]⟩

def exitPlan (e : Env) (a : Args) : Plan :=
  (storePlan e a).append (returnPlan e)

private theorem invertEval (s : Cpu) (h : Live s) (v : Val) (hv : s.regs.get .rax = v)
    (hbit : v = 0 ∨ v = 1) :
    X86.step invertFlag s =
      { s with
        regs := s.regs.set .rax (v ^^^ 1#64)
        flags := Flags.logic .d (v ^^^ 1#64) (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 3 } := by
  have hs : s.stopped = false := by simp [Cpu.stopped, h]
  rcases hbit with rfl | rfl <;>
    simp [invertFlag, step, hs, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc, Size.mask, hv]

private theorem releaseAddresses {e : Env} {m : Memory} {a : Args} (ha : Admit e m a) :
    addr (localBase e) + 72#64 = addr (saveSlot e 5) := by
  have hroom := (originRoom ha).1
  change 128 ≤ origin e at hroom
  have hslot : localBase e + 72 = saveSlot e 5 := by
    unfold localBase saveSlot stackBase
    omega
  exact (BitVec.ofNat_add _ _).symm.trans (congrArg addr hslot)

private theorem stepRelease (s : Cpu) (hl : Live s) (ptr : Val)
    (hptr : s.regs.get .rsp + 72#64 = ptr) :
    X86.step releaseFrame s =
      { s with regs := s.regs.set .rsp ptr, flags := Flags.add .q (s.regs.get .rsp) 72 s.flags,
               rip := s.rip + 4 } := by
  change X86.step ⟨.bin .add .q (.reg .rsp) (.imm 72#64), 4⟩ s = _
  rw [step_add_reg_op .q .rsp false (.imm 72#64) hl rfl]
  simp only [Value.writeView_q, Flags.addResult, getReg_q, Cpu.readOperand, Value.trunc_q,
    Bool.false_eq_true, ite_false, hptr]
  rfl

open Classical in
theorem writeResultAndReturn {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (he : Entry m a) (ha : Admit e m a) (hf : FrameState e m a s)
    (hpc : s.rip = e.base + addr 0xc5)
    (hv : s.regs.get .rax = (if headerZero m a then 1#64 else 0#64)) :
    ∃ t trace, Lantern.Models.X86_64.Run e.fetch s trace t ∧ closes 0 trace = true ∧ trace.length = 12 ∧
      Contract.Returned e t ∧ t.regs.get .rax = 0 ∧
      u64At t.mem.read a.out = flag m a ∧
      (∀ p, ¬stack e p → ¬writable m a p → t.mem.read p = m p) ∧ Live t ∧
      floatingState t = floatingState e.cpu ∧ Follows e s trace (exitPlan e a) := by
  have hflag := flag_eq he
  generalize _hn : flag m a = n at hflag ⊢
  let v : Val := if headerZero m a then 1 else 0
  let out : Val := addr n
  have hb : v = 0 ∨ v = 1 := by unfold v; split <;> simp
  have hx : v ^^^ 1#64 = out := by
    unfold v out
    rw [hflag]
    split <;> rfl
  let s₁ : Cpu := { s with
    regs := s.regs.set .rax out
    flags := Flags.logic .d out (s.oracle.bits s.oracle.cursor) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
    rip := s.rip + 3 }
  let s₂ : Cpu := { s₁ with regs := s₁.regs.set .rcx (addr a.out), rip := s₁.rip + 5 }
  let s₃ : Cpu := { s₂ with mem := s₂.mem.writeSize .q (addr a.out) out, rip := s₂.rip + 3 }
  let s₄ : Cpu := { s₃ with
    regs := s₃.regs.set .rax 0
    flags := Flags.logic .d 0 (s₃.oracle.bits s₃.oracle.cursor) s₃.flags
    oracle := { s₃.oracle with cursor := s₃.oracle.cursor + 1 }
    rip := s₃.rip + 2 }
  let s₅ : Cpu := { s₄ with
    regs := s₄.regs.set .rsp (addr (saveSlot e 5))
    flags := Flags.add .q (s₄.regs.get .rsp) 72 s₄.flags
    rip := s₄.rip + 4 }
  have h₁ : X86.step invertFlag s = s₁ := by
    rw [invertEval s hf.inFrame.live v hv hb, hx]
  have fs₁ : FrameState e m a s₁ := by
    refine ⟨⟨?_, ?_, hf.inFrame.direction, hf.inFrame.live, hf.inFrame.preserved,
      hf.inFrame.loadedCode⟩, hf.output, hf.saved, hf.returnWord, hf.fp⟩
    · change (s.regs.set .rax _).get .rsp = _
      rw [regs_set_ne _ _ _ (by decide), hf.inFrame.sp]
    · change (s.regs.set .rax _).get .rbx = _
      rw [regs_set_ne _ _ _ (by decide), hf.inFrame.header]
  have h₂ : X86.step loadOutput s₁ = s₂ := by
    change X86.step ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 32 }), 5⟩ s₁ = _
    rw [step_mov_reg_mem .q _ _ fs₁.inFrame.live rfl]
    have haddr : s₁.regs.get .rsp + 0 + 32 = addr (outputSlot e) := by
      rw [fs₁.inFrame.sp]
      change addr (localBase e) + 0#64 + 32#64 = _
      rw [BitVec.add_zero]
      exact (BitVec.ofNat_add _ _).symm
    simp only [Value.writeView_q, Ea.addr, Ea.offset, Bool.false_eq_true, ite_false, haddr, fs₁.output]
    rfl
  have fs₂ : FrameState e m a s₂ := by
    refine ⟨⟨?_, ?_, fs₁.inFrame.direction, fs₁.inFrame.live, fs₁.inFrame.preserved,
      fs₁.inFrame.loadedCode⟩, fs₁.output, fs₁.saved, fs₁.returnWord, fs₁.fp⟩
    · change (s₁.regs.set .rcx _).get .rsp = _
      rw [regs_set_ne _ _ _ (by decide), fs₁.inFrame.sp]
    · change (s₁.regs.set .rcx _).get .rbx = _
      rw [regs_set_ne _ _ _ (by decide), fs₁.inFrame.header]
  have h₃ : X86.step storeOutput s₂ = s₃ := by
    change X86.step ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩ s₂ = _
    rw [step_mov_mem_reg .q _ _ fs₂.inFrame.live rfl]
    have hc : s₂.regs.get .rcx = addr a.out := by
      change (s₁.regs.set .rcx _).get .rcx = _
      rw [regs_set_same]
    have hval : s₂.regs.get .rax = out := by
      change ((s.regs.set .rax _).set .rcx _).get .rax = _
      rw [regs_set_ne _ _ _ (by decide), regs_set_same]
    change { s₂ with mem := s₂.mem.writeSize .q _ (s₂.getReg .q .rax), rip := _ } = s₃
    have hz : addr a.out + (0 : Val) + 0 = addr a.out := by bv_omega
    simp only [Ea.addr, Ea.offset, hc, getReg_q, hval, Bool.false_eq_true, ite_false, hz]
    rfl
  have hl₃ : Live s₃ := fs₂.inFrame.live
  have h₄ : X86.step clearRax s₃ = s₄ := stepClearRax s₃ hl₃
  have hl₄ : Live s₄ := hl₃
  have hrsp : s₄.regs.get .rsp = addr (localBase e) := by
    change (s₂.regs.set .rax _).get .rsp = _
    rw [regs_set_ne _ _ _ (by decide), fs₂.inFrame.sp]
  have h₅ : X86.step releaseFrame s₄ = s₅ := by
    exact stepRelease s₄ hl₄ (addr (saveSlot e 5)) ((congrArg (· + 72#64) hrsp).trans (releaseAddresses ha))
  have p₁ : s₁.rip = e.base + addr 0xc8 := by change s.rip + 3 = _; rw [hpc]; bv_omega
  have p₂ : s₂.rip = e.base + addr 0xcd := by change s₁.rip + 5 = _; rw [p₁]; bv_omega
  have p₃ : s₃.rip = e.base + addr 0xd0 := by change s₂.rip + 3 = _; rw [p₂]; bv_omega
  have p₄ : s₄.rip = e.base + addr 0xd2 := by change s₃.rip + 2 = _; rw [p₃]; bv_omega
  have p₅ : s₅.rip = e.base + addr 0xd6 := by change s₄.rip + 4 = _; rw [p₄]; bv_omega
  have hout (q : Lantern.Reference.Address) (h : ¬writable m a q) : s₃.mem.read q = s₂.mem.read q := by
    change (s₂.mem.writeSize .q (addr a.out) out).read q = _
    exact writeSize_q_unchanged _ _ _ he.outFits q h
  have hstackout (q : Lantern.Reference.Address) (h : stack e q) : ¬writable m a q :=
    (ha.entry.stackApart _ h).2.2
  have hload : loaded a.preset e.base s₃.mem := by
    have h := fs₂.inFrame.loadedCode
    refine ⟨⟨h.1.1, fun i => ⟨(h.1.2 i).1, ?_⟩⟩, ⟨h.2.1, fun i => ⟨(h.2.2 i).1, ?_⟩⟩⟩
    · have hi : i.val < 225 := by simpa only [linkedSize] using i.isLt
      have hc := wrapperCodeAt ha hi
      rw [hout _ (fun h => ha.entry.dataApart _ h hc)]
      exact (h.1.2 i).2
    · have hi : i.val < 31 := by simpa only [lantern_all_zero.imageSize] using i.isLt
      have hc : (leafBase e.base + addr i.val - leafBase e.base).toNat < 31 := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hi
      rw [hout _ (ha.leafOutside _ hc).2]
      exact (h.2.2 i).2
  have f₀ := runOne ha hf hpc (by cases a.preset <;> decide)
    (by decide : 0xc5 + invertFlag.len ≤ 225) (by decide) h₁
  have f₁ := runOne ha fs₁ p₁ (by cases a.preset <;> decide)
    (by decide : 0xc8 + loadOutput.len ≤ 225) (by decide) h₂
  have f₂ := runOne ha fs₂ p₂ (by cases a.preset <;> decide)
    (by decide : 0xcd + storeOutput.len ≤ 225) (by decide) h₃
  have f₃ : Lantern.Models.X86_64.Run e.fetch s₃ [(e.base + addr 0xd0, clearRax)] s₄ := by
    have hdecode : instrAt a.preset 0xd0 = some clearRax := by cases a.preset <;> decide
    have hfetch := wrapperFetch ha.matching hload p₃ hdecode (by decide) (by decide)
    rw [← p₃]
    exact .step hl₃ hfetch (h₄ ▸ .nil _)
  have f₄ : Lantern.Models.X86_64.Run e.fetch s₄ [(e.base + addr 0xd2, releaseFrame)] s₅ := by
    have hdecode : instrAt a.preset 0xd2 = some releaseFrame := by cases a.preset <;> decide
    have hfetch := wrapperFetch ha.matching (show loaded a.preset e.base s₄.mem from hload) p₄
      hdecode (by decide) (by decide)
    rw [← p₄]
    exact .step hl₄ hfetch (h₅ ▸ .nil _)
  have hs₅ : Restore e m a s₅ 0 s₅ := by
    refine ⟨p₅, ?_, fun k hk => (Nat.not_lt_zero k hk).elim, ?_, ?_, ?_, rfl, hload, hl₄,
      fs₂.inFrame.direction, fs₂.fp⟩
    · change (s₄.regs.set .rsp _).get .rsp = addr (saveSlot e 5) + 0#64
      rw [regs_set_same, BitVec.add_zero]
    · change ((s₂.regs.set .rax _).set .rsp _).get .rax = _
      rw [regs_set_ne _ _ _ (by decide), regs_set_same]
    · intro k hk
      change s₃.mem.readSize .q _ = _
      rw [sameWord (saveSlotFit ha hk) ?_, fs₂.saved _ hk]
      intro j hj
      exact hout _ (hstackout _ (saveSlotInside ha hk (within_addr (saveSlotFit ha hk) hj)))
    · intro k hk
      change s₃.mem.read _ = _
      have hr : Fits (origin e) 8 := (originRoom ha).2
      have hp : stack e (addr (origin e + k)) := by
        apply (stackRange ha _).mpr
        have ho := (originRoom ha).1
        have h := within_addr hr hk
        unfold Within stackBase at *
        omega
      exact (hout _ (hstackout _ hp)).trans (fs₂.returnWord k hk)
  obtain ⟨t, tr, ht, hcl, hlen, habi, hstatus, hm, hl, hfp, hobs⟩ := returnFromFrame ha hs₅
  refine ⟨t, _, (f₀.append (f₁.append (f₂.append (f₃.append f₄)))).append ht, ?_, ?_,
    habi, hstatus, ?_, ?_, hl, hfp, ?_⟩
  · change closes 0 (_ :: _ :: _ :: _ :: _ :: tr) = true
    exact hcl
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [hm]
    change readLE (s₂.mem.writeN (addr a.out) out 8).read a.out 8 = n
    rw [readLE_write8 _ _ _ he.outFits]
    unfold out
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rw [hflag]
    split <;> decide
  · intro p hst ho
    rw [hm]
    exact (hout p ho).trans (fs₂.inFrame.preserved p hst)

  · have o₀ : Observed e s [(e.base + addr 0xc5, invertFlag)] [] :=
      Observed.one rfl (frameHeight ha hf.inFrame.sp)
    have o₁ : Observed e s₁ [(e.base + addr 0xc8, loadOutput)]
        [⟨false, addr (outputSlot e), 8⟩] := by
      apply Observed.one _ (frameHeight ha fs₁.inFrame.sp)
      have haddr : s₁.regs.get .rsp + 32#64 = addr (outputSlot e) := by
        rw [fs₁.inFrame.sp]
        exact (BitVec.ofNat_add _ _).symm
      simp [loadOutput, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, haddr]
    have o₂ : Observed e s₂ [(e.base + addr 0xcd, storeOutput)] [⟨true, addr a.out, 8⟩] := by
      apply Observed.one _ (frameHeight ha fs₂.inFrame.sp)
      have hac : s₂.regs.get .rcx = addr a.out := by
        change (s₁.regs.set .rcx _).get .rcx = _
        rw [regs_set_same]
      simp [storeOutput, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, hac]
    have o₃ : Observed e s₃ [(e.base + addr 0xd0, clearRax)] [] :=
      Observed.one rfl (frameHeight ha (s := s₃) fs₂.inFrame.sp)
    have o₄ : Observed e s₄ [(e.base + addr 0xd2, releaseFrame)] [] :=
      Observed.one rfl (frameHeight ha hrsp)
    have ot := Observed.append f₀ o₀ (Observed.append f₁ o₁
      (Observed.append f₂ o₂ (Observed.append f₃ o₃ o₄)))
    have hplan : Follows e s (storePlan e a).trace (storePlan e a) := by
      exact ⟨rfl, ot⟩
    exact Follows.append (f₀.append (f₁.append (f₂.append (f₃.append f₄)))) hplan hobs

noncomputable def completePlan (e : Env) (m : Memory) (a : Args) : Plan :=
  (corePlan e m a).append (exitPlan e a)

/-- The linked routine returns zero status and stores the pinned Bellatrix
predicate in the independent output word. -/
theorem execution {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : Admit e m a) :
    ∃ t trace, Lantern.Models.X86_64.Run e.fetch e.cpu trace t ∧
      closes 0 trace = true ∧ trace.length ≤ 3312 ∧ Contract.Returned e t ∧
      spec.result m a (t.regs.get .rax).toNat t.mem.read ∧
      (∀ p, ¬stack e p → ¬writable m a p → t.mem.read p = m p) ∧
      Live t ∧ floatingState t = floatingState e.cpu ∧ Follows e e.cpu trace (completePlan e m a) := by
  obtain ⟨s, pre, hr₁, hn, hp, hv, hs, hc, hob₁⟩ := runCore he ha
  obtain ⟨t, tail, hr₂, ht, hl, habi, hstatus, hout, hframe, hlive, hfp, hob₂⟩ :=
    writeResultAndReturn he ha hs hp hv
  have hbool : flag m a < 2 ^ 64 := by
    rw [flag_eq he]
    split <;> decide
  refine ⟨t, pre ++ tail, hr₁.append hr₂, hc _ ht, ?_, habi, ?_, hframe, hlive, hfp, Follows.append hr₁ hob₁ hob₂⟩
  · rw [List.length_append, hl]
    omega
  · exact ⟨by rw [hstatus]; rfl, hbool, hout⟩

end Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

import LanternProofs.X86_64.lantern_is_merge_transition_complete.Prologue

/-! Follow the scalar loads and public header branches between the four scans. -/
namespace Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem FrameState.carry {e : Env} {m : Memory} {a : Args} {s t : Cpu}
    (h : FrameState e m a s) (sp : t.regs.get .rsp = s.regs.get .rsp)
    (rbx : t.regs.get .rbx = s.regs.get .rbx) (df : t.flags.df = s.flags.df)
    (live : t.ms = s.ms) (mem : t.mem = s.mem)
    (fp : floatingState t = floatingState s) : FrameState e m a t :=
  ⟨⟨sp.trans h.inFrame.sp, rbx.trans h.inFrame.header,
    df.trans h.inFrame.direction, live.trans h.inFrame.live,
    mem.symm ▸ h.inFrame.preserved, mem.symm ▸ h.inFrame.loadedCode⟩,
    mem.symm ▸ h.output, mem.symm ▸ h.saved, mem.symm ▸ h.returnWord, fp.trans h.fp⟩

theorem runOne {e : Env} {m : Memory} {a : Args} {s t : Cpu} {off : Nat} {i : Instr}
    (ha : Admit e m a) (hs : FrameState e m a s)
    (hpc : s.rip = e.base + addr off) (hin : instrAt a.preset off = some i)
    (hi : off + i.len ≤ 225) (ho : off < 225) (he : X86.step i s = t) :
    Lantern.Models.X86_64.Run e.fetch s [(e.base + addr off, i)] t := by
  have hf := wrapperFetch ha.matching hs.inFrame.loadedCode hpc hin hi ho
  have hr : Lantern.Models.X86_64.Run e.fetch s [(s.rip, i)] t :=
    .step hs.inFrame.live hf (he ▸ .nil _)
  simpa only [hpc] using hr

def iFlagLoad : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 48 }), 5⟩

def loadPlan (e : Env) (sc : Scan) : Plan :=
  ⟨[(e.base + addr (callOffset sc + 5), iFlagLoad)], [⟨false, addr (flagAddr e), 8⟩]⟩

def scanPlan (e : Env) (m : Memory) (a : Args) (sc : Scan) : Plan :=
  (⟨scanTrace e sc, scanAccess e m a sc⟩ : Plan).append (loadPlan e sc)

theorem loadFlag {e : Env} {m : Memory} {a : Args} {s : Cpu} (ha : Admit e m a)
    (hf : FrameState e m a s) (sc : Scan) {flag : Nat}
    (hpc : s.rip = e.base + addr (callOffset sc + 5))
    (hflag : u64At s.mem.read (flagAddr e) = flag) :
    ∃ t, Lantern.Models.X86_64.Run e.fetch s [(e.base + addr (callOffset sc + 5), iFlagLoad)] t ∧
      t.rip = e.base + addr (callOffset sc + 10) ∧
      t.regs.get .rax = addr flag ∧ FrameState e m a t ∧
      Follows e s [(e.base + addr (callOffset sc + 5), iFlagLoad)] (loadPlan e sc) := by
  let t : Cpu := { s with
    regs := s.regs.set .rax (addr flag)
    rip := s.rip + 5 }
  have haddr : s.regs.get .rsp + 0 + 48 = addr (flagAddr e) := by
    rw [hf.inFrame.sp]
    change addr (localBase e) + 0#64 + 48#64 = _
    rw [BitVec.add_zero]
    exact (BitVec.ofNat_add _ _).symm
  have hfit : Fits (flagAddr e) 8 := (frameAddresses ha).2.2.1 ▸
    slotFits ha (by decide : 56 + 8 ≤ 136)
  have he : X86.step iFlagLoad s = t := by
    change X86.step ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 48 }), 5⟩ s = t
    rw [step_mov_reg_mem .q _ _ hf.inFrame.live rfl]
    simp only [Value.writeView_q, Ea.addr, Ea.offset, Bool.false_eq_true, ite_false, BitVec.add_zero, haddr]
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) hfit, hflag]
    rfl
  refine ⟨t, runOne ha hf hpc (by cases a.preset <;> cases sc <;> decide)
    (by cases sc <;> decide) (by cases sc <;> decide) he, ?_, ?_, ?_, ?_⟩
  · change s.rip + 5 = _
    rw [hpc]
    have hsum : BitVec.ofNat 64 (callOffset sc + 5) + 5#64 = addr (callOffset sc + 10) := by
      rw [← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]
    exact (BitVec.add_assoc _ _ _).trans (congrArg (e.base + ·) hsum)
  · change (s.regs.set .rax _).get .rax = _
    rw [regs_set_same]
  · refine hf.carry ?_ ?_ rfl rfl rfl rfl
    · change (s.regs.set .rax _).get .rsp = _
      rw [regs_set_ne _ _ _ (by decide)]
    · change (s.regs.set .rax _).get .rbx = _
      rw [regs_set_ne _ _ _ (by decide)]

  · refine ⟨rfl, Observed.one ?_ (frameHeight ha hf.inFrame.sp)⟩
    have hadd : s.regs.get .rsp + 48#64 = addr (flagAddr e) := by
      rw [hf.inFrame.sp]
      exact (BitVec.ofNat_add _ _).symm
    simp [loadPlan, iFlagLoad, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, hadd]

inductive Gate where
  | packed
  | words
  | shared

def testOffset : Gate → Nat
  | .packed => 0x3e
  | .words => 0x67
  | .shared => 0x9c

def zeroDest : Gate → Nat
  | .packed | .words => 0x9c
  | .shared => 0xc5

def flagTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩

def skipBranch (g : Gate) : Instr :=
  ⟨.jcc .e (addr (zeroDest g - (testOffset g + 5))), 2⟩

def branchPlan (e : Env) (g : Gate) : Plan :=
  ⟨[(e.base + addr (testOffset g), flagTest),
    (e.base + addr (testOffset g + 3), skipBranch g)], []⟩

theorem branchFlag {e : Env} {m : Memory} {a : Args} {s : Cpu} (ha : Admit e m a)
    (hf : FrameState e m a s) (g : Gate) (value : Val)
    (hpc : s.rip = e.base + addr (testOffset g)) (hval : s.regs.get .rax = value) :
    ∃ t trace, Lantern.Models.X86_64.Run e.fetch s trace t ∧ trace.length = 2 ∧
      t.rip = e.base + addr (if value = 0#64 then zeroDest g else testOffset g + 5) ∧
      t.regs.get .rax = value ∧ FrameState e m a t ∧ OpenPrefix trace ∧
      Follows e s trace (branchPlan e g) := by
  let u : Cpu := { s with
    flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
    rip := s.rip + 3 }
  let t : Cpu := { u with rip := e.base + addr (if value = 0#64 then zeroDest g else testOffset g + 5) }
  have he : X86.step flagTest s = u := by
    change X86.step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
    rw [step_test_reg_reg .q .rax .rax hf.inFrame.live]
    simp only [getReg_q, BitVec.and_self, Value.trunc_q, hval]
    rfl
  have hu : FrameState e m a u := hf.carry rfl rfl rfl rfl rfl rfl
  have hup : u.rip = e.base + addr (testOffset g + 3) := by
    change s.rip + 3 = _
    rw [hpc]
    cases g <;> simp [testOffset, zeroDest, addr, BitVec.add_assoc] <;> rfl
  have hnz : Cc.e.eval u.flags = decide (value = 0#64) := by
    simp [u, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero]
    by_cases he : value = 0#64 <;> simp [he, beq_false_of_ne]
  have hdest : u.rip + 2#64 + addr (zeroDest g - (testOffset g + 5)) = e.base + addr (zeroDest g) := by
    rw [hup]
    cases g <;> simp [testOffset, zeroDest, addr, BitVec.add_assoc] <;> rfl
  have hfall : u.rip + 2#64 = e.base + addr (testOffset g + 5) := by
    rw [hup]
    cases g <;> simp [testOffset, zeroDest, addr, BitVec.add_assoc] <;> rfl
  have hcan (h : Cc.e.eval u.flags = true) :
      canonical (u.rip + 2#64 + addr (zeroDest g - (testOffset g + 5))) := by
    rw [hdest]
    exact bytesLoaded_canonical_at hu.inFrame.loadedCode.1 (zeroDest g)
      (by rw [linkedSize]; cases g <;> decide)
  have ht : X86.step (skipBranch g) u = t := by
    change X86.step ⟨.jcc .e (addr (zeroDest g - (testOffset g + 5))), 2⟩ u = _
    rw [step_jcc .e _ hu.inFrame.live hcan, hnz]
    change { u with rip := if decide (value = 0#64) then
      u.rip + 2#64 + addr (zeroDest g - (testOffset g + 5)) else u.rip + 2#64 } = _
    rw [hdest, hfall]
    by_cases hz : value = 0#64 <;> simp [t, hz]
  have r₀ := runOne ha hf hpc (i := flagTest) (by cases a.preset <;> cases g <;> decide)
    (by cases g <;> decide) (by cases g <;> decide) he
  have r₁ := runOne ha hu hup (i := skipBranch g) (by cases a.preset <;> cases g <;> decide)
    (by cases g <;> decide) (by cases g <;> decide) ht
  have ho₀ : Observed e s [(e.base + addr (testOffset g), flagTest)] [] :=
    Observed.one rfl (frameHeight ha hf.inFrame.sp)
  have ho₁ : Observed e u [(e.base + addr (testOffset g + 3), skipBranch g)] [] :=
    Observed.one rfl (frameHeight ha hu.inFrame.sp)
  exact ⟨t, _, r₀.append r₁, rfl, rfl, hval, hu.carry rfl rfl rfl rfl rfl rfl,
    fun _ ht => ht, rfl, Observed.append r₀ ho₀ ho₁⟩

def clearRax : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def cmpExtra : Instr :=
  ⟨.bin .cmp .q (.mem { base := some .rbx, disp := 0x1c8 }) (.imm 0), 8⟩

def branchExtra : Instr := ⟨.jcc .ne 0x24, 2⟩

def extraPlan (e : Env) (m : Memory) (a : Args) : Plan :=
  ⟨[(e.base + addr 0x6c, clearRax), (e.base + addr 0x6e, cmpExtra),
    (e.base + addr 0x76, branchExtra)], [⟨false, addr (headerBase m a + 0x1c8), 8⟩]⟩

theorem stepClearRax (s : Cpu) (h : Live s) :
    X86.step clearRax s =
      { s with
        regs := s.regs.set .rax 0
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 2 } := by
  change X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  rw [step_xor_reg_reg .d .rax .rax h]
  simp [Value.trunc, Value.writeView]

private theorem stepCmpExtra (s : Cpu) (h : Live s) :
    X86.step cmpExtra s =
      { s with
        flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rbx + 0x1c8#64)) 0 s.flags
        rip := s.rip + 8 } := by
  simp [cmpExtra, step, Cpu.stopped, h, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, getReg_q]

theorem checkExtra {e : Env} {m : Memory} {a : Args} {s : Cpu} (he : Entry m a) (ha : Admit e m a)
    (hf : FrameState e m a s) (hpc : s.rip = e.base + addr 0x6c) :
    ∃ t trace, Lantern.Models.X86_64.Run e.fetch s trace t ∧ trace.length = 3 ∧
      t.rip = e.base + addr (if extraCount m a = 0 then 0x78 else 0x9c) ∧
      t.regs.get .rax = 0#64 ∧ FrameState e m a t ∧ OpenPrefix trace ∧
      Follows e s trace (extraPlan e m a) := by
  let u : Cpu := { s with
    regs := s.regs.set .rax 0
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
    rip := s.rip + 2 }
  let v : Cpu := { u with
    flags := Flags.sub .q (addr (extraCount m a)) 0 u.flags
    rip := u.rip + 8 }
  let t : Cpu := { v with rip := e.base + addr (if extraCount m a = 0 then 0x78 else 0x9c) }
  have hu := stepClearRax s hf.inFrame.live
  have huf : FrameState e m a u := by
    refine hf.carry ?_ ?_ rfl rfl rfl rfl
    · change (s.regs.set .rax _).get .rsp = _
      rw [regs_set_ne _ _ _ (by decide)]
    · change (s.regs.set .rax _).get .rbx = _
      rw [regs_set_ne _ _ _ (by decide)]
  have hvf : FrameState e m a v := huf.carry rfl rfl rfl rfl rfl rfl
  have hufpc : u.rip = e.base + addr 0x6e := by change s.rip + 2 = _; rw [hpc]; bv_omega
  have hvfpc : v.rip = e.base + addr 0x76 := by change u.rip + 8 = _; rw [hufpc]; bv_omega
  have hfit : Fits (headerBase m a + 0x1c8) 8 := he.subHeaderFits (by decide : 0x1c8 + 8 ≤ headerFixed)
  have hread : u.mem.readSize .q (u.regs.get .rbx + 0x1c8#64) = addr (extraCount m a) := by
    rw [huf.inFrame.header, ← show addr 0x1c8 = 0x1c8#64 from rfl]
    unfold addr
    rw [← BitVec.ofNat_add, readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) hfit]
    apply congrArg (BitVec.ofNat 64)
    refine readLECongr _ _ _ _ (fun j hj => huf.inFrame.preserved _ ?_)
    intro hstk
    exact (ha.entry.stackApart _ hstk).2.1 (he.headerReadable (by decide : 0x1c8 + 8 ≤ headerFixed) _
      (within_addr hfit hj))
  have hv : X86.step cmpExtra u = v := by
    rw [stepCmpExtra _ huf.inFrame.live, hread]
  have hsmall : extraCount m a < 2 ^ 64 := by
    exact readLE_bound m (headerBase m a + 0x1c8) 8
  have hz : (addr (extraCount m a) = 0#64) ↔ extraCount m a = 0 := by
    constructor
    · intro hz
      have hh := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall] at hh
      exact hh
    · intro hz
      rw [hz]
  have hcond : Cc.ne.eval v.flags = decide (extraCount m a ≠ 0) := by
    simp [v, Cc.eval, Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero]
    by_cases hz' : extraCount m a = 0
    · rw [hz']
      decide
    · rw [decide_eq_false hz']
      exact beq_false_of_ne (fun h => hz' (hz.mp h))
  have hcan (h : Cc.ne.eval v.flags = true) :
      canonical (v.rip + BitVec.ofNat 64 2 + 0x24) := by
    rw [hvfpc, show e.base + addr 0x76 + BitVec.ofNat 64 2 + 0x24 = e.base + addr 0x9c by bv_omega]
    exact bytesLoaded_canonical_at hvf.inFrame.loadedCode.1 0x9c (by rw [linkedSize]; decide)
  have ht : X86.step branchExtra v = t := by
    change X86.step ⟨.jcc .ne 0x24, 2⟩ v = _
    rw [step_jcc .ne _ hvf.inFrame.live hcan, hcond]
    by_cases hz : extraCount m a = 0
    · simp [hz, t, hvfpc, addr, BitVec.add_assoc]
    · simp [hz, t, hvfpc, addr, BitVec.add_assoc]
  have first := runOne ha hf hpc (by cases a.preset <;> decide)
    (by decide : 0x6c + clearRax.len ≤ 225) (by decide) hu
  have second := runOne ha huf hufpc (by cases a.preset <;> decide)
    (by decide : 0x6e + cmpExtra.len ≤ 225) (by decide) hv
  have third := runOne ha hvf hvfpc (by cases a.preset <;> decide)
    (by decide : 0x76 + branchExtra.len ≤ 225) (by decide) ht
  have ho₀ : Observed e s [(e.base + addr 0x6c, clearRax)] [] :=
    Observed.one rfl (frameHeight ha hf.inFrame.sp)
  have ho₁ : Observed e u [(e.base + addr 0x6e, cmpExtra)] [⟨false, addr (headerBase m a + 0x1c8), 8⟩] := by
    apply Observed.one _ (frameHeight ha huf.inFrame.sp)
    have hadd : u.regs.get .rbx + 0x1c8#64 = addr (headerBase m a + 0x1c8) := by
      rw [huf.inFrame.header]
      exact (BitVec.ofNat_add _ _).symm
    simp [cmpExtra, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, hadd]
  have ho₂ : Observed e v [(e.base + addr 0x76, branchExtra)] [] :=
    Observed.one rfl (frameHeight ha hvf.inFrame.sp)
  refine ⟨t, _, (first.append second).append third, rfl, rfl, ?_, hvf.carry rfl rfl rfl rfl rfl rfl,
    fun _ h => h, rfl, ?_⟩
  · change (s.regs.set .rax _).get .rax = _
    rw [regs_set_same]
    rfl
  · simpa only [extraPlan, List.nil_append, List.append_nil] using
      Observed.append (first.append second) (Observed.append first ho₀ ho₁) ho₂

open Classical in
theorem scanValue {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (he : Entry m a) (ha : Admit e m a) (hf : FrameState e m a s) (sc : Scan)
    (hpc : s.rip = e.base + addr (startOffset sc)) :
    ∃ t trace, Lantern.Models.X86_64.Run e.fetch s trace t ∧ trace.length ≤ 6 * sc.length + 15 ∧
      t.rip = e.base + addr (callOffset sc + 10) ∧
      t.regs.get .rax = (if sc.zero m a then 1#64 else 0#64) ∧ FrameState e m a t ∧ OpenPrefix trace ∧
      Follows e s trace (scanPlan e m a sc) := by
  obtain ⟨u, tr, hr, hp, hv, hu, hn, hc, hplan, hobs⟩ := scannedFrame he ha hf sc hpc
  obtain ⟨f, hw, hpc, hval, hf, hlplan⟩ := loadFlag ha hu sc hp hv
  refine ⟨f, _, hr.append hw, ?_, hpc, ?_, hf, hc.append (fun _ h => h), Follows.append hr ⟨hplan, hobs⟩ hlplan⟩
  · rw [List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  · rw [hval]
    split <;> rfl

private theorem headerZeroIff (m : Memory) (a : Args) :
    headerZero m a ↔ Scan.packed.zero m a ∧ Scan.words.zero m a ∧ extraCount m a = 0 ∧
      Scan.feeAndHash.zero m a ∧ Scan.transactions.zero m a := Iff.rfl

open Classical in
private theorem skipTail {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : Admit e m a) (hf : FrameState e m a s)
    (hpc : s.rip = e.base + addr 0x9c) (hz : s.regs.get .rax = 0#64) :
    ∃ t tr, Lantern.Models.X86_64.Run e.fetch s tr t ∧ tr.length = 2 ∧
      t.rip = e.base + addr 0xc5 ∧ t.regs.get .rax = 0#64 ∧ FrameState e m a t ∧ OpenPrefix tr ∧
      Follows e s tr (branchPlan e .shared) := by
  obtain ⟨t, tr, hr, hl, hpc, hv, hf, hc, ho⟩ := branchFlag ha hf .shared 0 hpc hz
  exact ⟨t, tr, hr, hl, by simpa [zeroDest] using hpc, hv, hf, hc, ho⟩

open Classical in
noncomputable def feePlan (e : Env) (m : Memory) (a : Args) : Plan :=
  let before := (scanPlan e m a .feeAndHash).append (branchPlan e .shared)
  if Scan.feeAndHash.zero m a then before.append (scanPlan e m a .transactions) else before

open Classical in
noncomputable def corePlan (e : Env) (m : Memory) (a : Args) : Plan :=
  let packed := ((⟨entryTrace e a.preset, entryAccess e a⟩ : Plan).append
    (scanPlan e m a .packed)).append (branchPlan e .packed)
  if Scan.packed.zero m a then
    let words := (packed.append (scanPlan e m a .words)).append (branchPlan e .words)
    if Scan.words.zero m a then
      let extra := words.append (extraPlan e m a)
      if extraCount m a = 0 then extra.append (feePlan e m a) else extra.append (branchPlan e .shared)
    else words.append (branchPlan e .shared)
  else packed.append (branchPlan e .shared)

open Classical in
private theorem scansFromFee {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (he : Entry m a) (ha : Admit e m a) (hf : FrameState e m a s)
    (hpc : s.rip = e.base + addr (startOffset .feeAndHash)) :
    ∃ t tr, Lantern.Models.X86_64.Run e.fetch s tr t ∧ tr.length ≤ 608 ∧
      t.rip = e.base + addr 0xc5 ∧
      t.regs.get .rax = (if Scan.feeAndHash.zero m a ∧ Scan.transactions.zero m a then 1#64 else 0#64) ∧
      FrameState e m a t ∧ OpenPrefix tr ∧ Follows e s tr (feePlan e m a) := by
  obtain ⟨u, tr, hrun, hlen, hupc, hv, huf, hc, hobs⟩ := scanValue he ha hf .feeAndHash hpc
  by_cases hz : Scan.feeAndHash.zero m a
  · rw [ite_eq_left hz] at hv
    obtain ⟨v, br, hbr, hbLen, hbpc, _, hf, hb, hob⟩ := branchFlag ha huf .shared 1 hupc hv
    have hnext : v.rip = e.base + addr (startOffset .transactions) := by
      simpa [testOffset, startOffset] using hbpc
    obtain ⟨f, tx, ht, hl, hpc, hv, hf, htcl, hot⟩ := scanValue he ha hf .transactions hnext
    refine ⟨f, _, (hrun.append hbr).append ht, ?_, hpc, ?_, hf, (hc.append hb).append htcl, ?_⟩
    rotate_right
    · simpa only [feePlan, hz, ite_true] using
        Follows.append (hrun.append hbr) (Follows.append hrun hobs hob) hot
    · simp only [List.length_append, Scan.length] at *
      omega
    · simpa [hz] using hv
  · rw [ite_eq_right hz] at hv
    obtain ⟨t, sk, ht, hlen', hp, hv, hf, htcl, hot⟩ := skipTail ha huf hupc hv
    refine ⟨t, _, hrun.append ht, ?_, hp, ?_, hf, hc.append htcl, ?_⟩
    rotate_right
    · simpa only [feePlan, hz, ite_false] using Follows.append hrun hobs hot
    · simp only [List.length_append, Scan.length] at *
      omega
    · simpa [hz] using hv

open Classical in
theorem runCore {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : Admit e m a) :
    ∃ t trace, Lantern.Models.X86_64.Run e.fetch e.cpu trace t ∧ trace.length ≤ 3300 ∧
      t.rip = e.base + addr 0xc5 ∧
      t.regs.get .rax = (if headerZero m a then 1#64 else 0#64) ∧ FrameState e m a t ∧ OpenPrefix trace ∧
      Follows e e.cpu trace (corePlan e m a) := by
  obtain ⟨s, xs, hstart, hslen, hframe, hlen, hsc, hsplan, hsobs⟩ := establishFrame he ha
  obtain ⟨u, up, hu, hul, hup, huv, huf, huc, huobs⟩ := scanValue he ha hframe .packed hslen
  have htrace := hstart.append hu
  have hentryObs : Follows e e.cpu xs ⟨entryTrace e a.preset, entryAccess e a⟩ := ⟨hsplan, hsobs⟩
  have hobs := Follows.append hstart hentryObs huobs
  have hcl := hsc.append huc
  by_cases hpack : Scan.packed.zero m a
  · rw [ite_eq_left hpack] at huv
    obtain ⟨p, tp, hrp, hlp, hpp, _, hpf, hpc, hpobs⟩ := branchFlag ha huf .packed 1 hup huv
    have hnext : p.rip = e.base + addr (startOffset .words) := by
      simpa [testOffset, startOffset] using hpp
    obtain ⟨w, tw, hrw, hlw, hwp, hwv, hwf, hwc, hwobs⟩ := scanValue he ha hpf .words hnext
    have hobs := Follows.append (htrace.append hrp) (Follows.append htrace hobs hpobs) hwobs
    have htrace := (htrace.append hrp).append hrw
    have hcl := (hcl.append hpc).append hwc
    by_cases hwords : Scan.words.zero m a
    · rw [ite_eq_left hwords] at hwv
      obtain ⟨c, tc, hrc, hlc, hcp, _, hcf, hcc, hcobs⟩ := branchFlag ha hwf .words 1 hwp hwv
      have hcpc : c.rip = e.base + addr 0x6c := by simpa [testOffset] using hcp
      obtain ⟨x, tx, hrx, hlx, hxp, hxv, hxf, hxc, hxobs⟩ := checkExtra he ha hcf hcpc
      have hobs := Follows.append (htrace.append hrc) (Follows.append htrace hobs hcobs) hxobs
      have htrace := (htrace.append hrc).append hrx
      have hcl := (hcl.append hcc).append hxc
      by_cases hex : extraCount m a = 0
      · have hfee : x.rip = e.base + addr (startOffset .feeAndHash) := by simpa [hex, startOffset] using hxp
        obtain ⟨f, tf, hf, hlf, hfp, hfv, hff, hfc, hfobs⟩ := scansFromFee he ha hxf hfee
        refine ⟨f, _, htrace.append hf, ?_, hfp, ?_, hff, hcl.append hfc, ?_⟩
        rotate_right
        · simpa only [corePlan, hpack, hwords, hex, ite_true, ite_false] using Follows.append htrace hobs hfobs
        · simp only [List.length_append, Scan.length] at *
          omega
        · simpa [headerZeroIff, hpack, hwords, hex] using hfv
      · obtain ⟨f, tl, hf, hlf, hfp, hfv, hff, hfc, hfobs⟩ := skipTail ha hxf (by simpa [hex] using hxp) hxv
        refine ⟨f, _, htrace.append hf, ?_, hfp, ?_, hff, hcl.append hfc, ?_⟩
        rotate_right
        · simpa only [corePlan, hpack, hwords, hex, ite_true, ite_false] using Follows.append htrace hobs hfobs
        · simp only [List.length_append, Scan.length] at *
          omega
        · simpa [headerZeroIff, hex] using hfv
    · rw [ite_eq_right hwords] at hwv
      obtain ⟨c, tc, hrc, hlc, hcp, hcv, hcf, hcc, hcobs⟩ := branchFlag ha hwf .words 0 hwp hwv
      obtain ⟨f, tl, hf, hlf, hfp, hfv, hff, hfc, hfobs⟩ :=
        skipTail ha hcf (by simpa [zeroDest] using hcp) hcv
      refine ⟨f, _, (htrace.append hrc).append hf, ?_, hfp, ?_, hff, (hcl.append hcc).append hfc, ?_⟩
      rotate_right
      · simpa only [corePlan, hpack, hwords, ite_true, ite_false] using
          Follows.append (htrace.append hrc) (Follows.append htrace hobs hcobs) hfobs
      · simp only [List.length_append, Scan.length] at *
        omega
      · simpa [headerZeroIff, hwords] using hfv
  · rw [ite_eq_right hpack] at huv
    obtain ⟨p, tp, hrp, hlp, hpp, hpv, hpf, hpc, hpobs⟩ := branchFlag ha huf .packed 0 hup huv
    obtain ⟨f, tl, hf, hlf, hfp, hfv, hff, hfc, hfobs⟩ :=
      skipTail ha hpf (by simpa [zeroDest] using hpp) hpv
    refine ⟨f, _, (htrace.append hrp).append hf, ?_, hfp, ?_, hff, (hcl.append hpc).append hfc, ?_⟩
    rotate_right
    · simpa only [corePlan, hpack, ite_false] using
        Follows.append (htrace.append hrp) (Follows.append htrace hobs hpobs) hfobs
    · simp only [List.length_append, Scan.length] at *
      omega
    · simpa [headerZeroIff, hpack] using hfv

end Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

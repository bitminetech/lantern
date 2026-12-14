import LanternProofs.X86_64.lantern_is_merge_transition_complete.Observations

/-! The actual shared call setup fragments of the four Bellatrix scans. -/
namespace Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false

def startOffset : Scan → Nat
  | .packed => 0x1d
  | .words => 0x43
  | .feeAndHash => 0x78
  | .transactions => 0xa1

def leaSize : Scan → Nat
  | .packed => 4
  | _ => 7

def callOffset (sc : Scan) : Nat := startOffset sc + leaSize sc + 19

def leaHeader (sc : Scan) : Instr :=
  ⟨.lea .q .rdi { base := some .rbx, disp := addr sc.offset }, leaSize sc⟩

def storeLen (sc : Scan) : Instr :=
  ⟨.mov .q (.mem { base := some .rsp, disp := 40 }) (.imm (addr sc.length)), 9⟩

def leaLen : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 40 }, 5⟩
def leaFlag : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 48 }, 5⟩

theorem scanCallSite (sc : Scan) : callOffset sc ∈ callSites := by cases sc <;> decide

private theorem leaHeaderDecoded (p : Preset) (sc : Scan) :
    instrAt p (startOffset sc) = some (leaHeader sc) := by
  cases p <;> cases sc <;> decide

private theorem storeLenDecoded (p : Preset) (sc : Scan) :
    instrAt p (startOffset sc + leaSize sc) = some (storeLen sc) := by
  cases p <;> cases sc <;> decide

private theorem leaLenDecoded (p : Preset) (sc : Scan) :
    instrAt p (startOffset sc + leaSize sc + 9) = some leaLen := by
  cases p <;> cases sc <;> decide

private theorem leaFlagDecoded (p : Preset) (sc : Scan) :
    instrAt p (startOffset sc + leaSize sc + 14) = some leaFlag := by
  cases p <;> cases sc <;> decide

structure InFrame (e : Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  sp : s.regs.get .rsp = addr (localBase e)
  header : s.regs.get .rbx = addr (headerBase m a)
  direction : s.flags.df = false
  live : Live s
  preserved : ∀ p, ¬stack e p → s.mem.read p = m p
  loadedCode : loaded a.preset e.base s.mem

private theorem allFrameCodes {e : Env} {m : Memory} {a : Args} (ha : Admit e m a)
    {s : Cpu} {k val : Nat} (hload : loaded a.preset e.base s.mem)
    (hk : k + 8 ≤ 136) :
    loaded a.preset e.base (s.mem.writeSize .q (addr (stackBase e + k)) (addr val)) := by
  have hf := slotFits ha hk
  have hdisj (p : Lantern.Reference.Address) (hs : Within (stackBase e + k) 8 p) : stack e p :=
    slotInside ha hk p hs
  refine ⟨⟨hload.1.1, fun i => ⟨(hload.1.2 i).1, ?_⟩⟩,
    ⟨hload.2.1, fun i => ⟨(hload.2.2 i).1, ?_⟩⟩⟩
  · have hi : i.val < 225 := by simpa only [linkedSize] using i.isLt
    have hc := wrapperCodeAt ha hi
    rw [writeSize_q_unchanged _ _ _ hf _ (fun hs => (ha.entry.stackApart _ (hdisj _ hs)).1 hc)]
    exact (hload.1.2 i).2
  · let base := leafBase e.base
    have hi : i.val < 31 := by simpa only [lantern_all_zero.imageSize] using i.isLt
    have hCode : (base + addr i.val - base).toNat < 31 := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      exact hi
    have h := (ha.leafOutside _ hCode).1
    rw [writeSize_q_unchanged _ _ _ hf _ (fun hs => h (hdisj _ hs))]
    exact (hload.2.2 i).2

private theorem evalLea (s : Cpu) (d : Nat) (h : Live s)
    {g r : GPR} {len : Nat} :
    X86.step ⟨.lea .q g { base := some r, disp := addr d }, len⟩ s =
      { s with regs := s.regs.set g (s.regs.get r + addr d), rip := s.rip + addr len } := by
  rw [step_lea _ _ _ h rfl]
  simp [Ea.offset, Value.writeView, Value.trunc]

private theorem evalStoreLen (s : Cpu) (sc : Scan) (h : Live s) :
    X86.step (storeLen sc) s =
      { s with
        rip := s.rip + 9
        mem := s.mem.writeN (s.regs.get .rsp + 40) (addr sc.length) 8 } := by
  change X86.step ⟨.mov .q (.mem { base := some .rsp, disp := 40 }) (.imm (addr sc.length)), 9⟩ s = _
  simp [X86.step, Cpu.stopped, Live] at h ⊢
  simp [h, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip,
    Ea.addr, Ea.offset, Cpu.writeMem, Mem.writeSize, Value.trunc, Size.bytes,
    show Size.q.mask = BitVec.allOnes 64 from rfl]
  have hmask : addr sc.length &&& BitVec.allOnes 64 = addr sc.length := by cases sc <;> decide
  exact congrArg (fun v => s.mem.writeN (s.regs.get .rsp + 40) v 8) hmask

private theorem nextPc (base : Val) (n k : Nat) :
    base + addr n + addr k = base + addr (n + k) := by
  rw [BitVec.add_assoc]
  congr 1
  exact (BitVec.ofNat_add _ _).symm

/-- Retire the LEA/MOV/LEA/LEA setup bytes. This derives each callee argument and
the initialized stack length word, with the word and result slots independent. -/
def stageTrace (e : Env) (sc : Scan) : Trace :=
  [(e.base + addr (startOffset sc), leaHeader sc),
   (e.base + addr (startOffset sc + leaSize sc), storeLen sc),
   (e.base + addr (startOffset sc + leaSize sc + 9), leaLen),
   (e.base + addr (startOffset sc + leaSize sc + 14), leaFlag)]

def scanTrace (e : Env) (sc : Scan) : Trace :=
  stageTrace e sc ++ (e.base + addr (callOffset sc), ⟨.call (.rel (callDisp (callOffset sc))), 5⟩) ::
    lantern_all_zero.linkedTrace (leafBase e.base) sc.length

def scanAccess (e : Env) (m : Memory) (a : Args) (sc : Scan) : List DataAccess :=
  [⟨true, addr (lenAddr e), 8⟩, ⟨true, addr (stackBase e), 8⟩] ++
    lantern_all_zero.linkedAccesses (addr (stackBase e)) (callArgs e m a sc) sc.length

theorem stageScan {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : Admit e m a) (hf : InFrame e m a s) (sc : Scan)
    (hs : s.rip = e.base + addr (startOffset sc)) :
    ∃ t trace,
      Lantern.Models.X86_64.Run e.fetch s trace t ∧
      trace = stageTrace e sc ∧
      t.rip = e.base + addr (callOffset sc) ∧ Prepared e m a sc t ∧
      t.regs.get .rbx = s.regs.get .rbx ∧
      t.mem = s.mem.writeSize .q (addr (lenAddr e)) (addr sc.length) ∧
      lantern_all_zero.floatingState t = lantern_all_zero.floatingState s ∧
      Observed e s trace [⟨true, addr (lenAddr e), 8⟩] := by
  let b := e.base
  let o := startOffset sc
  let l := leaSize sc
  let s₁ : Cpu := { s with
    regs := s.regs.set .rdi (s.regs.get .rbx + addr sc.offset)
    rip := s.rip + addr l }
  let s₂ : Cpu := { s₁ with
    rip := s₁.rip + 9
    mem := s₁.mem.writeN (s₁.regs.get .rsp + 40) (addr sc.length) 8 }
  let s₃ : Cpu := { s₂ with regs := s₂.regs.set .rsi (s₂.regs.get .rsp + 40), rip := s₂.rip + 5 }
  let t : Cpu := { s₃ with regs := s₃.regs.set .rdx (s₃.regs.get .rsp + 48), rip := s₃.rip + 5 }
  have h₁ : X86.step (leaHeader sc) s = s₁ := evalLea s sc.offset hf.live
  have h₂ : X86.step (storeLen sc) s₁ = s₂ := evalStoreLen s₁ sc hf.live
  have h₃ : X86.step leaLen s₂ = s₃ := evalLea s₂ 40 hf.live
  have h₄ : X86.step leaFlag s₃ = t := evalLea s₃ 48 hf.live
  have p₁ : s₁.rip = b + addr (o + l) := by change s.rip + addr l = _; rw [hs, nextPc]
  have p₂ : s₂.rip = b + addr (o + l + 9) := by change s₁.rip + addr 9 = _; rw [p₁, nextPc]
  have p₃ : s₃.rip = b + addr (o + l + 14) := by change s₂.rip + addr 5 = _; rw [p₂, nextPc]
  have p₄ : t.rip = b + addr (callOffset sc) := by
    change s₃.rip + addr 5 = _
    rw [p₃, nextPc]
    rfl
  have hs₁ : s₁.regs.get .rsp = addr (localBase e) := by
    change (s.regs.set .rdi _).get .rsp = _
    rw [regs_set_ne _ _ _ (by decide), hf.sp]
  have hs₂ : s₂.regs.get .rsp = addr (localBase e) := hs₁
  have hs₃ : s₃.regs.get .rsp = addr (localBase e) := by
    change (s₂.regs.set .rsi _).get .rsp = _
    rw [regs_set_ne _ _ _ (by decide), hs₂]
  have hts : t.regs.get .rsp = addr (localBase e) := by
    change (s₃.regs.set .rdx _).get .rsp = _
    rw [regs_set_ne _ _ _ (by decide), hs₃]
  have hmem : t.mem = s.mem.writeN (addr (lenAddr e)) (addr sc.length) 8 := by
    change s.mem.writeN (s₁.regs.get .rsp + 40) (addr sc.length) 8 = _
    rw [hs₁]
    congr 1
    exact (BitVec.ofNat_add _ _).symm
  have hab := (frameAddresses ha).2.1
  have hl₂ : loaded a.preset e.base s₂.mem := by
    change loaded a.preset e.base t.mem
    rw [hmem, hab]
    exact allFrameCodes ha hf.loadedCode (by decide)
  have hl₁ : loaded a.preset e.base s₁.mem := hf.loadedCode
  have hl₃ : loaded a.preset e.base s₃.mem := hl₂
  have hf₀ : e.fetch s = some (leaHeader sc) :=
    wrapperFetch ha.matching hf.loadedCode hs (leaHeaderDecoded a.preset sc)
      (by cases sc <;> decide) (by cases sc <;> decide)
  have hf₁ : e.fetch s₁ = some (storeLen sc) :=
    wrapperFetch ha.matching hl₁ p₁ (storeLenDecoded a.preset sc)
      (by cases sc <;> decide) (by cases sc <;> decide)
  have hf₂ : e.fetch s₂ = some leaLen :=
    wrapperFetch ha.matching hl₂ p₂ (leaLenDecoded a.preset sc)
      (by cases sc <;> decide) (by cases sc <;> decide)
  have hf₃ : e.fetch s₃ = some leaFlag :=
    wrapperFetch ha.matching hl₃ p₃ (leaFlagDecoded a.preset sc)
      (by cases sc <;> decide) (by cases sc <;> decide)
  refine ⟨t, [(s.rip, leaHeader sc), (s₁.rip, storeLen sc),
    (s₂.rip, leaLen), (s₃.rip, leaFlag)], ?_, by rw [hs, p₁, p₂, p₃]; rfl, p₄, ?_, ?_, hmem, rfl, ?_⟩
  · apply Lantern.Models.X86_64.Run.step hf.live hf₀
    rw [h₁]
    apply Lantern.Models.X86_64.Run.step (show Live s₁ from hf.live) hf₁
    rw [h₂]
    apply Lantern.Models.X86_64.Run.step (show Live s₂ from hf.live) hf₂
    rw [h₃]
    apply Lantern.Models.X86_64.Run.step (show Live s₃ from hf.live) hf₃
    rw [h₄]
    exact .nil _
  · refine ⟨hts, ?_, ?_, ?_, ?_, hf.direction, hf.live, ?_, hl₂⟩
    · change (((s.regs.set .rdi _).set .rsi _).set .rdx _).get .rdi = _
      rw [regs_set_ne _ _ _ (by decide), regs_set_ne _ _ _ (by decide), regs_set_same, hf.header]
      exact (BitVec.ofNat_add _ _).symm
    · change ((s₂.regs.set .rsi _).set .rdx _).get .rsi = _
      rw [regs_set_ne _ _ _ (by decide), regs_set_same, hs₂]
      exact (BitVec.ofNat_add _ _).symm
    · change (s₃.regs.set .rdx _).get .rdx = _
      rw [regs_set_same, hs₃]
      exact (BitVec.ofNat_add _ _).symm
    · have hz : Fits (lenAddr e) 8 := hab ▸ slotFits ha (by decide)
      change readLE t.mem.read (lenAddr e) 8 = _
      rw [hmem, readLE_write8 _ _ _ hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      cases sc <;> decide
    · intro p hout
      rw [hmem, hab]
      change (s.mem.writeSize .q (addr (stackBase e + 48)) (addr sc.length)).read p = m p
      rw [writeSize_q_unchanged _ _ _ (slotFits ha (by decide : 48 + 8 ≤ 136)) p]
      · exact hf.preserved p hout
      · exact fun hz => hout (slotInside ha (by decide : 48 + 8 ≤ 136) p hz)
  · change (((s.regs.set .rdi _).set .rsi _).set .rdx _).get .rbx = _
    rw [regs_set_ne _ _ _ (by decide), regs_set_ne _ _ _ (by decide), regs_set_ne _ _ _ (by decide)]

  · have hob : observe s ([leaHeader sc, storeLen sc, leaLen, leaFlag]) =
        [(s, leaHeader sc), (s₁, storeLen sc), (s₂, leaLen), (s₃, leaFlag)] := by
      simp only [observe, h₁, h₂, h₃, h₄]
    change Observed e s _ _
    refine ⟨?_, ?_⟩
    · change accessList (observe s [leaHeader sc, storeLen sc, leaLen, leaFlag]) = _
      rw [hob]
      have hadd : s₁.regs.get .rsp + 40#64 = addr (lenAddr e) := by
        rw [hs₁]
        exact (BitVec.ofNat_add _ _).symm
      simp [accessList, accessOf, dataAccesses, operandAccess, leaHeader, storeLen, leaLen, leaFlag,
        Ea.addr, Ea.offset, Size.bytes, hadd]
    · intro x hx
      change x ∈ observe s [leaHeader sc, storeLen sc, leaLen, leaFlag] at hx
      rw [hob] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact frameHeight ha hf.sp
      · exact frameHeight ha hs₁
      · exact frameHeight ha hs₂
      · exact frameHeight ha hs₃

open Classical in
/-- The entire scan transaction consists of the four actual staging instructions,
the relocated CALL, and the proven leaf procedure up through its real return. -/
theorem runScan {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (he : Entry m a) (ha : Admit e m a) (hf : InFrame e m a s) (sc : Scan)
    (hs : s.rip = e.base + addr (startOffset sc)) :
    ∃ f trace,
      Lantern.Models.X86_64.Run e.fetch s trace f ∧
      f.rip = e.base + addr (callOffset sc + 5) ∧
      f.regs.get .rsp = addr (localBase e) ∧
      f.regs.get .rbx = addr (headerBase m a) ∧
      f.flags.df = false ∧ Live f ∧
      f.regs.get .rax = 0#64 ∧
      u64At f.mem.read (flagAddr e) = (if sc.zero m a then 1 else 0) ∧
      (∀ p, ¬stack e p → f.mem.read p = m p) ∧
      (∀ p, ¬Within (stackBase e) 8 p → ¬Within (lenAddr e) 8 p →
        ¬Within (flagAddr e) 8 p → f.mem.read p = s.mem.read p) ∧
      lantern_all_zero.floatingState f = lantern_all_zero.floatingState s ∧
      trace.length ≤ 6 * sc.length + 14 ∧ OpenPrefix trace ∧ trace = scanTrace e sc ∧
      Observed e s trace (scanAccess e m a sc) := by
  obtain ⟨t, pre, hr₁, hpre, hpc, hp, hrbx, hmem, hfp, hpreObs⟩ := stageScan ha hf sc hs
  have hsite := scanCallSite sc
  have hresume : callOffset sc + 5 < 225 := by cases sc <;> decide
  obtain ⟨f, sub, result, hr₂, hsub, hg, habi, hlive, hproj, hcall, hactual, hraw, hstack⟩ := linkCall ha.matching hsite hp.loadedCode
    hpc hp.live (calledReturnWord ha hp) (callArgs e m a sc) (preparedEntry he ha hp) (preparedAdmit he ha hp hpc hresume)
  have hret := habi.1
  let call : Instr := ⟨.call (.rel (callDisp (callOffset sc))), 5⟩
  refine ⟨f, pre ++ ((t.rip, call) :: sub), hr₁.append hr₂, ?_, ?_, ?_, ?_, hlive, ?_, ?_, ?_, ?_, habi.2.trans hfp, ?_, ?_, ?_, ?_⟩
  · have h : f.rip = (called t e.base).mem.readSize .q ((called t e.base).regs.get .rsp) := hret.1
    rw [h, calledReturnWord ha hp, hpc]
    exact nextPc _ _ 5
  · have h : f.regs.get .rsp = (called t e.base).regs.get .rsp + 8 := hret.2.1
    rw [h, calledRsp ha hp, (frameAddresses ha).1]
    exact (BitVec.ofNat_add _ _).symm
  · have h := hret.2.2.1 .rbx (by simp [sysvCalleeSaved])
    change f.regs.get .rbx = ((t.regs.set .rsp _).get .rbx) at h
    rw [h, regs_set_ne _ _ _ (by decide), hrbx, hf.header]
  · exact hret.2.2.2
  · have hz : result.status = 0 := hg.result.1
    rw [hproj] at hz
    apply BitVec.eq_of_toNat_eq
    exact hz
  · have h := hg.result.2.1.2
    rw [hproj] at h
    change u64At f.mem.read (flagAddr e) =
      AllZero.flag (called t e.base).mem.read (callArgs e m a sc) at h
    exact h.trans (preparedFlag he ha hp)
  · intro p h
    have hnot : ¬AllZero.writable (called t e.base).mem.read (callArgs e m a sc) p := by
      intro hw
      change Within (flagAddr e) 8 p at hw
      rw [(frameAddresses ha).2.2.1] at hw
      exact h (slotInside ha (by decide : 56 + 8 ≤ 136) p hw)
    have heq := hg.result.2.2 p hnot
    rw [hproj] at heq
    exact heq.trans (calledPreserves ha hp p h)
  · intro p hstack hlen hflag
    have hnot : ¬ AllZero.writable (called t e.base).mem.read (callArgs e m a sc) p := hflag
    have hg' := hg.result.2.2 p hnot
    rw [hproj] at hg'
    change f.mem.read p = (called t e.base).mem.read p at hg'
    rw [hg', putCallMem ha hp]
    change (t.mem.writeSize .q (addr (stackBase e)) (t.rip + 5)).read p = _
    have hc := slotFits ha (by decide : 0 + 8 ≤ 136)
    have hfit : Fits (stackBase e) 8 := by simpa only [Nat.add_zero] using hc
    rw [writeSize_q_unchanged _ _ _ hfit _ hstack, hmem]
    have hlenFit : Fits (lenAddr e) 8 := (frameAddresses ha).2.1 ▸ slotFits ha (by decide : 48 + 8 ≤ 136)
    exact writeSize_q_unchanged _ _ _ hlenFit p hlen
  · have hlen := calledLength ha hp
    have hb := hg.steps
    rw [hproj] at hb
    change sub.length ≤ 6 * AllZero.count (called t e.base).mem.read (callArgs e m a sc) + 9 at hb
    change AllZero.count (called t e.base).mem.read (callArgs e m a sc) = sc.length at hlen
    rw [hlen] at hb
    rw [hpre, List.length_append]
    simp only [stageTrace, List.length_cons, List.length_nil]
    omega
  · apply OpenPrefix.append _ (OpenPrefix.call (x := (t.rip, call)) rfl rfl hsub)
    rw [hpre]
    unfold stageTrace
    apply OpenPrefix.flat
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

  · have hn := calledLength ha hp
    change AllZero.count (called t e.base).mem.read (callArgs e m a sc) = sc.length at hn
    rw [hactual, hn, hpre, hpc]
    rfl
  · have hn := calledLength ha hp
    change AllZero.count (called t e.base).mem.read (callArgs e m a sc) = sc.length at hn
    have hsp := calledRsp ha hp
    have hcallStep : X86.step call t = called t e.base := hcall
    have hlist : Observed e t ((t.rip, call) :: sub)
        ([⟨true, addr (stackBase e), 8⟩] ++ lantern_all_zero.linkedAccesses
          (addr (stackBase e)) (callArgs e m a sc) sc.length) := by
      refine ⟨?_, ?_⟩
      · have hcall' : accessOf call t = [⟨true, addr (stackBase e), 8⟩] := by
          change [DataAccess.mk true (t.regs.get .rsp - 8) 8] = _
          exact congrArg (fun p => [DataAccess.mk true p 8]) hsp
        simp only [List.map_cons, observe, hcallStep, accessList, List.flatMap_cons, hcall']
        change [DataAccess.mk true (addr (stackBase e)) 8] ++
          accessList (observe (called t e.base) (sub.map Prod.snd)) = _
        rw [hraw, hn, hsp]
      · intro row hrow
        simp only [List.map_cons, observe, hcallStep, List.mem_cons] at hrow
        rcases hrow with rfl | hrow
        · exact frameHeight ha hp.sp
        · rw [hstack _ hrow, hsp]
          exact leafHeight ha
    have hc := Observed.append hr₁ hpreObs hlist
    simpa only [scanAccess, List.append_assoc, List.cons_append, List.nil_append] using hc

end Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

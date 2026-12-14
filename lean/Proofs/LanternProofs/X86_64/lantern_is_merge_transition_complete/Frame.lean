import LanternProofs.X86_64.lantern_is_merge_transition_complete.Calls

/-! The x86-64 System V frame and real call-site obligations. -/
namespace Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

abbrev LiveEntry (e : Env) (m : Memory) (a : Args) :=
  Admissible (argsList a) (readable m a) (writable m a) e m

structure Admit (e : Env) (m : Memory) (a : Args) : Prop where
  matching : Match a.preset e
  entry : LiveEntry e m a
  leafOutside : ∀ p, (p - leafBase e.base).toNat < 31 →
    ¬ stack e p ∧ ¬ writable m a p

def origin (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat

def stackBase (e : Env) : Nat := origin e - 128

def localBase (e : Env) : Nat := origin e - 120

def lenAddr (e : Env) : Nat := localBase e + 40

def flagAddr (e : Env) : Nat := localBase e + 48

def outputSlot (e : Env) : Nat := localBase e + 32

def callArgs (e : Env) (m : Memory) (a : Args) (s : Scan) : AllZero.Args :=
  ⟨s.base m a, lenAddr e, flagAddr e⟩

theorem originRoom {e : Env} {m : Memory} {a : Args} (h : Admit e m a) :
    128 ≤ origin e ∧ origin e + 8 ≤ 2 ^ 64 := by
  have hfit := h.entry.stackFits
  have hbound := h.matching.bound
  unfold origin
  omega

theorem stackRange {e : Env} {m : Memory} {a : Args} (h : Admit e m a) (p : Lantern.Reference.Address) :
    stack e p ↔ Within (stackBase e) 136 p := by
  obtain ⟨hle, hhi⟩ := originRoom h
  have hbound := h.matching.bound
  unfold stack stackLow
  rw [hbound]
  unfold stackBase origin Within at *
  constructor <;> (intro ht; bv_omega)

theorem slotFits {e : Env} {m : Memory} {a : Args} (h : Admit e m a)
    {off n : Nat} (ho : off + n ≤ 136) : Fits (stackBase e + off) n := by
  obtain ⟨hle, hhi⟩ := originRoom h
  unfold stackBase Fits
  omega

theorem slotInside {e : Env} {m : Memory} {a : Args} (h : Admit e m a)
    {off n : Nat} (ho : off + n ≤ 136) (p : Lantern.Reference.Address) :
    Within (stackBase e + off) n p → stack e p := by
  rw [stackRange h]
  unfold Within
  omega

theorem frameAddresses {e : Env} {m : Memory} {a : Args} (h : Admit e m a) :
    localBase e = stackBase e + 8 ∧ lenAddr e = stackBase e + 48 ∧
    flagAddr e = stackBase e + 56 ∧ outputSlot e = stackBase e + 40 := by
  have hroom := (originRoom h).1
  unfold lenAddr flagAddr outputSlot localBase stackBase
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem lenAlign {e : Env} {m : Memory} {a : Args} (h : Admit e m a) :
    lenAddr e % 8 = 0 ∧ flagAddr e % 8 = 0 := by
  have hal := h.entry.aligned
  have hroom := (originRoom h).1
  unfold lenAddr flagAddr localBase origin at *
  omega

structure Prepared (e : Env) (m : Memory) (a : Args) (sc : Scan) (s : Cpu) : Prop where
  sp : s.regs.get .rsp = addr (localBase e)
  bytes : s.regs.get .rdi = addr (sc.base m a)
  length : s.regs.get .rsi = addr (lenAddr e)
  flag : s.regs.get .rdx = addr (flagAddr e)
  lengthValue : u64At s.mem.read (lenAddr e) = sc.length
  direction : s.flags.df = false
  live : Live s
  preserved : ∀ p, ¬stack e p → s.mem.read p = m p
  loadedCode : loaded a.preset e.base s.mem

theorem putCallMem {e : Env} {m : Memory} {a : Args} {sc : Scan} {s : Cpu}
    (ha : Admit e m a) (hp : Prepared e m a sc s) :
    (called s e.base).mem =
      s.mem.writeN (addr (stackBase e)) (s.rip + 5) 8 := by
  have hs := (frameAddresses ha).1
  change s.mem.writeN (s.regs.get .rsp - 8) (s.rip + 5) 8 = _
  rw [hp.sp, hs, show addr (stackBase e + 8) = addr (stackBase e) + 8 from BitVec.ofNat_add _ _]
  rw [BitVec.add_sub_cancel]

theorem calledRsp {e : Env} {m : Memory} {a : Args} {sc : Scan} {s : Cpu}
    (ha : Admit e m a) (hp : Prepared e m a sc s) :
    (called s e.base).regs.get .rsp = addr (stackBase e) := by
  have hs := (frameAddresses ha).1
  unfold called
  simp only [regs_set_same, hp.sp, hs, BitVec.ofNat_add]
  change addr (stackBase e) + 8 - 8 = _
  rw [BitVec.add_sub_cancel]

private theorem callMemOutside {e : Env} {m : Memory} {a : Args} {sc : Scan} {s : Cpu}
    (ha : Admit e m a) (hp : Prepared e m a sc s) (p : Lantern.Reference.Address)
    (hf : ¬Within (stackBase e) 8 p) :
    (called s e.base).mem.read p = s.mem.read p := by
  rw [putCallMem ha hp]
  have hfit : Fits (stackBase e) 8 := by
    simpa using (slotFits ha (off := 0) (n := 8) (by decide))
  exact writeSize_q_unchanged _ _ _ hfit _ hf

theorem calledPreserves {e : Env} {m : Memory} {a : Args} {sc : Scan} {s : Cpu}
    (ha : Admit e m a) (hp : Prepared e m a sc s) (p : Lantern.Reference.Address)
    (hf : ¬stack e p) :
    (called s e.base).mem.read p = m p := by
  rw [callMemOutside ha hp p (fun h => hf (slotInside ha (off := 0) (n := 8) (by decide) p (by simpa using h)))]
  exact hp.preserved p hf

theorem calledLength {e : Env} {m : Memory} {a : Args} {sc : Scan} {s : Cpu}
    (ha : Admit e m a) (hp : Prepared e m a sc s) :
    u64At (called s e.base).mem.read (lenAddr e) = sc.length := by
  rw [← hp.lengthValue]
  apply AllZero.readLE_agree
  intro i hi
  have haddr := (frameAddresses ha).2.1
  have hw := within_addr (slotFits ha (off := 48) (n := 8) (by decide)) hi
  rw [← haddr] at hw
  exact callMemOutside ha hp _ (fun h => by unfold Within at *; omega)

private theorem calledLeafLoaded {e : Env} {m : Memory} {a : Args} {sc : Scan} {s : Cpu}
    (ha : Admit e m a) (hp : Prepared e m a sc s) :
    bytesLoaded Lantern.Models.X86_64.lantern_all_zero.bytes0 (leafBase e.base)
      (called s e.base).mem := by
  refine ⟨hp.loadedCode.2.1, fun k => ⟨(hp.loadedCode.2.2 k).1, ?_⟩⟩
  let q := leafBase e.base + addr k.val
  have hk : k.val < 31 := by simpa only [lantern_all_zero.imageSize] using k.isLt
  have hq : (q - leafBase e.base).toNat = k.val := by
    unfold q
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hleaf : (q - leafBase e.base).toNat < 31 := by
    rw [hq]
    exact hk
  have hnot := (ha.leafOutside q hleaf).1
  have hw : ¬Within (stackBase e) 8 q :=
    fun hs => hnot (slotInside ha (off := 0) (n := 8) (by decide) q (by simpa using hs))
  change (called s e.base).mem.read q = _
  rw [callMemOutside ha hp q hw]
  exact (hp.loadedCode.2.2 k).2

theorem preparedEntry {e : Env} {m : Memory} {a : Args} {sc : Scan} {s : Cpu}
    (he : Entry m a) (ha : Admit e m a) (hp : Prepared e m a sc s) :
    AllZero.Entry (called s e.base).mem.read (callArgs e m a sc) := by
  let c := callArgs e m a sc
  have hcount : AllZero.count (called s e.base).mem.read c = sc.length := calledLength ha hp
  have hbase : sc.base m a % 8 = 0 := by
    simp [Scan.base, Nat.add_mod, he.headerBaseAligned, sc.aligned]
  have hspan : Fits (sc.base m a) sc.length := he.subHeaderFits sc.fits
  have hlen : Fits c.length 8 := by
    change Fits (lenAddr e) 8
    rw [(frameAddresses ha).2.1]
    exact slotFits ha (by decide)
  have hflag : Fits c.out 8 := by
    change Fits (flagAddr e) 8
    rw [(frameAddresses ha).2.2.1]
    exact slotFits ha (by decide)
  refine ⟨?_, hbase, (lenAlign ha).1, (lenAlign ha).2, ?_, hlen, hflag, .inr ?_, ?_⟩
  · have hlen : 0 < sc.length := by cases sc <;> decide
    change sc.base m a < 2^64
    unfold Fits at hspan
    omega
  · rw [hcount]
    exact hspan
  · rw [hcount]
    have hin : ∀ p, Within (flagAddr e) 8 p → ¬Within (sc.base m a) sc.length p := by
      intro p hf hs
      rw [(frameAddresses ha).2.2.1] at hf
      exact (ha.entry.stackApart p (slotInside ha (by decide : 56 + 8 ≤ 136) p hf)).2.1
        (he.headerReadable sc.fits p hs)
    change Apart (flagAddr e) 8 (sc.base m a) sc.length
    unfold Apart
    apply Classical.byContradiction
    intro hn
    have hlt : max (flagAddr e) (sc.base m a) < 2^64 := by
      have hfl : Fits (flagAddr e) 8 := hflag
      have hlen : 0 < sc.length := by cases sc <;> decide
      unfold Fits at *
      omega
    apply hin (addr (max (flagAddr e) (sc.base m a)))
    all_goals
      unfold Within
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hlen : 0 < sc.length := by cases sc <;> decide
      omega
  · exact .inr (by change lenAddr e + 8 ≤ flagAddr e; unfold lenAddr flagAddr; omega)

theorem wrapperCodeAt {e : Env} {m : Memory} {a : Args} (ha : Admit e m a)
    {k : Nat} (hk : k < 225) : code e (e.base + addr k) := by
  unfold code
  rw [ha.matching.size, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2^64)]
  exact hk

private theorem stackBaseFits {e : Env} {m : Memory} {a : Args} (ha : Admit e m a) :
    Fits (stackBase e) 8 := by
  simpa using (slotFits ha (off := 0) (n := 8) (by decide))

private theorem calledStack {e : Env} {m : Memory} {a : Args} {sc : Scan} {s : Cpu}
    (ha : Admit e m a) (hp : Prepared e m a sc s) (p : Lantern.Reference.Address) :
    stack (leafEnv e s) p ↔ Within (stackBase e) 8 p := by
  have hfit := stackBaseFits ha
  unfold Fits at hfit
  change (p - ((called s e.base).regs.get .rsp + 8 - 8)).toNat < 8 ↔ _
  rw [BitVec.add_sub_cancel, calledRsp ha hp]
  unfold Within
  have hs : (addr (stackBase e)).toNat = stackBase e :=
    Nat.mod_eq_of_lt (by omega)
  constructor <;> (intro ht; bv_omega)

theorem calledReturnWord {e : Env} {m : Memory} {a : Args} {sc : Scan} {s : Cpu}
    (ha : Admit e m a) (hp : Prepared e m a sc s) :
    (called s e.base).mem.readSize .q ((called s e.base).regs.get .rsp) = s.rip + 5 := by
  rw [calledRsp ha hp, putCallMem ha hp]
  have hfit := stackBaseFits ha
  rw [readSize_q_eq_ofNat_u64At _ _ (stackBase e) (fun _ => rfl) hfit]
  change addr (readLE (s.mem.writeN (addr (stackBase e)) (s.rip + 5) 8).read (stackBase e) 8) = _
  rw [readLE_write8 _ _ _ hfit]
  exact BitVec.ofNat_toNat 64 _

theorem preparedAdmit {e : Env} {m : Memory} {a : Args} {sc : Scan} {s : Cpu} {o : Nat}
    (he : Entry m a) (ha : Admit e m a) (hp : Prepared e m a sc s)
    (hr : s.rip = e.base + addr o) (hret : o + 5 < 225) :
    Admissible (AllZero.argsList (callArgs e m a sc))
      (AllZero.readable (called s e.base).mem.read (callArgs e m a sc))
      (AllZero.writable (called s e.base).mem.read (callArgs e m a sc))
      (leafEnv e s) (called s e.base).mem.read := by
  let c := callArgs e m a sc
  let mC := (called s e.base).mem.read
  have hcEntry := preparedEntry he ha hp
  have hlen := calledLength ha hp
  have hflagSlot : ∀ p, Within (flagAddr e) 8 p → stack e p := by
    intro p hf
    rw [(frameAddresses ha).2.2.1] at hf
    exact slotInside ha (by decide : 56 + 8 ≤ 136) p hf
  have hlenSlot : ∀ p, Within (lenAddr e) 8 p → stack e p := by
    intro p hf
    rw [(frameAddresses ha).2.1] at hf
    exact slotInside ha (by decide : 48 + 8 ≤ 136) p hf
  have hleafSlot : ∀ p, Within (stackBase e) 8 p → stack e p := by
    intro p hf
    exact slotInside ha (off := 0) (n := 8) (by decide) p (by simpa using hf)
  have hfit : stackBase e + 8 ≤ 2^64 := stackBaseFits ha
  have hnsp : ((called s e.base).regs.get .rsp).toNat = stackBase e := by
    rw [calledRsp ha hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine {
    valid := True.intro
    loaded := calledLeafLoaded ha hp
    live := hp.live
    pc := by change leafBase e.base = leafBase e.base + 0; simp
    memory := fun _ => rfl
    argCount := by change 3 ≤ 6; decide
    argFit := ?_
    argValues := ?_
    direction := hp.direction
    aligned := ?_
    stackFits := ?_
    returnCanonical := ?_
    stackApart := ?_
    dataApart := ?_
    codePerm := ha.matching.leafRead
    stackPerm := ?_
    readPerm := ?_
    writePerm := fun p hf => ha.entry.stackPerm p (hflagSlot p hf)
  }
  · intro x hx
    change x ∈ [c.bytes, c.length, c.out] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hh : Fits c.length 8 := hcEntry.lenFits
    have hh' : Fits c.out 8 := hcEntry.outFits
    unfold Fits at hh hh'
    rcases hx with rfl | rfl | rfl
    · exact hcEntry.bytesValid
    · change c.length < 2^64
      omega
    · change c.out < 2^64
      omega
  · intro i hi
    have hlt : i < 3 := hi
    rcases i with _ | _ | _ | i
    · change ((s.regs.set .rsp _).get .rdi) = addr (sc.base m a)
      rw [regs_set_ne _ _ _ (by decide), hp.bytes]
    · change ((s.regs.set .rsp _).get .rsi) = addr (lenAddr e)
      rw [regs_set_ne _ _ _ (by decide), hp.length]
    · change ((s.regs.set .rsp _).get .rdx) = addr (flagAddr e)
      rw [regs_set_ne _ _ _ (by decide), hp.flag]
    · omega
  · change ((called s e.base).regs.get .rsp).toNat % 16 = 8
    rw [hnsp]
    have hroom := (originRoom ha).1
    have hal : origin e % 16 = 8 := ha.entry.aligned
    unfold stackBase
    omega
  · change 8 ≤ ((called s e.base).regs.get .rsp).toNat + 8 ∧
      ((called s e.base).regs.get .rsp).toNat + 8 ≤ 2^64
    rw [hnsp]
    omega
  · change canonical ((called s e.base).mem.readSize .q ((called s e.base).regs.get .rsp)) = true
    rw [calledReturnWord ha hp, hr]
    change canonical (e.base + addr o + addr 5) = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bytesLoaded_canonical_at hp.loadedCode.1 _ (by rwa [linkedSize])
  · intro p hs
    have hin := (calledStack ha hp p).mp hs
    have hst := hleafSlot p hin
    refine ⟨?_, ?_, ?_⟩
    · intro hcode
      exact (ha.leafOutside p hcode).1 hst
    · intro hread
      rcases hread with hlam | hspan
      · change Within (lenAddr e) 8 p at hlam
        have haddr := (frameAddresses ha).2.1
        unfold Within at *
        omega
      · change Within (sc.base m a) (u64At mC (lenAddr e)) p at hspan
        rw [hlen] at hspan
        exact (ha.entry.stackApart p hst).2.1 (he.headerReadable sc.fits p hspan)
    · intro hw
      change Within (flagAddr e) 8 p at hw
      have haddr := (frameAddresses ha).2.2.1
      unfold Within at *
      omega
  · intro p hw hc
    exact (ha.leafOutside p hc).1 (hflagSlot p hw)
  · intro p hs
    exact ha.entry.stackPerm p (hleafSlot p ((calledStack ha hp p).mp hs))
  · intro p hr
    rcases hr with hf | hf
    · exact (ha.entry.stackPerm p (hlenSlot p hf)).1
    · change Within (sc.base m a) (u64At mC (lenAddr e)) p at hf
      rw [hlen] at hf
      exact ha.entry.readPerm p (he.headerReadable sc.fits p hf)

open Classical in
theorem preparedFlag {e : Env} {m : Memory} {a : Args} {sc : Scan} {s : Cpu}
    (he : Entry m a) (ha : Admit e m a) (hp : Prepared e m a sc s) :
    AllZero.flag (called s e.base).mem.read (callArgs e m a sc) =
      if sc.zero m a then 1 else 0 := by
  refine sc.leafFlag m _ a (lenAddr e) (flagAddr e) (calledLength ha hp) (fun i hi => ?_)
  apply calledPreserves ha hp
  intro hs
  exact (ha.entry.stackApart _ hs).2.1
    (he.headerReadable sc.fits _ (within_addr (he.subHeaderFits sc.fits) hi))


end Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

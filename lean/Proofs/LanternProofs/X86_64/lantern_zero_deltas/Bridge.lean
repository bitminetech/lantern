import LanternProofs.X86_64.lantern_zero_deltas.Leaf

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

set_option linter.defProp false in
private def shiftAtCall (e : Env) (m : Memory) (a : Args)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :=
  step_shift_reg_nonzero
    (s := atPC e { checkedSize e m a with mem := lengthMem e m a } 47)
    (len := 4) .shl .q .rdx 3 ha.live (by decide)

theorem callLive (e : Env) (m : Memory) (a : Args) {c : Val}
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    Live (entered e m a c) := by
  dsimp only [entered, callPrep]
  rw [shiftAtCall e m a ha]
  exact ha.live

theorem callDF (e : Env) (m : Memory) (a : Args) {c : Val}
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    (entered e m a c).flags.df = false := by
  dsimp only [entered, callPrep]
  rw [shiftAtCall e m a ha]
  exact ha.direction

theorem stackInLeaf {e : Env} {m : Memory} {a : Args} {c : Val}
    (hm : Match e c) (p : Val) (hp : stack (leafEnv e m a c) p) :
    stack e p ∧ (p - callSP e).toNat < 8 := by
  have hs : (p - callSP e).toNat < 8 := by
    change (p - stackLow (leafEnv e m a c)).toNat < 8 at hp
    have hlow : stackLow (leafEnv e m a c) = callSP e := by
      dsimp only [stackLow, leafEnv, entered, put]
      rw [Regs.get_set_same]
      bv_omega
    rwa [hlow] at hp
  let i := (p - callSP e).toNat
  have hf : callSP e + addr i = p := by
    rw [addr, show i = (p - callSP e).toNat from rfl, BitVec.ofNat_toNat]
    bv_omega
  exact ⟨by rw [← hf]; exact enteredStack hm i hs, hs⟩

theorem leafAdmissible (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent) :
    Lantern.Proofs.X86_64.lantern_zero.machine.admissible (leafEnv e m a c) (leafMem e m a) (leafArgs e a) := by
  have hez := leavesEntry e m a he hm ha hn hcap
  have hcode := (callMemoriesLoaded e m a he hm ha hcap).2.2.2
  obtain ⟨hb1, hb2, hsp, hl⟩ := frameAddresses e m a hm ha
  have hz8 : (callSP e).toNat + 8 ≤ 2 ^ 64 := by rw [hb2]; omega
  have hzBefore : (callSP e).toNat + 8 = (frameSP e).toNat := by rw [hb1, hb2]; omega
  have hword := frameWord e m a hm ha hn
  have hstack (p : Val) (hp : stack (leafEnv e m a c) p) :
      Within (callSP e).toNat 8 p := by
    have ho := (stackInLeaf hm p hp).2
    have hp' : p = callSP e + addr (p - callSP e).toNat := by
      rw [addr, BitVec.ofNat_toNat]; bv_omega
    rw [hp']
    have hword : addr (callSP e).toNat = callSP e := by
      simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h := within_of_add (a := (callSP e).toNat) (n := 8)
      (j := (p - callSP e).toNat) hz8 ho
    rwa [hword] at h
  have hstaged (p : Val) (hp : Zero.readable (leafMem e m a) (leafArgs e a) p) : stack e p := by
    have h : callSP e + addr 8 = frameSP e := by dsimp only [callSP, frameSP, addr]; bv_omega
    apply withinToStack hm (.inr rfl)
    · rw [h, hb1]; omega
    · rw [h]
      exact hp
  have hwrite (p : Val) (hp : Zero.writable (leafMem e m a) (leafArgs e a) p) :
      writable m a p := by
    unfold Zero.writable at hp
    rw [hword] at hp
    exact (stageDstWritable he hcap hp).1
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  refine
    { valid := trivial
      loaded := hcode.2
      live := callLive e m a ha
      pc := by simp [leafEnv, entered]
      memory := fun _ => rfl
      argCount := by change 2 ≤ 6; decide
      argFit := ?_
      argValues := ?_
      direction := callDF e m a ha
      aligned := ?_
      stackFits := ?_
      returnCanonical := ?_
      stackApart := ?_
      dataApart := ?_
      codePerm := fun p hp => ⟨(hm.calleePermissions p hp).1, (hm.calleePermissions p hp).2.1⟩
      stackPerm := fun p hp => ha.stackPerm p (stackInLeaf hm p hp).1
      readPerm := fun p hp => (ha.stackPerm p (hstaged p hp)).1
      writePerm := fun p hp => ha.writePerm p (hwrite p hp) }
  · intro p hp
    simp [Zero.argsList] at hp
    rcases hp with rfl | rfl
    · exact (frameSP e).isLt
    · exact (addr (a.list + 24)).isLt
  · intro i hi
    match i with
    | 0 =>
      change (entered e m a c).regs.get .rdi = addr (frameSP e).toNat
      simp only [entered, callPrep, put, atPC, Regs.get_set_ne _ _ _ _ (by decide : .rsp ≠ .rdi),
        Regs.get_set_ne _ _ _ _ (by decide : .rsi ≠ .rdi), Regs.get_set_same, addr,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    | 1 =>
      change (entered e m a c).regs.get .rsi = addr (addr (a.list + 24)).toNat
      simp only [entered, callPrep, put, atPC, Regs.get_set_ne _ _ _ _ (by decide : .rsp ≠ .rsi),
        Regs.get_set_same, addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    | i + 2 => change i + 2 < 2 at hi; omega
  · change ((entered e m a c).regs.get .rsp).toNat % 16 = 8
    rw [show (entered e m a c).regs.get .rsp = callSP e by simp [entered, Regs.get_set_same], hb2]
    have hh := ha.aligned
    change (sp e).toNat % 16 = 8 at hh
    omega
  · change 8 ≤ ((entered e m a c).regs.get .rsp).toNat + 8 ∧
      ((entered e m a c).regs.get .rsp).toNat + 8 ≤ 2 ^ 64
    simpa [entered, Regs.get_set_same] using hz8
  · change canonical ((enteredMem e m a).readSize .q ((entered e m a c).regs.get .rsp)) = true
    rw [show (entered e m a c).regs.get .rsp = callSP e by simp [entered, Regs.get_set_same],
      returnWord e m a hm ha]
    exact bytesLoaded_canonical_at hcode.1 67 (by rw [imageSize]; decide)
  · intro p hp
    have houter := (stackInLeaf hm p hp).1
    have hrange := hstack p hp
    refine ⟨?_, ?_, fun hw => (ha.stackApart p houter).2.2 (hwrite p hw)⟩
    · intro hz
      exact (hm.calleePermissions p hz).2.2 (ha.stackPerm p houter).2
    · intro hr
      have hr' : Within (frameSP e).toNat 8 p := hr
      unfold Within at hr' hrange
      omega
  · intro p hw hc
    exact (hm.calleePermissions p hc).2.2 (ha.writePerm p (hwrite p hw)).2

theorem callEntryABI (e : Env) (m : Memory) (a : Args) (c : Val)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    (∀ g ∈ sysvCalleeSaved, (entered e m a c).regs.get g = e.cpu.regs.get g) ∧
    Lantern.Proofs.X86_64.lantern_zero.floatState (entered e m a c) =
      Lantern.Proofs.X86_64.lantern_zero.floatState e.cpu := by
  constructor
  · intro g hg
    have hsp : .rsp ≠ g := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hdx : .rdx ≠ g := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hax : .rax ≠ g := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hcx : .rcx ≠ g := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hdi : .rdi ≠ g := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hsi : .rsi ≠ g := by intro h; subst g; simp [sysvCalleeSaved] at hg
    dsimp only [entered, callPrep]
    rw [shiftAtCall e m a ha]
    simp only [put, atPC, checkedSize, checkedCount, countArgs,
      Regs.get_set_ne _ _ _ _ hsp, Regs.get_set_ne _ _ _ _ hdx, Regs.get_set_ne _ _ _ _ hax,
      Regs.get_set_ne _ _ _ _ hcx, Regs.get_set_ne _ _ _ _ hdi, Regs.get_set_ne _ _ _ _ hsi]
  · dsimp only [entered, callPrep]
    rw [shiftAtCall e m a ha]
    rfl

end Lantern.Proofs.X86_64.lantern_zero_deltas

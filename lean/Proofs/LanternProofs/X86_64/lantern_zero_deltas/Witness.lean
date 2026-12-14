import LanternProofs.X86_64.lantern_zero_deltas.Observation

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private abbrev base : Val := 0x1000#64
private abbrev zero : Val := 0x1100#64
private abbrev rsp : Val := 0x10008#64
private abbrev disp : Val := zero - (base + 67)
private abbrev argv (extent : Nat) : Args := ⟨0x20000, 0x30000, extent⟩

private def codeMemory : Mem :=
  { bytes := (mkCodeMem base (linkedBytes disp)).bytes ++ (mkCodeMem zero zBytes).bytes }

private def initializedMem (extent n : Nat) : Mem :=
  (codeMemory.writeN (addr (argv extent).countPtr) (addr n) 8).writeN
    (addr (argv extent).list) (addr extent) 8

private def witnessCPU (extent n : Nat) : Cpu :=
  { (default : Cpu) with
    rip := base
    regs := ((Regs.set default .rdi (addr (argv extent).countPtr)).set
      .rsi (addr (argv extent).list)).set .rsp rsp
    mem := initializedMem extent n }

private def permission (p : Val) : Prop :=
  Within 0x30000 64 p ∨ (p - 0x0fff8#64).toNat < 24

private def witnessEnv (extent n : Nat) : Env :=
  { base := base
    textSize := 86
    fetch := fun s => if (s.rip - base).toNat < 86 then
          fetchAt (linkedBytes disp) (instrAt disp) base s
        else fetchAt zBytes zInstrAt zero s
    loaded := fun mem => bytesLoaded (linkedBytes disp) base mem ∧ bytesLoaded zBytes zero mem
    valid := True
    calleeName := fun _ => "lantern_zero"
    cpu := witnessCPU extent n
    authority := ⟨fun _ => True, permission, fun _ => True⟩
    bound := 24
    entryOffset := 0 }

private theorem codeLoaded : bytesLoaded (linkedBytes disp) base codeMemory ∧
    bytesLoaded zBytes zero codeMemory := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · have h : ∀ k : Fin (linkedBytes disp).size,
      canonical (base + addr k.val) = true ∧
      codeMemory.read (base + addr k.val) = BitVec.ofNat 8 (linkedBytes disp)[k.val].toNat := by decide
    exact h
  · have h : ∀ k : Fin zBytes.size,
      canonical (zero + addr k.val) = true ∧
      codeMemory.read (zero + addr k.val) = BitVec.ofNat 8 zBytes[k.val].toNat := by decide
    exact h

private theorem wLoaded (extent n : Nat) : Loaded (witnessEnv extent n) zero (initializedMem extent n) := by
  obtain ⟨h1, h2⟩ := codeLoaded
  refine ⟨⟨h1.1, fun k => ⟨(h1.2 k).1, ?_⟩⟩, ⟨h2.1, fun k => ⟨(h2.2 k).1, ?_⟩⟩⟩
  · change (initializedMem extent n).read (base + addr k.val) = _
    unfold initializedMem
    rw [writeN_read_outside _ _ _ _ _ _,
      writeN_read_outside _ _ _ _ _ _]
    · exact (h1.2 k).2
    all_goals
      intro i hi h
      have hk : k.val < 86 := k.isLt
      change (0x1000#64 : Val) + BitVec.ofNat 64 k.val = _ + BitVec.ofNat 64 i at h
      bv_omega
  · change (initializedMem extent n).read (zero + addr k.val) = _
    unfold initializedMem
    rw [writeN_read_outside _ _ _ _ _ _,
      writeN_read_outside _ _ _ _ _ _]
    · exact (h2.2 k).2
    all_goals
      intro i hi h
      have hk : k.val < 11 := k.isLt
      change (0x1100#64 : Val) + BitVec.ofNat 64 k.val = _ + BitVec.ofNat 64 i at h
      bv_omega

private theorem wCount (extent n : Nat) (hn : n < 2 ^ 64) :
    count (initializedMem extent n).read (argv extent) = n := by
  change readLE (initializedMem extent n).read 0x20000 8 = n
  calc
    _ = readLE (codeMemory.writeN (addr 0x20000) (addr n) 8).read 0x20000 8 := by
      apply AllZero.readLE_agree
      intro i hi
      unfold initializedMem
      rw [writeN_read_outside _ _ _ _ _ _]
      intro j hj h
      change BitVec.ofNat 64 (0x20000 + i) = BitVec.ofNat 64 0x30000 + BitVec.ofNat 64 j at h
      bv_omega
    _ = _ := by
      rw [readLE_write8 _ _ _ (by unfold Fits; decide : Fits 0x20000 8)]
      exact Nat.mod_eq_of_lt hn

private theorem wEntry (extent n : Nat) (hl : 8 ≤ extent) (hu : extent ≤ 64) :
    Entry (initializedMem extent n).read (argv extent) := by
  refine ⟨by change (0x20000 : Nat) % 8 = 0; decide, by change 0x20000 + 8 ≤ 2 ^ 64; decide, by change (0x30000 : Nat) % 8 = 0; decide, ?_, hl, ?_, ?_⟩
  · change (0x30000 : Nat) + extent ≤ 2 ^ 64; omega
  · change readLE (initializedMem extent n).read 0x30000 8 = extent
    unfold initializedMem
    rw [readLE_write8 _ _ _ (by unfold Fits; decide : Fits 0x30000 8)]
    exact Nat.mod_eq_of_lt (by omega)
  · right
    exact (by decide : (0x20000 : Nat) + 8 ≤ 0x30000)

private theorem wRet (extent n : Nat) :
    (initializedMem extent n).readSize .q rsp = 0 := by
  have hr := readSize_q_u64At (initializedMem extent n) (initializedMem extent n).read
    0x10008 (fun _ => rfl) (by unfold Fits; decide)
  apply BitVec.eq_of_toNat_eq
  rw [hr]
  change readLE (initializedMem extent n).read 0x10008 8 = 0
  calc
    _ = readLE codeMemory.read 0x10008 8 := by
      apply AllZero.readLE_agree
      intro i hi
      unfold initializedMem
      rw [writeN_read_outside _ _ _ _ _ _, writeN_read_outside _ _ _ _ _ _]
      all_goals
        intro j hj h
        change BitVec.ofNat 64 (0x10008 + i) = _ + BitVec.ofNat 64 j at h
        bv_omega
    _ = _ := by decide

private theorem wMatch (extent n : Nat) : Match (witnessEnv extent n) zero := by
  refine ⟨rfl, rfl, rfl, rfl, by change disp = (disp.setWidth 32).signExtend 64; decide, rfl, rfl, rfl, ?_, ?_⟩
  · intro p hp
    have h : (p - zero).toNat < 11 := hp
    refine ⟨trivial, trivial, ?_⟩
    change ¬permission p
    unfold permission Within
    intro hz
    rcases hz with hz | hz <;> bv_omega
  · intro p hp
    have h : (p - zero).toNat < 11 := hp
    change ¬(p - base).toNat < 86
    bv_omega

private theorem wAdmissible (extent n : Nat) (hu : extent ≤ 64) :
    machine.admissible (witnessEnv extent n) (initializedMem extent n).read (argv extent) := by
  refine ⟨⟨zero, wMatch extent n⟩, ?_⟩
  refine
    { valid := trivial
      loaded := wLoaded extent n
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by change 2 ≤ 6; decide
      argFit := ?_
      argValues := ?_
      direction := rfl
      aligned := by change (rsp.toNat % 16 = 8); decide
      stackFits := by change 24 ≤ 0x10008 + 8 ∧ 0x10008 + 8 ≤ 2 ^ 64; decide
      returnCanonical := ?_
      stackApart := ?_
      dataApart := ?_
      codePerm := fun _ _ => ⟨trivial, trivial⟩
      stackPerm := ?_
      readPerm := fun _ _ => trivial
      writePerm := ?_ }
  · intro p hp
    simp [argsList, argv] at hp
    rcases hp with rfl | rfl <;> decide
  · intro i hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => change i + 2 < 2 at hi; omega
  · change canonical ((initializedMem extent n).readSize .q rsp) = true
    rw [wRet]
    decide
  · intro p hs
    have h : (p - 0x0fff8#64).toNat < 24 := by
      change (p - (rsp + 8 - addr 24)).toNat < 24 at hs
      rwa [show rsp + 8 - addr 24 = 0x0fff8#64 by decide] at hs
    refine ⟨?_, ?_, ?_⟩
    · change ¬(p - base).toNat < 86
      bv_omega
    · change ¬(Within 0x20000 8 p ∨ Within 0x30000 8 p)
      unfold Within
      rintro (hr | hr) <;> bv_omega
    · change ¬Within 0x30000 extent p
      unfold Within
      intro hbad
      bv_omega
  · intro p h
    change Within 0x30000 extent p at h
    unfold Within at h
    change ¬(p - base).toNat < 86
    bv_omega
  · intro p hs
    change True ∧ permission p
    refine ⟨trivial, .inr ?_⟩
    change (p - (rsp + 8 - addr 24)).toNat < 24 at hs
    rwa [show rsp + 8 - addr 24 = 0x0fff8#64 by decide] at hs
  · intro p hw
    refine ⟨trivial, .inl ?_⟩
    change Within 0x30000 extent p at hw
    unfold Within at hw ⊢
    omega

theorem witnessPaths (status : Nat) (hs : status = 0 ∨ status = 1 ∨ status = 70) :
    ∃ e m a, Entry m a ∧ machine.admissible e m a ∧ expectedStatus m a = status := by
  rcases hs with rfl | rfl | rfl
  · refine ⟨witnessEnv 40 2, (initializedMem 40 2).read, argv 40, wEntry 40 2 (by decide) (by decide),
      wAdmissible 40 2 (by decide), ?_⟩
    simp [expectedStatus, required, wCount 40 2 (by decide), validatorLimit_mainnet, Status.OK]
  · refine ⟨witnessEnv 8 2, (initializedMem 8 2).read, argv 8, wEntry 8 2 (by decide) (by decide),
      wAdmissible 8 2 (by decide), ?_⟩
    simp [expectedStatus, required, wCount 8 2 (by decide), validatorLimit_mainnet, Status.BUFFER_TOO_SMALL]
  · let hi := 2 ^ 40 + 1
    refine ⟨witnessEnv 8 hi, (initializedMem 8 hi).read, argv 8, wEntry 8 hi (by decide) (by decide),
      wAdmissible 8 hi (by decide), ?_⟩
    simp [expectedStatus, wCount 8 hi (by decide), hi, validatorLimit_mainnet, invalidIndex]

end Lantern.Proofs.X86_64.lantern_zero_deltas

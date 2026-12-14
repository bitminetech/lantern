import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Observed

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096

private def witnessArgs (p : Preset) : Args := ⟨p, 0x2000, 0x2100, 0x2200⟩
private def witnessBase : Val := 0x4b7560
private def witnessSp : Val := 0x3008
private def witnessMemory (p : Preset) : Mem := mkCodeMem witnessBase (linkedBytes p)
private def witnessEnv (p : Preset) : Env := {
  base := witnessBase
  textSize := 136
  fetch := fetchAt (linkedBytes p) (instrAt p) witnessBase
  loaded := bytesLoaded (linkedBytes p) witnessBase
  valid := True
  calleeName := fun _ => ""
  cpu := {
    regs := let s := ({} : Regs).set .rsp witnessSp
            let s := s.set .rdi (addr (witnessArgs p).depositCount)
            let s := s.set .rsi (addr (witnessArgs p).room)
            s.set .rdx (addr (witnessArgs p).size)
    rip := witnessBase
    flags := {}
    mem := witnessMemory p
    ms := none
  }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 112
  entryOffset := 0
}

private theorem witnessSp_eq (p : Preset) : (witnessEnv p).cpu.regs.get .rsp = witnessSp := by
  change (((( {} : Regs).set .rsp witnessSp).set .rdi _).set .rsi _ |>.set .rdx _).get .rsp = _
  rw [regs_set_ne _ .rdx _ (by decide), regs_set_ne _ .rsi _ (by decide),
    regs_set_ne _ .rdi _ (by decide), regs_set_same]

theorem bothPresetsNonVacuous (p : Preset) :
    ∃ e m a, a.preset = p ∧ spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨witnessEnv p, (witnessMemory p).read, witnessArgs p, rfl, ?_, ?_⟩
  · change entry (witnessMemory p).read (witnessArgs p)
    unfold entry Fits Apart
    cases p <;> decide
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    refine ⟨trivial, mkCodeMem_bytesLoaded _ _ (by rw [imageSize]; decide) (by rw [imageSize]; decide),
      rfl, rfl, fun _ => rfl, by change 3 ≤ 6; decide, ?_, ?_, rfl, by rw [witnessSp_eq]; decide,
      by rw [witnessSp_eq]; change 112 ≤ 0x3010 ∧ 0x3010 ≤ 2^64; decide, ?_, ?_, ?_, fun _ _ => ⟨trivial, trivial⟩,
      fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
    · intro x hx
      change x ∈ ([0x2000, 0x2100, 0x2200] : List Nat) at hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl|rfl|rfl <;> decide
    · intro i hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | i + 3 => change i + 3 < 3 at hi; omega
    · rw [witnessSp_eq]; cases p <;> decide
    · intro q hq
      unfold stack stackLow at hq
      rw [witnessSp_eq] at hq
      have hb : (witnessEnv p).bound = 112 := rfl
      rw [hb, show witnessSp + 8 - BitVec.ofNat 64 112 = 0x2fa0#64 by decide] at hq
      rw [BitVec.toNat_sub, show (0x2fa0#64).toNat = 0x2fa0 from rfl] at hq
      have hq' : 0x2fa0 ≤ q.toNat ∧ q.toNat < 0x3010 := by have := q.isLt; omega
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        change (q - witnessBase).toNat < 136 at hc
        rw [BitVec.toNat_sub, show witnessBase.toNat = 0x4b7560 from rfl] at hc
        have := q.isLt
        omega
      · rintro (h | h)
        · change 0x2000 ≤ q.toNat ∧ q.toNat < 0x2008 at h
          omega
        · change 0x2100 ≤ q.toNat ∧ q.toNat < 0x2150 at h
          omega
      · intro h
        change 0x2200 ≤ q.toNat ∧ q.toNat < 0x2208 at h
        omega
    · intro q hw hc
      change 0x2200 ≤ q.toNat ∧ q.toNat < 0x2208 at hw
      change (q - witnessBase).toNat < 136 at hc
      rw [BitVec.toNat_sub, show witnessBase.toNat = 0x4b7560 from rfl] at hc
      have := q.isLt
      omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e,m,a,_,he,ha⟩ := bothPresetsNonVacuous .minimal
  exact ⟨e,m,a,he,ha⟩

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

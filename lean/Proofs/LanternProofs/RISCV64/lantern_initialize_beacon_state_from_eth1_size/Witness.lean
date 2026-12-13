import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.FrameMemory

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData

set_option maxRecDepth 16384

private abbrev Bytes := Std.ExtHashMap Nat (BitVec 8)

private def putBytes (mem : Bytes) (start : Nat) (contents : Nat → BitVec 8) : Nat → Bytes
  | 0 => mem
  | n+1 => (putBytes mem start contents n).insert (start+n) (contents n)

private theorem putBytes_hit (mem : Bytes) (start : Nat) (contents : Nat → BitVec 8) (n i : Nat) (h : i < n) :
    (putBytes mem start contents n).get? (start + i) = some (contents i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [putBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases hi : i = n
    · subst i; simp
    · simpa [Ne.symm hi] using ih (by omega)

-- The scalar Phase 0 ELF entry is translated uniformly by the Sail RAM base.
private def codeOffset : Preset → Nat
  | .mainnet => 0x175df0
  | .minimal => 0x175950

private def base (p : Preset) : Addr := addr (0x80000000+codeOffset p)
private def sp : Addr := 0x810f0000
private def ra (p : Preset) : Addr := base p + addr 0x112
private def args (p : Preset) : Args := ⟨p,0x810f0100,0x810f0110,0x810f0190⟩

private def atOffset (p : Preset) (i : Nat) : BitVec 8 :=
  if codeOffset p ≤ i ∧ i < codeOffset p + bodySize p then linkedByte p (i-codeOffset p) else 0#8

private def atOffsets (p : Preset) (b : Bytes) : Prop :=
  ∀ i < 0x80000000, b.get? (0x80000000 + i) = some (atOffset p i)

private def refMem (b : Bytes) : Lantern.Reference.Memory := fun q => (b.get? q.toNat).getD 0#8

private def cpu (p : Preset) (b : Bytes) : CPU := {
  pc := base p
  mem := refMem b
  regs := fun r => if r = 1#5 then ra p else if r = 2#5 then sp else
    if r = 10#5 then addr (args p).depositCount else if r = 11#5 then addr (args p).room
    else if r = 12#5 then addr (args p).size else 0#64
}

private def sail (p : Preset) (b : Bytes) : SailMachine := scalarStateInit (cpu p b).pc (cpu p b).reg b

private theorem sampleGet (p : Preset) (b : Bytes) (hb : atOffsets p b) (q : Addr) (hq : ramWindowPred q 1 = true) :
    b.get? q.toNat = some (refMem b q) := by
  have hw : RAMWindow q 1 := of_decide_eq_true hq
  obtain ⟨lo,hi⟩ := hw
  have htop : q.toNat - 0x80000000 < 0x80000000 := by omega
  have he : b.get? q.toNat = some (atOffset p (q.toNat-0x80000000)) :=
    (congrArg (fun j => b.get? j) (Nat.add_sub_of_le lo).symm).trans (hb _ htop)
  unfold refMem
  rw [he]
  rfl

private theorem sampleLoaded (p : Preset) (b : Bytes) (hb : atOffsets p b) :
    ∀ j < bodySize p, refMem b (base p+addr j) = linkedByte p j := by
  intro j hj
  have hd : (base p).toNat = 0x80000000+codeOffset p := by cases p <;> decide
  have ht : codeOffset p+bodySize p < 0x80000000 := by cases p <;> decide
  have hx : (base p+addr j).toNat = 0x80000000+(codeOffset p+j) := by
    rw [BitVec.toNat_add, addrExact (by omega), hd, Nat.mod_eq_of_lt (by omega)]
    omega
  have hi : codeOffset p ≤ codeOffset p+j ∧ codeOffset p+j < codeOffset p+bodySize p := by omega
  unfold refMem
  rw [hx,hb _ (by omega),atOffset,ite_eq_left hi,Nat.add_sub_cancel_left]
  rfl

private def sample (p : Preset) (b : Bytes) : Env := {
  sail := sail p b
  cpu := cpu p b
  base := base p
  textBytes := fetchBytes p
  entryOffset := 0
  bound := 112
  calleeName := fun _ => ""
  view := StateAgrees ramWindowPred (sail p b) (cpu p b)
  board := ScalarBoard (sail p b)
  placed := Placed p ramWindowPred (base p) (refMem b)
  imageRead := ∀ q, Within (base p).toNat (fetchBytes p) q → ramWindowPred q 1 = true
  canRead := ramWindowPred
  canWrite := ramWindowPred
  execRun := SailWalk ramWindowPred
}

private theorem witness (p : Preset) (b : Bytes) (hb : atOffsets p b) :
    ∃ e m a, a.preset = p ∧ spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sample p b, refMem b, args p, rfl, ?_, ?_⟩
  · change entry (refMem b) (args p)
    unfold entry Fits Apart
    cases p <;> decide
  · have hwin : RAMWindow (base p) (fetchBytes p) := by cases p <;> decide
    have hread (q : Addr) (hq : Within (base p).toNat (fetchBytes p) q) : ramWindowPred q 1 = true := by
      apply decide_eq_true
      unfold RAMWindow at *
      unfold Within at hq
      omega
    refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,fun _ h => of_decide_eq_true h,rfl⟩, ?_⟩
    · cases p
      · exact ⟨⟨none,.mainnet,some .phase0,0⟩, by decide, rfl,rfl⟩
      · exact ⟨⟨none,.minimal,some .phase0,1⟩, by decide, rfl,rfl⟩
    · refine ⟨scalarStateInit_board _ _ _, ⟨scalarStateInit_regsAgree (cpu p b) b, sampleGet p b hb⟩,
        ⟨hwin,by cases p <;> decide,sampleLoaded p b hb,hread⟩, hread, fun _ => rfl,
        by change base p = base p + 0#64; rw [BitVec.add_zero], ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases p <;> decide
      · intro i hi
        match i with
        | 0 | 1 | 2 => rfl
        | _+3 => change _ < 3 at hi; omega
      · intro q hq
        simp [argsList, args] at hq
        rcases hq with rfl | rfl | rfl <;> decide
      · change (0x810f0000 : Nat) % 16 = 0
        decide
      · change 0x80000000+112 ≤ (0x810f0000 : Nat) ∧ 0x810f0000 ≤ 0x100000000
        decide
      · change (ra p).toNat % 2 = 0
        cases p <;> decide
      · intro q hq
        change 0x810f0000-112 ≤ q.toNat ∧ q.toNat < 0x810f0000 at hq
        change ¬Within (base p).toNat (fetchBytes p) q ∧
          ¬(Within 0x810f0100 8 q ∨ Within 0x810f0110 80 q) ∧ ¬Within 0x810f0190 8 q
        have hmax : (base p).toNat + fetchBytes p < 0x810e0000 := by cases p <;> decide
        unfold Within
        omega
      · intro q hq
        change Within 0x810f0190 8 q at hq
        change ¬Within (base p).toNat (fetchBytes p) q
        have hmax : (base p).toNat + fetchBytes p < 0x810e0000 := by cases p <;> decide
        unfold Within at *
        omega
      · intro q hq
        change 0x810f0000-112 ≤ q.toNat ∧ q.toNat < 0x810f0000 at hq
        have h : RAMWindow q 1 := by unfold RAMWindow; omega
        exact ⟨decide_eq_true h,decide_eq_true h⟩
      · intro q hq
        change Within 0x810f0100 8 q ∨ Within 0x810f0110 80 q at hq
        exact decide_eq_true (by unfold Within at hq; unfold RAMWindow; omega)
      · intro q hq
        change Within 0x810f0190 8 q at hq
        have h : RAMWindow q 1 := by unfold Within at hq; unfold RAMWindow; omega
        exact ⟨decide_eq_true h,decide_eq_true h⟩

theorem bothPresets (p : Preset) : ∃ e m a, a.preset = p ∧ spec.entry m a ∧ machine.admissible e m a :=
  witness p (putBytes ∅ 0x80000000 (atOffset p) 0x80000000)
    (putBytes_hit ∅ 0x80000000 (atOffset p) 0x80000000)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e,m,a,_,he,ha⟩ := bothPresets .minimal
  exact ⟨e,m,a,he,ha⟩

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

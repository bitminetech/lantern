import LanternProofs.X86_64.lantern_node_pending.Equal
import LanternReference.NodePendingWitness

namespace Lantern.Proofs.X86_64.lantern_node_pending

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 12000

abbrev PlacementRange (b : Nat) : Prop :=
  b + 128 ≤ 2^47 ∧ (b + 128 ≤ 0x81000000 ∨ 0x81500100 ≤ b)

def PlacementWitness (p : Preset) (f : Fork) (b : Nat) : Prop :=
  ∃ (e : Env) (m : Lantern.Reference.Memory) (a : Args),
    e.base.toNat = b ∧ a.preset = p ∧ a.fork = f ∧ spec.entry m a ∧ machine.admissible e m a

private theorem sizeBound (p : Preset) (f : Fork) : (image p f).size ≤ 128 := by
  cases p <;> cases f <;> decide

private def wMem (p : Preset) (f : Fork) (b : Nat) : Mem :=
  let a := sampleArgs p f
  (sampleFields p f).foldl (fun mem i => mem.write (addr (a.state + i)) 0x30)
    (mkCodeMem (addr b) (image p f))

private def wEnv (p : Preset) (f : Fork) (b : Nat) : Env := {
  base := addr b
  textSize := (image p f).size
  fetch := fetchAt (image p f) (instrAt p f) (addr b)
  loaded := bytesLoaded (image p f) (addr b)
  valid := True
  calleeName := fun _ => ""
  cpu := {
    regs := (((({} : Regs).set .rsp 0x81500008).set .rdi (addr (sampleArgs p f).state)).set
      .rsi (addr (sampleArgs p f).kind)).set .rdx (addr (sampleArgs p f).out)
    rip := addr b
    flags := {}
    mem := wMem p f b
    ms := none
  }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

private theorem outsideCode {p : Preset} {f : Fork} {b : Nat} (h : PlacementRange b)
    (q : Val) (hq : 0x81000000 ≤ q.toNat ∧ q.toNat < 0x81500100) :
    ¬(q - addr b).toNat < (image p f).size := by
  have hn : b < 2^64 := by have := h.1; omega
  rw [BitVec.toNat_sub, addr_exact hn]
  have sz := sizeBound p f
  have := q.isLt
  rcases h.2 with low | high <;> omega

private theorem readCodeOutside {p : Preset} {f : Fork} {b : Nat} (h : PlacementRange b) (q : Val)
    (hq : 0x81000000 ≤ q.toNat ∧ q.toNat < 0x81500100) :
    (mkCodeMem (addr b) (image p f)).read q = 0#8 := by
  have hnone : ((List.finRange (image p f).size).map fun i =>
      (addr b + BitVec.ofNat 64 i.val, BitVec.ofNat 8 (image p f)[i.val].toNat)).find?
      (fun x => x.1 == q) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    simp only [beq_iff_eq]
    intro heq
    apply outsideCode (p := p) (f := f) h q hq
    have hi := i.isLt
    have sz := sizeBound p f
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, addr_exact (by omega)]
    exact hi
  simp only [Mem.read, mkCodeMem]
  rw [hnone]
  rfl

private theorem readWrite (m : Mem) (q dst : Val) (v : BitVec 8) :
    (m.write dst v).read q = if q = dst then v else m.read q := by
  split
  · rename_i h; subst q; exact Mem.read_write_same _ _ _
  · rename_i h; exact Mem.read_write_ne _ _ _ _ h

private theorem readFold (xs : List Nat) (m : Mem) (base : Nat) (q : Val) :
    (xs.foldl (fun mem i => mem.write (addr (base + i)) 0x30) m).read q =
      if xs.any (fun i => q == addr (base + i)) then 0x30 else m.read q := by
  induction xs generalizing m with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons, ih]
    rw [readWrite]
    by_cases h : q = addr (base + i)
    · simp [h]
    · have hb : (q == addr (base + i)) = false := beq_false_of_ne h
      have hc : ((i :: is).any fun j => q == addr (base + j)) = (is.any fun j => q == addr (base + j)) := by
        simp only [List.any_cons, hb, Bool.false_or]
      simp only [h, ite_false, hc]

private theorem fieldsBound (p : Preset) (f : Fork) (i : Nat) (h : i ∈ sampleFields p f) :
    i < 0x300000 := by
  cases p <;> cases f <;> simp [sampleFields, field, depositsRef, builderWithdrawalsRef,
    Lantern.Reference.NodeBuilders.nextRef] at h <;> omega

private theorem memAgrees {p : Preset} {f : Fork} {b : Nat} (h : PlacementRange b) (q : Val)
    (hq : 0x81000000 ≤ q.toNat ∧ q.toNat < 0x81500100) :
    (wMem p f b).read q = sampleMemory (sampleArgs p f) q := by
  unfold wMem sampleMemory
  rw [readFold, readCodeOutside h q hq]
  rfl

private theorem loaded (p : Preset) (f : Fork) (b : Nat) (h : PlacementRange b) :
    bytesLoaded (image p f) (addr b) (wMem p f b) := by
  have hc := h.1
  have hn : b < 2^64 := by omega
  have hb : (addr b).toNat = b := addr_exact hn
  have sz := sizeBound p f
  have hfit : (addr b).toNat + (image p f).size ≤ 2^64 := by rw [hb]; omega
  have hcanon : (addr b).toNat + (image p f).size ≤ 2^47 := by rw [hb]; omega
  obtain ⟨bound, raw⟩ := mkCodeMem_bytesLoaded (addr b) (image p f) hfit hcanon
  refine ⟨bound, ?_⟩
  intro j
  let i := j.val
  have hi : i < (image p f).size := j.isLt
  have addrI : (addr b + addr i).toNat = b + i := by
    rw [← BitVec.ofNat_add, addr_exact (by omega)]
  have qOutside (x : Nat) (hx : 0x81000000 ≤ x ∧ x < 0x81500100) :
      addr b + addr i ≠ addr x := by
    intro eq
    have eqn := congrArg BitVec.toNat eq
    rw [addrI, addr_exact (by omega : x < 2^64)] at eqn
    rcases h.2 with low | high <;> omega
  have unchanged : (wMem p f b).read (addr b + addr i) =
      (mkCodeMem (addr b) (image p f)).read (addr b + addr i) := by
    unfold wMem
    rw [readFold]
    have hx : (sampleFields p f).any (fun k => addr b + addr i == addr ((sampleArgs p f).state + k)) = false := by
      rw [List.any_eq_false]
      intro k hk
      intro hb
      have eq := beq_iff_eq.mp hb
      have hk' := fieldsBound p f k hk
      exact qOutside (0x81000000 + k) (by omega) eq
    simp [hx]
  exact ⟨(raw j).1, unchanged.trans (raw j).2⟩

theorem nonVacuityAt (p : Preset) (f : Fork) (b : Nat) (h : PlacementRange b) :
    PlacementWitness p f b := by
  have hb : (addr b).toNat = b := addr_exact (by have := h.1; omega)
  let a := sampleArgs p f
  have geo : a.stateBytes < 0x400000 := by change 0x300000 < 0x400000; decide
  have same : SameBytes (sampleMemory a) (wMem p f b).read a.state a.stateBytes := by
    intro i hi
    have haddr : (addr (a.state + i)).toNat = 0x81000000 + i := by
      change (addr (0x81000000 + i)).toNat = _
      exact addr_exact (by omega)
    exact memAgrees h _ (by rw [haddr]; omega)
  have ret : (wMem p f b).readSize .q 0x81500008 = 0#64 := by
    change (wMem p f b).readN 0x81500008 8 = ({} : Mem).readN 0x81500008 8
    apply readN_congr
    intro i hi
    have hx : (0x81500008#64 + addr i).toNat = 0x81500008 + i := by
      change (addr 0x81500008 + addr i).toNat = _
      rw [← BitVec.ofNat_add, addr_exact (by omega)]
    change (wMem p f b).read (0x81500008#64 + addr i) = ({} : Mem).read (0x81500008#64 + addr i)
    rw [memAgrees h (0x81500008#64 + addr i) (by rw [hx]; omega)]
    have ne (x : Nat) (hx' : x < 0x81500008) : 0x81500008#64 + addr i ≠ addr x := by
      intro hh
      have hnat := congrArg BitVec.toNat hh
      rw [hx, addr_exact (by omega : x < 2^64)] at hnat
      omega
    have hx : (sampleFields p f).any
        (fun k => (0x81500008#64 + addr i) == addr (0x81000000 + k)) = false := by
      rw [List.any_eq_false]
      intro k hk
      intro hb
      have eq := beq_iff_eq.mp hb
      have hk' := fieldsBound p f k hk
      exact ne _ (by omega) eq
    simp [sampleMemory, sampleArgs, hx, Mem.read]
  refine ⟨wEnv p f b, (wMem p f b).read, a, hb, rfl, rfl, sampleEntryFrom p f same, ?_⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨trivial, loaded p f b h, rfl, ?_, fun _ => rfl, by change 3 ≤ 6; decide,
      ?_, ?_, rfl, by change 0x81500008 % 16 = 8; decide,
      by change 8 ≤ 0x81500008 + 8 ∧ 0x81500008 + 8 ≤ 2 ^ 64; decide, ?_, ?_, ?_,
      fun _ _ => ⟨trivial,trivial⟩, fun _ _ => ⟨trivial,trivial⟩,
      fun _ _ => trivial, fun _ _ => ⟨trivial,trivial⟩⟩⟩
  · change addr b = addr b + 0; simp
  · intro n hn
    change n ∈ [0x81000000, 0x81400020, 0x81400000] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  · intro i hi
    match i with
    | 0 | 1 | 2 => rfl
    | _ + 3 => change _ < 3 at hi; omega
  · change canonical ((wMem p f b).readSize .q 0x81500008) = true
    rw [ret]; decide
  · intro q hq
    have hsp : (wEnv p f b).cpu.regs.get .rsp = 0x81500008#64 := rfl
    have hlo : stackLow (wEnv p f b) = 0x81500008#64 := by
      unfold stackLow
      rw [hsp]
      change (0x81500008#64 + 8 - 8) = 0x81500008#64
      rw [BitVec.add_sub_cancel]
    have hh : (q - stackLow (wEnv p f b)).toNat < 8 := hq
    rw [hlo] at hh
    clear hq
    rw [BitVec.toNat_sub, show (0x81500008#64).toNat = 0x81500008 from rfl] at hh
    have hq' : 0x81500008 ≤ q.toNat ∧ q.toNat < 0x81500010 := by have := q.isLt; omega
    refine ⟨outsideCode h q (by omega), ?_, ?_⟩
    · intro hr
      change Within 0x81000000 0x300000 q ∨ Within 0x81400020 8 q at hr
      unfold Within at hr
      rcases hr with hr | hr <;> omega
    · intro hw
      change 0x81400000 ≤ q.toNat ∧ q.toNat < 0x81400000 + outBytes at hw
      unfold outBytes at hw
      omega
  · intro q hq
    change 0x81400000 ≤ q.toNat ∧ q.toNat < 0x81400000 + outBytes at hq
    unfold outBytes at hq
    exact outsideCode h q (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, _, _, _, he, ha⟩ := nonVacuityAt .minimal .gloas 0x4000 (by decide)
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.X86_64.lantern_node_pending

namespace Lantern.X86_64.lantern_node_pending

open Lantern.Reference.NodePending

abbrev machine := Lantern.Proofs.X86_64.lantern_node_pending.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_node_pending.stepBound

theorem equal : spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_node_pending.equal

theorem publicTrace : spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_node_pending.publicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_node_pending.nonVacuity

theorem controlTrace : ControlTrace machine Lantern.Proofs.X86_64.lantern_node_pending.controlExecution :=
  Lantern.Proofs.X86_64.lantern_node_pending.controlTrace

end Lantern.X86_64.lantern_node_pending

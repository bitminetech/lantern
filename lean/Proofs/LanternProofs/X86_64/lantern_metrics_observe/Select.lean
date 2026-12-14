import LanternProofs.X86_64.lantern_metrics_observe.Footprint
import LanternProofs.X86_64.lantern_metrics_observe.Start
import LanternProofs.X86_64.lantern_metrics_observe.Scan

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def selectTrace (base : Val) (a : Args) : List (Val × Instr) :=
  (preTrace base a).drop 4

def selectFootprint (a : Args) : List DataAccess :=
  (preFootprint a).drop 6

structure Selected (e : Env) (m : Memory) (a : Args) (started : Started e m a) where
  cpu : Cpu
  walk : Walk e started.cpu cpu (selectTrace e.base a) (selectFootprint a)
  head : Head e m a cpu 0
  preserved : Preserved started.cpu cpu
  mem : cpu.mem = started.cpu.mem

private theorem tableReadCongr {m n : Memory} {p bytes : Nat}
    (h : ∀ i < bytes, m (addr (p + i)) = n (addr (p + i))) :
    readLE m p bytes = readLE n p bytes := by
  induction bytes generalizing p with
  | zero => rfl
  | succ w ih =>
    unfold readLE byteAt
    have h₀ := h 0 (by omega)
    rw [Nat.add_zero] at h₀
    rw [h₀]
    have step : readLE m (p + 1) w = readLE n (p + 1) w := by
      apply ih
      intro i hi
      rw [Nat.add_assoc, Nat.add_comm 1 i, ← Nat.add_assoc]
      exact h (i + 1) (by omega)
    rw [step]

private theorem descriptorWord {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (started : Started e m a) (off v : Nat) (ho : off ≤ 8)
    (hv : u32At m (descriptor a + off) = v) :
    Value.trunc .d (started.cpu.mem.readSize .d (addr (descriptor a + off))) = addr v := by
  obtain ⟨hl, hr⟩ := descriptorWindow a off ho
  have hf := windowFits he.descriptorsFit hr
  apply read32 _ _ _ hf
  unfold u32At
  have same : ∀ i, i < 4 → started.cpu.mem.read (addr (descriptor a + off + i)) =
      m (addr (descriptor a + off + i)) := by
    intro i hi
    apply started.frame
    intro hw
    exact disjoint he.apartDescriptors hw (windowWithin hl hr (byte_within hf hi))
  exact (tableReadCongr same).trans hv

private theorem edgeWord {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (started : Started e m a) (i : Nat) (hi : i < a.boundSet.count) :
    started.cpu.mem.readSize .q (addr (limit a i)) = addr (threshold a.boundSet i) := by
  obtain ⟨hl, hr⟩ := limitWindow a i hi
  have hf := windowFits he.limitsFit hr
  apply BitVec.eq_of_toNat_eq
  rw [readSize_q_u64At started.cpu.mem started.cpu.mem.read _ (fun _ => rfl) hf,
    addr_exact (thresholdSize a.boundSet i hi), threshold_at _ _ hi]
  unfold u64At
  calc
    _ = readLE m (limit a i) 8 := by
      apply tableReadCongr
      intro j hj
      exact started.frame _ (fun hw => disjoint he.apartLimits hw (windowWithin hl hr (byte_within hf hj)))
    _ = _ := he.tables.edge i hi

private def shl4 (s : Cpu) (r : GPR) : Cpu :=
  next { put s r (s.regs.get r <<< 4) with
    flags := Flags.shiftFlags .shl .q (s.regs.get r) (s.regs.get r <<< 4) 4
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 3} } 4

private def plus (s : Cpu) (r k : GPR) : Cpu :=
  next { put s r (s.regs.get r + s.regs.get k) with
    flags := Flags.add .q (s.regs.get r) (s.regs.get k) s.flags } 3

private def clearIndex (s : Cpu) : Cpu :=
  next { put s .rax 0 with
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1} } 2

private theorem shiftDirection (x y : Val) (cf of af : Bool) (f : Flags) :
    (Flags.shiftFlags .shl .q x y 4 cf of af f).df = f.df := rfl

private theorem shlValue (s : Cpu) (r : GPR) (n : Nat) (hr : s.regs.get r = addr n) :
    (shl4 s r).regs.get r = addr (16 * n) := by
  change (s.regs.set r (s.regs.get r <<< 4)).get r = _
  rw [regs_set_same, hr, unshift, ← BitVec.ofNat_mul, Nat.mul_comm]

private theorem offRead (s : Cpu) (r : GPR) (off : Val) (dst : GPR) (_k : Nat) :
    accessOf (⟨.mov .d (.reg dst) (qmem r off), _k⟩ : Instr) s =
      [readAccess (s.regs.get r + off) 4] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem select (e : Env) (m : Memory) (a : Args) (he : Entry m a) (hm : Match e a)
    (t : Started e m a) : Nonempty (Selected e m a t) := by
  let s := t.cpu
  let d₁ := displacement e.base 24 a.descriptors
  let d₂ := displacement e.base 43 a.limits
  let s1 := shl4 s .rsi
  let s2 := next (put s1 .rax (s1.rip + 7 + d₁)) 7
  let s3 := plus s2 .rsi .rax
  let s4 := next (put s3 .rcx (Value.trunc .d (s3.mem.readSize .d (s3.regs.get .rsi + 0)))) 2
  let s5 := next (put s4 .rax (Value.trunc .d (s4.mem.readSize .d (s4.regs.get .rsi + 8)))) 3
  let s6 := shl4 s5 .rax
  let s7 := next (put s6 .r8 (s6.rip + 7 + d₂)) 7
  let s8 := plus s7 .r8 .rax
  let s9 := clearIndex s8

  have p1 : s1.rip = e.base + addr 17 := addPC t.pc
  have p2 : s2.rip = e.base + addr 24 := addPC p1
  have p3 : s3.rip = e.base + addr 27 := addPC p2
  have p4 : s4.rip = e.base + addr 29 := addPC p3
  have p5 : s5.rip = e.base + addr 32 := addPC p4
  have p6 : s6.rip = e.base + addr 36 := addPC p5
  have p7 : s7.rip = e.base + addr 43 := addPC p6
  have p8 : s8.rip = e.base + addr 46 := addPC p7
  have p9 : s9.rip = e.base + addr 48 := addPC p8

  have dBase : s1.rip + (7 : Val) + d₁ = addr a.descriptors := by
    rw [show s1.rip + (7 : Val) = e.base + 24 from addPC p1]
    exact hm.placement.descriptor
  have dSel : s2.regs.get .rsi = addr (16 * a.boundSet.selector) := by
    change (s1.regs.set .rax (s1.rip + 7 + d₁)).get .rsi = _
    rw [regs_set_ne _ _ _ (by decide)]
    exact shlValue s .rsi _ t.selector
  have dReg : s2.regs.get .rax = addr a.descriptors := by
    change (s1.regs.set .rax _).get .rax = _
    rw [regs_set_same, dBase]
  have dPtr : s3.regs.get .rsi = addr (descriptor a) := by
    change (s2.regs.set .rsi (s2.regs.get .rsi + s2.regs.get .rax)).get .rsi = _
    rw [regs_set_same, dSel, dReg, ← BitVec.ofNat_add, descriptor, Nat.add_comm]
  have dPtr' : s4.regs.get .rsi = addr (descriptor a) := by
    change (s3.regs.set .rcx _).get .rsi = _
    rw [regs_set_ne _ _ _ (by decide), dPtr]

  have count : s4.regs.get .rcx = addr a.boundSet.count := by
    change (s3.regs.set .rcx _).get .rcx = _
    rw [regs_set_same, dPtr, addZero]
    have hv : u32At m (descriptor a + 0) = a.boundSet.count := by simpa using he.tables.count
    exact descriptorWord he t 0 _ (by decide) hv
  have first : s5.regs.get .rax = addr a.boundSet.first := by
    change (s4.regs.set .rax _).get .rax = _
    rw [regs_set_same, dPtr', ← show addr 8 = (8 : Val) from rfl, ← BitVec.ofNat_add]
    exact descriptorWord he t 8 _ (by decide) he.tables.first
  have lBase : s6.rip + (7 : Val) + d₂ = addr a.limits := by
    rw [show s6.rip + (7 : Val) = e.base + 43 from addPC p6]
    exact hm.placement.limit
  have lReg : s7.regs.get .r8 = addr a.limits := by
    change (s6.regs.set .r8 _).get .r8 = _
    rw [regs_set_same, lBase]
  have lSel : s7.regs.get .rax = addr (16 * a.boundSet.first) := by
    change (s6.regs.set .r8 _).get .rax = _
    rw [regs_set_ne _ _ _ (by decide)]
    exact shlValue s5 .rax _ first
  have lPtr : s9.regs.get .r8 = addr (limit a 0) := by
    change ((s7.regs.set .r8 (s7.regs.get .r8 + s7.regs.get .rax)).set .rax 0).get .r8 = _
    rw [regs_set_ne _ _ _ (by decide), regs_set_same, lReg, lSel, ← BitVec.ofNat_add, limit, Nat.add_zero]

  have hsp : s.regs.get .rsp = e.cpu.regs.get .rsp := t.preserved.regs .rsp (by simp)
  have z1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by simpa [s1, shl4, regs_set_ne] using hsp
  have z2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by simpa [s2, regs_set_ne] using z1
  have z3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by simpa [s3, plus, regs_set_ne] using z2
  have z4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by simpa [s4, regs_set_ne] using z3
  have z5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by simpa [s5, regs_set_ne] using z4
  have z6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by simpa [s6, shl4, regs_set_ne] using z5
  have z7 : s7.regs.get .rsp = e.cpu.regs.get .rsp := by simpa [s7, regs_set_ne] using z6
  have z8 : s8.regs.get .rsp = e.cpu.regs.get .rsp := by simpa [s8, plus, regs_set_ne] using z7
  have z9 : s9.regs.get .rsp = e.cpu.regs.get .rsp := by simpa [s9, clearIndex, regs_set_ne] using z8

  have raw4 : accessOf loadCount s3 = [readAccess (addr (descriptor a)) 4] := by
    rw [offRead, dPtr, addZero]
  have raw5 : accessOf loadFirst s4 = [readAccess (addr (descriptor a + 8)) 4] := by
    rw [offRead, dPtr', ← show addr 8 = (8 : Val) from rfl, ← BitVec.ofNat_add]

  have w1 := Walk.one (s := s) (t := s1) (off := 13) hm t.code t.pc (rfl : instructions e.base a 13 = some scaleId)
    (by decide) t.live (shift4 s .rsi t.live) (rfl : accessOf scaleId s = []) hsp
  have w2 := Walk.one (s := s1) (t := s2) (off := 17) hm t.code p1
    (rfl : instructions e.base a 17 = some (descriptorAddr d₁)) (by change 17 + 7 ≤ 75; decide)
    t.live (leaRip s1 .rax d₁ t.live) (rfl : accessOf (descriptorAddr d₁) s1 = []) z1
  have w3 := Walk.one (s := s2) (t := s3) (off := 24) hm t.code p2
    (rfl : instructions e.base a 24 = some selectDescriptor) (by decide)
    t.live (addReg s2 .rsi .rax t.live) (rfl : accessOf selectDescriptor s2 = []) z2
  have w4 := Walk.one (s := s3) (t := s4) (off := 27) hm t.code p3 (rfl : instructions e.base a 27 = some loadCount)
    (by decide) t.live (load32 s3 .rcx .rsi 0 2 t.live) raw4 z3
  have w5 := Walk.one (s := s4) (t := s5) (off := 29) hm t.code p4 (rfl : instructions e.base a 29 = some loadFirst)
    (by decide) t.live (load32 s4 .rax .rsi 8 3 t.live) raw5 z4
  have w6 := Walk.one (s := s5) (t := s6) (off := 32) hm t.code p5 (rfl : instructions e.base a 32 = some scaleFirst)
    (by decide) t.live (shift4 s5 .rax t.live) (rfl : accessOf scaleFirst s5 = []) z5
  have w7 := Walk.one (s := s6) (t := s7) (off := 36) hm t.code p6
    (rfl : instructions e.base a 36 = some (limitsAddr d₂)) (by change 36 + 7 ≤ 75; decide)
    t.live (leaRip s6 .r8 d₂ t.live) (rfl : accessOf (limitsAddr d₂) s6 = []) z6
  have w8 := Walk.one (s := s7) (t := s8) (off := 43) hm t.code p7 (rfl : instructions e.base a 43 = some selectLimits)
    (by decide) t.live (addReg s7 .r8 .rax t.live) (rfl : accessOf selectLimits s7 = []) z7
  have w9 := Walk.one (s := s8) (t := s9) (off := 46) hm t.code p8 (rfl : instructions e.base a 46 = some zeroIndex)
    (by decide) t.live (zeroStep s8 t.live) (rfl : accessOf zeroIndex s8 = []) z8

  refine ⟨⟨s9, ?_, ⟨p9, t.live, t.code, z9, ?_, ?_, lPtr, ?_, ?_⟩, ?_, rfl⟩⟩
  · exact ((((((((w1.append w2).append w3).append w4).append w5).append w6).append w7).append w8).append w9)
  · change (s8.regs.set .rax 0).get .rax = _
    rw [regs_set_same]
    rfl
  · simpa [s9, clearIndex, s8, plus, s7, s6, shl4, s5, regs_set_ne] using count
  · simpa [s9, clearIndex, s8, plus, s7, s6, shl4, s5, s4, s3, s2, s1, regs_set_ne] using t.value
  · exact edgeWord he t
  · refine ⟨?_, ?_, ?_⟩
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      have hax := Ne.symm hk.1
      have hsi := Ne.symm hk.2.1
      have hcx := Ne.symm hk.2.2.2.1
      have h8 := Ne.symm hk.2.2.2.2
      simp [s9, clearIndex, s8, plus, s7, s6, shl4, s5, s4, s3, s2, s1, regs_set_ne, hax, hsi, hcx, h8, s]
    · simp only [floatingState, s9, clearIndex, s8, plus, s7, s6, shl4, s5, s4, s3, s2, s1, next, put, s]
    · simp only [s9, clearIndex, s8, plus, s7, s6, shl4, s5, s4, s3, s2, s1, next, put, s,
        Flags.logic, Flags.add, shiftDirection, Flags.fromResult]

end Lantern.Proofs.X86_64.lantern_metrics_observe

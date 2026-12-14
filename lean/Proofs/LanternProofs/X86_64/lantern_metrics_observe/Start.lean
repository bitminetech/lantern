import LanternProofs.X86_64.lantern_metrics_observe.Path

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

structure Preserved (s t : Cpu) : Prop where
  regs : ∀ r, r ∉ [.rax, .rsi, .rdx, .rcx, .r8] → t.regs.get r = s.regs.get r
  floating : floatingState t = floatingState s
  direction : t.flags.df = s.flags.df

theorem Preserved.trans {s t u : Cpu} (h : Preserved s t) (g : Preserved t u) : Preserved s u :=
  ⟨fun r hr => (g.regs r hr).trans (h.regs r hr), g.floating.trans h.floating,
    g.direction.trans h.direction⟩

theorem addZero (x : Val) : x + (0 : Val) = x := BitVec.add_zero x

theorem bits_add (x y : UInt64) :
    (wrapAdd x y).toBitVec = x.toBitVec + y.toBitVec := by
  rw [wrapAdd_eq]
  rfl

theorem sampleBits (m : Memory) (a : Args) : addr (sample m a) = (decode m a.value).toBitVec :=
  BitVec.eq_of_toNat_eq (addr_exact (decode m a.value).toBitVec.isLt)

theorem incCountStep (s : Cpu) (h : Live s) :
    step incCount s =
      let v := s.mem.readSize .q (s.regs.get .rdi)
      next {s with
        mem := s.mem.writeSize .q (s.regs.get .rdi) (v + 1)
        flags := Flags.inc .q v s.flags} 3 := by
  have ht := incMem s {base := some .rdi} 3 h rfl
  have eq : (addr 3 : Val) = 3 := rfl
  simpa only [incCount, qmem, Ea.addr, Ea.offset, addZero, Bool.false_eq_true, ite_false, eq] using ht

theorem readN_keep {s t : Mem} {p n : Nat} (hf : Fits p n)
    (h : ∀ q, Within p n q → t.read q = s.read q) :
    t.readN (addr p) n = s.readN (addr p) n := by
  apply Mem.readN_congr
  intro i hi
  rw [← BitVec.ofNat_add]
  exact h _ (byte_within hf hi)

theorem readSize_keep {s t : Mem} {p : Nat} {sz : Size} (hf : Fits p sz.bytes)
    (h : ∀ q, Within p sz.bytes q → t.read q = s.read q) :
    t.readSize sz (addr p) = s.readSize sz (addr p) :=
  readN_keep hf h

theorem disjointSlice {p n base bytes : Nat} {q : Lantern.Reference.Address} (hl : base ≤ p)
    (hr : p + n ≤ base + bytes) (hq : Within p n q) : Within base bytes q := by
  unfold Within at hq ⊢
  omega

theorem partialWrite {m : Memory} {a : Args} {offset : Nat} (hw : offset + 8 ≤ histogramBytes)
    {q : Lantern.Reference.Address} (hq : Within (a.histogram + offset) 8 q) : MetricsObserve.writable m a q := by
  exact disjointSlice (base := a.histogram) (bytes := histogramBytes) (by omega) (by omega) hq

structure Started (e : Env) (m : Memory) (a : Args) where
  cpu : Cpu
  countMem : Mem
  countWrite : WordWrite m countMem.read a.histogram (wrapAdd (decode m a.histogram) 1)
  sumWrite : WordWrite countMem.read cpu.mem.read (a.histogram + 8)
    (wrapAdd (decode m (a.histogram + 8)) (decode m a.value))
  walk : Walk e e.cpu cpu
    ([(0, loadId), (3, loadValue), (6, incCount), (9, addSum)].map
      fun (off, i) => instrPair e.base off i)
    (preFootprint a |>.take 6)
  pc : cpu.rip = e.base + addr 13
  live : Live cpu
  code : bytesLoaded (linkedCode e.base a) e.base cpu.mem
  preserved : Preserved e.cpu cpu
  selector : cpu.regs.get .rsi = addr a.boundSet.selector
  value : cpu.regs.get .rdx = addr (sample m a)
  frame : ∀ q, ¬MetricsObserve.writable m a q → cpu.mem.read q = m q

theorem start (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Started e m a) := by
  rcases ha with ⟨hm, h⟩
  have hc : bytesLoaded (linkedCode e.base a) e.base e.cpu.mem := hm.loaded ▸ h.loaded
  have hp0 : e.cpu.rip = e.base + addr 0 := by rw [h.pc, hm.offset]
  have hm0 : e.cpu.mem.read = m := funext h.memory
  have p0 := h.argValues 0 (by simp [argsList])
  have p1 := h.argValues 1 (by simp [argsList])
  have p2 := h.argValues 2 (by simp [argsList])
  change e.cpu.regs.get .rdi = addr a.histogram at p0
  change e.cpu.regs.get .rsi = addr a.selector at p1
  change e.cpu.regs.get .rdx = addr a.value at p2
  have fcount : Fits a.histogram 8 := by
    have hf := he.histogramFits
    change a.histogram + 112 ≤ 2 ^ 64 at hf
    unfold Fits; omega
  have fsum : Fits (a.histogram + 8) 8 := by
    have hf := he.histogramFits
    change a.histogram + 112 ≤ 2 ^ 64 at hf
    unfold Fits; omega
  let s1 := next (put e.cpu .rsi (addr a.boundSet.selector)) 3
  let s2 := next (put s1 .rdx (addr (sample m a))) 3
  have h1 : step loadId e.cpu = s1 := by
    rw [load e.cpu .rsi .rsi 0 3 h.live, p1]
    change next (put e.cpu .rsi (e.cpu.mem.readSize .q (addr a.selector + (0 : Val)))) 3 = s1
    have hz := addZero (addr a.selector)
    rw [hz]
    have hread := readWord e.cpu.mem a.selector he.selectorFits
    rw [hm0] at hread
    rw [hread]
    have hd : (decode m a.selector).toBitVec = addr a.boundSet.selector := by
      apply BitVec.eq_of_toNat_eq
      have hs : a.boundSet.selector < 2 ^ 64 := by cases a.boundSet <;> decide
      change (decode m a.selector).toNat = (addr a.boundSet.selector).toNat
      rw [decode_nat, he.selector, addr_exact hs]
    rw [hd]
  have h2 : step loadValue s1 = s2 := by
    rw [load s1 .rdx .rdx 0 3 (show Live s1 from h.live)]
    change next (put s1 .rdx (s1.mem.readSize .q (s1.regs.get .rdx + 0))) 3 = _
    have hs : s1.regs.get .rdx = addr a.value := by simpa [s1, regs_set_ne] using p2
    change next (put s1 .rdx (e.cpu.mem.readSize .q (s1.regs.get .rdx + 0))) 3 = _
    have hread := readWord e.cpu.mem a.value he.valueFits
    rw [hm0] at hread
    rw [hs, addZero (addr a.value), hread, ← sampleBits]
  let afterCount := e.cpu.mem.writeSize .q (addr a.histogram) (wrapAdd (decode m a.histogram) 1).toBitVec
  let afterSum := afterCount.writeSize .q (addr (a.histogram + 8))
    (wrapAdd (decode m (a.histogram + 8)) (decode m a.value)).toBitVec
  let s3 := next {s2 with
    mem := afterCount
    flags := Flags.inc .q (decode m a.histogram).toBitVec s2.flags} 3
  let s4 := next {s3 with
    mem := afterSum
    flags := Flags.add .q (decode m (a.histogram + 8)).toBitVec (decode m a.value).toBitVec s3.flags} 4
  have hrd : s2.regs.get .rdi = addr a.histogram := by simpa [s2, s1, regs_set_ne] using p0
  have h3 : step incCount s2 = s3 := by
    rw [incCountStep s2 (show Live s2 from h.live), hrd]
    change (next {s2 with
      mem := e.cpu.mem.writeSize .q (addr a.histogram) (e.cpu.mem.readSize .q (addr a.histogram) + 1)
      flags := Flags.inc .q (e.cpu.mem.readSize .q (addr a.histogram)) s2.flags} 3) = s3
    rw [readWord _ _ fcount, hm0]
    unfold s3 afterCount
    rw [bits_add]
    rfl
  have wc : WordWrite m afterCount.read a.histogram (wrapAdd (decode m a.histogram) 1) := by
    have hw := writeWord e.cpu.mem a.histogram (wrapAdd (decode m a.histogram) 1) fcount
    rw [hm0] at hw
    exact hw
  have keepSum : afterCount.readSize .q (addr (a.histogram + 8)) =
      e.cpu.mem.readSize .q (addr (a.histogram + 8)) := by
    apply readSize_keep fsum
    intro q hq
    rw [h.memory q]
    exact wc.outside q (fun hq' => disjoint (Or.inl (Nat.le_refl _)) hq' hq)
  have h4 : step addSum s3 = s4 := by
    rw [addMem s3 h.live]
    change (next {s3 with
      mem := afterCount.writeSize .q (s2.regs.get .rdi + 8)
        (afterCount.readSize .q (s2.regs.get .rdi + 8) + addr (sample m a))
      flags := Flags.add .q (afterCount.readSize .q (s2.regs.get .rdi + 8)) (addr (sample m a))
        s3.flags} 4) = s4
    rw [hrd, ← show addr 8 = (8 : Val) from rfl, ← BitVec.ofNat_add, keepSum, readWord _ _ fsum, hm0]
    unfold s4 afterSum
    rw [bits_add, sampleBits]
  have ws : WordWrite afterCount.read afterSum.read (a.histogram + 8)
      (wrapAdd (decode m (a.histogram + 8)) (decode m a.value)) :=
    writeWord _ _ _ fsum
  have hp3 : s1.rip = e.base + addr 3 := addPC hp0
  have hp6 : s2.rip = e.base + addr 6 := addPC hp3
  have hp9 : s3.rip = e.base + addr 9 := addPC hp6
  have hp13 : s4.rip = e.base + addr 13 := addPC hp9
  have hs1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by simp [s1, regs_set_ne]
  have hs2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by simp [s2, regs_set_ne, hs1]
  have hc3 : bytesLoaded (linkedCode e.base a) e.base afterCount := by
    apply keptCode (show admitted e m a from ⟨hm, h⟩) fcount _ hc
    intro q hq
    exact partialWrite (offset := 0) (by decide) (by simpa using hq)
  have hc4 : bytesLoaded (linkedCode e.base a) e.base afterSum := by
    apply keptCode (show admitted e m a from ⟨hm, h⟩) fsum _ hc3
    intro q hq
    exact partialWrite (offset := 8) (by decide) hq
  have a0 : accessOf loadId e.cpu = [readAccess (addr a.selector)] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, p1]
  have a1 : accessOf loadValue s1 = [readAccess (addr a.value)] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, s1, regs_set_ne, p2]
  have a2 : accessOf incCount s2 = [readAccess (addr a.histogram), writeAccess (addr a.histogram)] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, hrd]
  have a3 : accessOf addSum s3 =
      [readAccess (addr (a.histogram + 8)), writeAccess (addr (a.histogram + 8))] := by
    have h3' : s3.regs.get .rdi = addr a.histogram := hrd
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, h3',
      ← show addr 8 = (8 : Val) from rfl, ← BitVec.ofNat_add]
  have w1 := Walk.one (s := e.cpu) (t := s1) (off := 0) hm hc hp0 (rfl : instructions e.base a 0 = some loadId)
    (by decide) h.live h1 a0 rfl
  have w2 := Walk.one (s := s1) (t := s2) (off := 3) hm hc hp3 (rfl : instructions e.base a 3 = some loadValue)
    (by decide) h.live h2 a1 hs1
  have w3 := Walk.one (s := s2) (t := s3) (off := 6) hm hc hp6 (rfl : instructions e.base a 6 = some incCount)
    (by decide) h.live h3 a2 hs2
  have w4 := Walk.one (s := s3) (t := s4) (off := 9) hm hc3 hp9 (rfl : instructions e.base a 9 = some addSum)
    (by decide) h.live h4 a3 hs2
  have hregs : ∀ r, r ∉ [.rax, .rsi, .rdx, .rcx, .r8] →
      s4.regs.get r = e.cpu.regs.get r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    change ((e.cpu.regs.set .rsi (addr a.boundSet.selector)).set .rdx (addr (sample m a))).get r = _
    rw [regs_set_ne _ _ _ (Ne.symm hr.2.2.1), regs_set_ne _ _ _ (Ne.symm hr.2.1)]
  have hfloat : floatingState s4 = floatingState e.cpu := by simp only [floatingState, s4, s3, s2, s1, next, put]
  have hdf : s4.flags.df = e.cpu.flags.df := by simp only [s4, s3, s2, s1, next, put, Flags.add, Flags.inc, Flags.fromResult]
  have hkeep : Preserved e.cpu s4 := ⟨hregs, hfloat, hdf⟩
  refine ⟨⟨s4, afterCount, wc, ws, ?_, hp13, h.live, hc4, hkeep, ?_, ?_, ?_⟩⟩
  · exact ((w1.append w2).append w3).append w4
  · simp [s4, s3, s2, s1, regs_set_ne, regs_set_same]
  · simp [s4, s3, s2, regs_set_same]
  · intro q hq
    change afterSum.read q = _
    rw [ws.outside q (fun hi => hq (partialWrite (offset := 8) (by decide) hi))]
    exact wc.outside q (fun hi => hq (partialWrite (offset := 0) (by decide) (by simpa using hi)))

end Lantern.Proofs.X86_64.lantern_metrics_observe

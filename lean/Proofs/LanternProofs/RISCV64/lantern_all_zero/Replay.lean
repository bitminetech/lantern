import LanternProofs.RISCV64.lantern_all_zero.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_all_zero

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AllZero
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false


theorem wordIn {a : Nat} {i : Nat} (hf : Fits a 8) (hi : i < 8) : Within a 8 (addr a + addr i) := by
  simpa only [Nat.add_zero] using addr_within_sub hf (off := 0) (by decide) hi

theorem ramOfBytes (a : Nat) (hf : Fits a 8) (h : ∀ p, Within a 8 p → RAMWindow p 1) :
    RAMWindow (addr a) 8 := by
  have hlo := h _ (by simpa only [BitVec.add_zero] using wordIn hf (i := 0) (by decide))
  have hhi := h _ (wordIn hf (i := 7) (by decide))
  have hh : (addr a + addr 7).toNat = (addr a).toNat + 7 := by
    unfold Fits at hf
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hlo.1, by have h' := hhi.2; rw [hh] at h'; omega⟩

variable {canRead : Addr → Nat → Bool}

theorem keepImage {b a : Addr} {m : Memory} (h : Placed canRead b m)
    (ha : Fits a.toNat 8) (v : Addr)
    (hd : ∀ q, Within a.toNat 8 q → ¬Within b.toNat 52 q) :
    Placed canRead b (store64Mem m a v) := by
  refine ⟨h.window, h.aligned, (fun j hj => ?_), h.mapped⟩
  have haddr : addr a.toNat = a := by simp [addr]
  rw [← haddr, store64Mem_outside _ _ _ ha _ ?_, h.loaded j hj]
  intro hda
  have hcode := pcNat h hj
  exact hd _ hda (by unfold Within; rw [hcode]; omega)

theorem advanceAt {s : CPU} {base : Addr} {i : Nat} (h : s.pc = base + addr i) (n : Nat) :
    (cpuAdvance s n).pc = base + addr (i + n) := by rw [cpuAdvance_pc, h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem putOther (s : CPU) (bytes : Nat) (rd r : Reg) (v : Addr) (h : r ≠ rd) :
    (cpuPut (cpuAdvance s bytes) rd v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr : r = 0
  · subst r; rfl
  · have hz : r ≠ 0#5 := hr
    simp [hz, h]

theorem putSelf (s : CPU) (bytes : Nat) (rd : Reg) (v : Addr) (h : rd ≠ 0) :
    (cpuPut (cpuAdvance s bytes) rd v).reg rd = v := by
  have hz : rd ≠ 0#5 := h
  rw [cpuPut_reg]
  simp [hz]

structure Cursor (canRead : Addr → Nat → Bool) (base : Addr) (off : Nat) where
  m : SailMachine
  s : CPU
  board : ScalarBoard m
  agree : Agrees canRead m s
  placed : Placed canRead base s.mem
  pc : s.pc = base + addr off

structure Transition {base : Addr} {off off' : Nat}
    (cur : Cursor canRead base off) (i : instruction) where
  next : Cursor canRead base off'
  cpu : next.s = cpuStep cur.s i
  retired : stepScalar.run cur.m = .ok (some i) next.m
  system : SystemRegistersAgree cur.m next.m

theorem transition32 {b : Addr} {o o' : Nat} (cur : Cursor canRead b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 4 ≤ 52) (wide : isRVC (half o) = false)
    (hd : Dec32 cur.m o i) (rt : Retired canRead cur.m cur.s 4 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed canRead b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step32 cur.agree cur.board cur.placed o he hr cur.pc i wide hd hret, hsys⟩⟩

def row (e : Env) (off : Nat) (ac : List DataAccess := []) : Event :=
  ⟨e.base + addr off, e.cpu.reg 2#5, ac, none⟩

private def startEvents (e : Env) (a : Args) : List Event :=
  [row e 0 [⟨false, addr a.length, 8⟩], row e 4]

private def oneEvents (e : Env) (p : Nat) : List Event :=
  [row e 8, row e 12 [⟨false, addr p, 1⟩], row e 16, row e 20, row e 24, row e 28]

private def scanEvents (e : Env) (p : Nat) : Nat → List Event
  | 0 => []
  | k+1 => scanEvents e p k ++ oneEvents e (p+k)

private def flagEvents (e : Env) : List Event := [row e 8, row e 32]
private def storeEvents (e : Env) (a : Args) : List Event :=
  [row e 36 [⟨true, addr a.out, 8⟩], row e 40, row e 44, row e 48]

def events (e : Env) (a : Args) (n : Nat) : List Event :=
  (startEvents e a ++ scanEvents e a.bytes n) ++ (flagEvents e ++ storeEvents e a)

private structure Segment (e : Env) {o o' : Nat}
    (c : Cursor e.canRead e.base o) (events : List Event) (t : Cursor e.canRead e.base o') : Prop where
  run : ∀ m s tail, SailWalk e.canRead t.m t.s m s tail →
    SailWalk e.canRead c.m c.s m s (events ++ tail)
  sys : SystemRegistersAgree c.m t.m

private theorem Segment.nil (e : Env) {o : Nat} (c : Cursor e.canRead e.base o) :
    Segment e c [] c := ⟨fun _ _ _ h => h, fun _ _ => rfl⟩

private theorem Segment.append {e : Env} {o o' o'' : Nat}
    {s : Cursor e.canRead e.base o} {t : Cursor e.canRead e.base o'}
    {u : Cursor e.canRead e.base o''} {xs ys : List Event}
    (a : Segment e s xs t) (b : Segment e t ys u) : Segment e s (xs ++ ys) u := by
  refine ⟨?_, a.sys.trans b.sys⟩
  intro m s' tail h
  rw [List.append_assoc]
  exact a.run _ _ _ (b.run _ _ _ h)

private theorem Transition.segment {e : Env} {o o' : Nat} {c : Cursor e.canRead e.base o}
    {i : instruction} (t : Transition (off' := o') c i) (hn : isRetIns i = false)
    (hs : c.s.reg 2#5 = e.cpu.reg 2#5) (ac : List DataAccess) (ha : accesses c.s i = ac) :
    Segment e c [row e o ac] t.next := by
  refine ⟨?_, t.system⟩
  intro m s tail walk
  have hw := GenericSailWalk.step hn t.retired t.cpu t.next.agree walk
  rw [c.pc, hs, ha] at hw
  exact hw

private theorem Transitions3 {e : Env} {o o' o'' o''' : Nat}
    {s : Cursor e.canRead e.base o} {t : Cursor e.canRead e.base o'}
    {u : Cursor e.canRead e.base o''} {v : Cursor e.canRead e.base o'''}
    {x y z : Event} (a : Segment e s [x] t) (b : Segment e t [y] u)
    (c : Segment e u [z] v) : Segment e s [x,y,z] v :=
  a.append (b.append c)

private def Preserved (e : Env) (s : CPU) : Prop :=
  ∀ j : Reg, j ≠ 5#5 → j ≠ 6#5 → j ≠ 10#5 → j ≠ 11#5 → s.reg j = e.cpu.reg j

private theorem Preserved.put {e : Env} {s : CPU} (h : Preserved e s)
    (rd : Reg) (v : Addr) (hm : rd = 5#5 ∨ rd = 6#5 ∨ rd = 10#5 ∨ rd = 11#5) :
    Preserved e (cpuPut (cpuAdvance s 4) rd v) := by
  intro r h5 h6 h10 h11
  rw [putOther _ _ _ _ _ (by rcases hm with rfl | rfl | rfl | rfl <;> assumption)]
  exact h _ h5 h6 h10 h11

private theorem Preserved.sp {e : Env} {s : CPU} (h : Preserved e s) :
    s.reg 2#5 = e.cpu.reg 2#5 :=
  h 2#5 (by decide) (by decide) (by decide) (by decide)

private theorem Preserved.ra {e : Env} {s : CPU} (h : Preserved e s) :
    s.reg 1#5 = e.cpu.reg 1#5 :=
  h 1#5 (by decide) (by decide) (by decide) (by decide)

private theorem Preserved.output {e : Env} {s : CPU} (h : Preserved e s) :
    s.reg 12#5 = e.cpu.reg 12#5 :=
  h 12#5 (by decide) (by decide) (by decide) (by decide)

private structure Scan (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (k : Nat) (s : CPU) : Prop where
  mem : s.mem = e.cpu.mem
  carry : Preserved e s
  ptr : s.reg 10#5 = addr (a.bytes + k)
  remain : s.reg 11#5 = addr (count m a - k)
  acc : s.reg 6#5 = (accumulated m a.bytes k).zeroExtend 64

private theorem pcEven {b : Addr} {o : Nat} (c : Cursor canRead b o)
    (ho : o < 52) (he : o % 2 = 0) : c.s.pc.toNat % 2 = 0 := by
  rw [c.pc, pcNat c.placed ho]
  have ha := c.placed.aligned
  omega

private theorem regZero (s : CPU) : s.reg 0#5 = 0#64 := rfl

private theorem ptrAligned {n : Nat} (hf : Fits n 8) (ha : n % 8 = 0) :
    (addr n).toNat % 8 = 0 := by
  unfold Fits at hf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  exact ha

private theorem plain {b : Addr} {o : Nat} (c : Cursor canRead b o)
    (i : instruction) (rd : Reg) (v : Addr) (he : o % 2 = 0) (hr : o + 4 ≤ 52)
    (wide : isRVC (half o) = false) (hd : Dec32 c.m o i)
    (rt : Retired canRead c.m c.s 4 i)
    (hs : cpuStep c.s i = cpuPut (cpuAdvance c.s 4) rd v) :
    ∃ t : Transition (off' := o+4) c i, t.next.s = cpuPut (cpuAdvance c.s 4) rd v := by
  have hpc : (cpuStep c.s i).pc = b + addr (o+4) := by
    rw [hs, cpuPut_pc]
    exact advanceAt c.pc _
  have hpl : Placed canRead b (cpuStep c.s i).mem := by
    rw [hs, cpuPut_mem, cpuAdvance_mem]
    exact c.placed
  obtain ⟨t⟩ := transition32 c i he hr wide hd rt hpc hpl
  exact ⟨t, t.cpu.trans hs⟩

private theorem zeroExtOr (x y : BitVec 8) :
    x.zeroExtend 64 ||| y.zeroExtend 64 = (x ||| y).zeroExtend 64 := by
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_or]

private theorem initScan (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    (initial : Cursor e.canRead e.base 0) (hs : initial.s = e.cpu) :
    ∃ c : Cursor e.canRead e.base 8, Segment e initial (startEvents e a) c ∧ Scan e m a 0 c.s := by
  have hlen : initial.s.reg 11#5 = addr a.length := hs ▸ ha.argRegs 1 (by change 1 < 3; decide)
  have hptr : initial.s.reg 10#5 = addr a.bytes := hs ▸ ha.argRegs 0 (by change 0 < 3; decide)
  have hr (q) (hq : Within a.length 8 q) : e.canRead q 1 = true := ha.readPerm _ (.inl hq)
  have hread : canReadSpan e.canRead (initial.s.reg 11) 8 = true := by
    change canReadSpan e.canRead (initial.s.reg 11#5) 8 = true
    rw [hlen]
    exact bytePermissions (fun j hj => hr _ (wordIn he.lenFits hj))
  have hWin : RAMWindow (initial.s.reg 11) 8 := by
    change RAMWindow (initial.s.reg 11#5) 8
    rw [hlen]
    exact ramOfBytes _ he.lenFits (fun q hq => hm.dataRAM _ (hr q hq))
  have hAl : (initial.s.reg 11).toNat % 8 = 0 := by
    change (initial.s.reg 11#5).toNat % 8 = 0
    rw [hlen]
    exact ptrAligned he.lenFits he.lenAligned
  have hCount : read64Mem initial.s.mem (initial.s.reg 11#5) = addr (count m a) := by
    rw [hlen, hs, show e.cpu.mem = m from funext ha.memory]
    exact read64Mem_eq_ofNat_u64At _ _ he.lenFits
  have h₁ : cpuStep initial.s iLength = cpuPut (cpuAdvance initial.s 4) 11#5 (addr (count m a)) := by
    change cpuPut (cpuAdvance initial.s 4) 11#5 (read64Mem initial.s.mem (initial.s.reg 11#5 + 0#64)) = _
    rw [BitVec.add_zero, hCount]
  obtain ⟨t₁, s₁⟩ := plain initial iLength 11#5 _ (by decide) (by decide) (by decide)
    (decode0 _ initial.board) (retireLength _ _ initial.agree initial.board hWin hAl hread) h₁
  have h₂ : cpuStep t₁.next.s iInit = cpuPut (cpuAdvance t₁.next.s 4) 6#5 0#64 := by
    change cpuPut (cpuAdvance t₁.next.s 4) 6#5 (t₁.next.s.reg 0#5 + 0#64) = _
    rw [regZero, BitVec.add_zero]
  obtain ⟨t₂, s₂⟩ := plain t₁.next iInit 6#5 0#64 (by decide) (by decide) (by decide)
    (decode4 _ t₁.next.board) (retireAddi _ _ t₁.next.agree t₁.next.board 6 0 0) h₂
  have hBase : Preserved e initial.s := fun _ _ _ _ _ => by rw [hs]
  have hc₁ : Preserved e t₁.next.s := s₁.symm ▸ hBase.put _ _ (by decide)
  have hc₂ : Preserved e t₂.next.s := s₂.symm ▸ hc₁.put _ _ (by decide)
  have ha₀ : accesses initial.s iLength = [⟨false, addr a.length, 8⟩] := by
    change [DataAccess.mk false (initial.s.reg 11#5 + 0#64) 8] = _
    rw [BitVec.add_zero, hlen]
  have f₁ := t₁.segment (by decide) hBase.sp _ ha₀
  have f₂ := t₂.segment (by decide) hc₁.sp [] rfl
  refine ⟨t₂.next, f₁.append f₂, ⟨?_, hc₂, ?_, ?_, ?_⟩⟩
  · rw [s₂, cpuPut_mem, cpuAdvance_mem, s₁, cpuPut_mem, cpuAdvance_mem, hs]
  · rw [s₂, putOther _ _ _ _ _ (by decide), s₁, putOther _ _ _ _ _ (by decide), hptr, Nat.add_zero]
  · rw [s₂, putOther _ _ _ _ _ (by decide), s₁, putSelf _ _ _ _ (by decide), Nat.sub_zero]
  · rw [s₂, putSelf _ _ _ _ (by decide)]
    rfl

private theorem testCpu (s : CPU) : cpuStep s iTest =
    if s.reg 11#5 = s.reg 0#5 then { s with pc := s.pc + 24#64 } else cpuAdvance s 4 := rfl

private theorem testStep (e : Env) (c : Cursor e.canRead e.base 8) (out : Nat)
    (hp : (cpuStep c.s iTest).pc = e.base + addr out) :
    ∃ t : Transition (off' := out) c iTest, t.next.s.regs = c.s.regs ∧ t.next.s.mem = c.s.mem := by
  have rt := retireBeq _ _ c.agree c.board 11 0 24 (by decide) (pcEven c (by decide) (by decide))
  have hm : (cpuStep c.s iTest).mem = c.s.mem := by
    rw [testCpu]
    split <;> rfl
  obtain ⟨t⟩ := transition32 c iTest (by decide) (by decide) (by decide)
    (decode8 _ c.board) rt hp (hm.symm ▸ c.placed)
  refine ⟨t, ?_, t.cpu.symm ▸ hm⟩
  rw [t.cpu, testCpu]
  split <;> rfl

private theorem regsOf (s t : CPU) (h : s.regs = t.regs) (j : Reg) : s.reg j = t.reg j := by
  simp only [CPU.reg, h]

private theorem advanceAddr (p : Nat) : addr p + 1#64 = addr (p+1) := by
  change BitVec.ofNat 64 p + BitVec.ofNat 64 1 = BitVec.ofNat 64 (p+1)
  rw [BitVec.ofNat_add]

private theorem remainingAddr {n k : Nat} (hk : k < n) :
    addr (n-k) + 0xffffffffffffffff#64 = addr (n-(k+1)) := by
  have h : n - k = n - (k+1) + 1 := by omega
  rw [h, ← advanceAddr]
  bv_omega

private theorem backCpu (s : CPU) : cpuStep s iBack =
    { s with pc := s.pc + (2097132#21).signExtend 64 } := rfl

private theorem oneScan (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    {k : Nat} (hk : k < count m a) (c : Cursor e.canRead e.base 8) (h : Scan e m a k c.s) :
    ∃ next : Cursor e.canRead e.base 8,
      Segment e c (oneEvents e (a.bytes+k)) next ∧ Scan e m a (k+1) next.s := by
  have hLt : count m a - k < 2^64 := by
    have hc := (read64Mem m (addr a.length)).isLt
    rw [read64Mem_eq_u64At _ _ he.lenFits] at hc
    change count m a < _ at hc
    omega
  have hne : c.s.reg 11#5 ≠ 0#64 := by
    rw [h.remain]
    intro hz
    have hz' := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt] at hz'
    change _ = 0 at hz'
    omega
  have ht : (cpuStep c.s iTest).pc = e.base + addr 12 := by
    rw [testCpu, regZero, ite_eq_right hne]
    exact advanceAt c.pc 4
  obtain ⟨t₁, r₁, m₁⟩ := testStep e c 12 ht
  have ptr₁ : t₁.next.s.reg 10#5 = addr (a.bytes+k) := (regsOf _ _ r₁ _).trans h.ptr
  have byteReadable : readable m a (addr (a.bytes+k)) := by
    have hf := he.bytesFits
    unfold Fits at hf
    apply Or.inr
    unfold Within
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.bytes + k < 2^64)]
    omega
  have allowed := ha.readPerm _ byteReadable
  have hWin : RAMWindow (t₁.next.s.reg 10) 1 := by
    change RAMWindow (t₁.next.s.reg 10#5) 1
    rw [ptr₁]
    exact hm.dataRAM _ allowed
  have hRead : canReadSpan e.canRead (t₁.next.s.reg 10) 1 = true := by
    change canReadSpan e.canRead (t₁.next.s.reg 10#5) 1 = true
    rw [ptr₁]
    simp [canReadSpan, allowed]
  let b := m (addr (a.bytes+k))
  have hByte : cpuStep t₁.next.s iByte = cpuPut (cpuAdvance t₁.next.s 4) 5#5 (b.zeroExtend 64) := by
    change cpuPut (cpuAdvance t₁.next.s 4) 5#5 ((t₁.next.s.mem (t₁.next.s.reg 10#5 + 0#64)).zeroExtend 64) = _
    rw [BitVec.add_zero, ptr₁, m₁, h.mem, ha.memory]
  obtain ⟨t₂, s₂⟩ := plain t₁.next iByte 5#5 _ (by decide) (by decide) (by decide)
    (decode12 _ t₁.next.board) (retireByte _ _ t₁.next.agree t₁.next.board hWin hRead) hByte
  let v := (accumulated m a.bytes (k+1)).zeroExtend 64
  have hOr : cpuStep t₂.next.s iOr = cpuPut (cpuAdvance t₂.next.s 4) 6#5 v := by
    change cpuPut (cpuAdvance t₂.next.s 4) 6#5 (t₂.next.s.reg 6#5 ||| t₂.next.s.reg 5#5) = _
    rw [s₂, putOther _ _ _ _ _ (by decide), putSelf _ _ _ _ (by decide), regsOf _ _ r₁, h.acc, zeroExtOr]
    rfl
  obtain ⟨t₃, s₃⟩ := plain t₂.next iOr 6#5 _ (by decide) (by decide) (by decide)
    (decode16 _ t₂.next.board) (retireOr _ _ t₂.next.agree t₂.next.board) hOr
  have hAdvance : cpuStep t₃.next.s iAdvance =
      cpuPut (cpuAdvance t₃.next.s 4) 10#5 (addr (a.bytes+k+1)) := by
    change cpuPut (cpuAdvance t₃.next.s 4) 10#5 (t₃.next.s.reg 10#5 + 1#64) = _
    rw [s₃, putOther _ _ _ _ _ (by decide), s₂, putOther _ _ _ _ _ (by decide), ptr₁, advanceAddr]
  obtain ⟨t₄, s₄⟩ := plain t₃.next iAdvance 10#5 _ (by decide) (by decide) (by decide)
    (decode20 _ t₃.next.board) (retireAddi _ _ t₃.next.agree t₃.next.board 10 10 1) hAdvance
  have hDec : cpuStep t₄.next.s iDec =
      cpuPut (cpuAdvance t₄.next.s 4) 11#5 (addr (count m a - (k+1))) := by
    change cpuPut (cpuAdvance t₄.next.s 4) 11#5 (t₄.next.s.reg 11#5 + 0xffffffffffffffff#64) = _
    rw [s₄, putOther _ _ _ _ _ (by decide), s₃, putOther _ _ _ _ _ (by decide),
      s₂, putOther _ _ _ _ _ (by decide), regsOf _ _ r₁, h.remain, remainingAddr hk]
  obtain ⟨t₅, s₅⟩ := plain t₄.next iDec 11#5 _ (by decide) (by decide) (by decide)
    (decode24 _ t₄.next.board) (retireAddi _ _ t₄.next.agree t₄.next.board 11 11 (-1)) hDec
  have hb : (cpuStep t₅.next.s iBack).pc = e.base + addr 8 := by
    change t₅.next.s.pc + (2097132#21).signExtend 64 = _
    rw [t₅.next.pc, BitVec.add_assoc]
    rfl
  have hpBack : Placed e.canRead e.base (cpuStep t₅.next.s iBack).mem := by
    rw [backCpu]
    exact t₅.next.placed
  obtain ⟨t₆⟩ := transition32 (o' := 8) t₅.next iBack (by decide) (by decide) (by decide)
    (decode28 _ t₅.next.board)
    (retireBack _ _ t₅.next.agree t₅.next.board (pcEven _ (by decide) (by decide)))
    hb hpBack
  have r₆ : t₆.next.s.regs = t₅.next.s.regs := by rw [t₆.cpu, backCpu]
  have m₆ : t₆.next.s.mem = t₅.next.s.mem := by rw [t₆.cpu, backCpu]
  have hc₁ : Preserved e t₁.next.s := fun j h₅ h₆ h₁₀ h₁₁ =>
    (regsOf _ _ r₁ _).trans (h.carry j h₅ h₆ h₁₀ h₁₁)
  have hc₂ : Preserved e t₂.next.s := s₂.symm ▸ hc₁.put _ _ (by decide)
  have hc₃ : Preserved e t₃.next.s := s₃.symm ▸ hc₂.put _ _ (by decide)
  have hc₄ : Preserved e t₄.next.s := s₄.symm ▸ hc₃.put _ _ (by decide)
  have hc₅ : Preserved e t₅.next.s := s₅.symm ▸ hc₄.put _ _ (by decide)
  have ha₁ : accesses t₁.next.s iByte = [⟨false, addr (a.bytes+k), 1⟩] := by
    change [DataAccess.mk false (t₁.next.s.reg 10#5 + 0#64) 1] = _
    rw [BitVec.add_zero, ptr₁]
  have f₁ := t₁.segment (by decide) h.carry.sp [] rfl
  have f₂ := t₂.segment (by decide) hc₁.sp _ ha₁
  have f₃ := t₃.segment (by decide) hc₂.sp [] rfl
  have f₄ := t₄.segment (by decide) hc₃.sp [] rfl
  have f₅ := t₅.segment (by decide) hc₄.sp [] rfl
  have f₆ := t₆.segment (by decide) hc₅.sp [] rfl
  refine ⟨t₆.next, (Transitions3 f₁ f₂ f₃).append (Transitions3 f₄ f₅ f₆), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [m₆, s₅, s₄, s₃, s₂, cpuPut_mem, cpuAdvance_mem, m₁, h.mem]
  · exact fun r h₅ h₆ h₁₀ h₁₁ => (regsOf _ _ r₆ _).trans (hc₅ r h₅ h₆ h₁₀ h₁₁)
  · rw [regsOf _ _ r₆, s₅, putOther _ _ _ _ _ (by decide), s₄, putSelf _ _ _ _ (by decide), Nat.add_assoc]
  · rw [regsOf _ _ r₆, s₅, putSelf _ _ _ _ (by decide)]
  · rw [regsOf _ _ r₆, s₅, putOther _ _ _ _ _ (by decide), s₄, putOther _ _ _ _ _ (by decide),
      s₃, putSelf _ _ _ _ (by decide)]

private theorem scanPrefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    (initial : Cursor e.canRead e.base 8) (hs : Scan e m a 0 initial.s)
    (k : Nat) (hk : k ≤ count m a) :
    ∃ t : Cursor e.canRead e.base 8,
      Segment e initial (scanEvents e a.bytes k) t ∧ Scan e m a k t.s := by
  induction k with
  | zero => exact ⟨initial, Segment.nil e initial, hs⟩
  | succ k ih =>
    obtain ⟨u, fu, hu⟩ := ih (by omega)
    obtain ⟨v, fv, hv⟩ := oneScan e m a he hm ha (by omega) u hu
    exact ⟨v, fu.append fv, hv⟩


private theorem finishFlag (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (c : Cursor e.canRead e.base 8) (h : Scan e m a (count m a) c.s) :
    ∃ t : Cursor e.canRead e.base 36, Segment e c (flagEvents e) t ∧
      t.s.mem = e.cpu.mem ∧ Preserved e t.s ∧ t.s.reg 6#5 = addr (flag m a) := by
  have hz : c.s.reg 11#5 = 0#64 := by rw [h.remain, Nat.sub_self]
  have ht : (cpuStep c.s iTest).pc = e.base + addr 32 := by
    rw [testCpu, regZero, hz, ite_eq_left (show (0#64) = 0#64 from rfl)]
    change c.s.pc + 24#64 = _
    rw [c.pc, BitVec.add_assoc]
    rfl
  obtain ⟨t₁, r₁, m₁⟩ := testStep e c 32 ht
  have hRef : t₁.next.s.reg 6#5 = 0#64 ↔ allZeroBytes m a = true := by
    rw [regsOf _ _ r₁, h.acc, ← accumulated_ref]
    rw [← BitVec.toNat_inj, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    rw [← BitVec.toNat_inj]
    rfl
  have hFlag : cpuStep t₁.next.s iFlag = cpuPut (cpuAdvance t₁.next.s 4) 6#5 (addr (flag m a)) := by
    change cpuPut (cpuAdvance t₁.next.s 4) 6#5
      (if (t₁.next.s.reg 6#5).toNat < 1 then 1 else 0) = _
    have hziff : (t₁.next.s.reg 6#5).toNat < 1 ↔ t₁.next.s.reg 6#5 = 0#64 := by
      rw [← BitVec.toNat_inj]
      change _ < 1 ↔ _ = 0
      omega
    have hEq := hziff.trans hRef
    by_cases hf : allZeroBytes m a = true
    · rw [ite_eq_left (hEq.mpr hf)]
      simp [flag, hf]
    · rw [ite_eq_right (mt hEq.mp hf)]
      simp [flag, hf]
  obtain ⟨t₂, s₂⟩ := plain t₁.next iFlag 6#5 _ (by decide) (by decide) (by decide)
    (decode32 _ t₁.next.board) (retireFlag _ _ t₁.next.agree t₁.next.board) hFlag
  have hc₁ : Preserved e t₁.next.s := fun j h₅ h₆ h₁₀ h₁₁ =>
    (regsOf _ _ r₁ _).trans (h.carry j h₅ h₆ h₁₀ h₁₁)
  have hc₂ : Preserved e t₂.next.s := s₂.symm ▸ hc₁.put _ _ (by decide)
  have f₁ := t₁.segment (by decide) h.carry.sp [] rfl
  have f₂ := t₂.segment (by decide) hc₁.sp [] rfl
  refine ⟨t₂.next, f₁.append f₂, ?_, hc₂, ?_⟩
  · rw [s₂, cpuPut_mem, cpuAdvance_mem, m₁, h.mem]
  · rw [s₂, putSelf _ _ _ _ (by decide)]

private theorem finishStore (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    (c : Cursor e.canRead e.base 36) (hMem : c.s.mem = e.cpu.mem)
    (hc : Preserved e c.s) (hValue : c.s.reg 6#5 = addr (flag m a)) :
    ∃ f : Final, SailWalk e.canRead c.m c.s f.sail f.cpu (storeEvents e a) ∧
      Returned e f ∧ SystemRegistersAgree c.m f.sail ∧ f.cpu.reg 10#5 = 0#64 ∧
      f.cpu.reg 5#5 = 0#64 ∧
      f.cpu.mem = store64Mem e.cpu.mem (addr a.out) (addr (flag m a)) := by
  have hOut : c.s.reg 12#5 = addr a.out := hc.output.trans (ha.argRegs 2 (by change 2 < 3; decide))
  have hWin : RAMWindow (c.s.reg 12) 8 := by
    change RAMWindow (c.s.reg 12#5) 8
    rw [hOut]
    exact ramOfBytes _ he.outFits (fun q hq => hm.dataRAM _ (ha.writePerm _ hq).1)
  have hAligned : (c.s.reg 12).toNat % 8 = 0 := by
    change (c.s.reg 12#5).toNat % 8 = 0
    rw [hOut]
    exact ptrAligned he.outFits he.outAligned
  let written := store64Mem c.s.mem (addr a.out) (addr (flag m a))
  have hStore : cpuStep c.s iStore = { cpuAdvance c.s 4 with mem := written } := by
    change { cpuAdvance c.s 4 with
      mem := store64Mem c.s.mem (c.s.reg 12#5 + 0#64) (c.s.reg 6#5) } = _
    rw [BitVec.add_zero, hOut, hValue]
  have hAddr : (addr a.out).toNat = a.out := by
    have hf := he.outFits
    unfold Fits at hf
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
  have hPlace : Placed e.canRead e.base (cpuStep c.s iStore).mem := by
    rw [hStore]
    apply keepImage c.placed (by rw [hAddr]; exact he.outFits)
    rw [hAddr]
    intro q hq hi
    apply ha.dataApart q hq
    change Within e.base.toNat e.textBytes q
    rw [hm.size]
    exact hi
  have hp : (cpuStep c.s iStore).pc = e.base + addr 40 := by
    rw [hStore]
    exact advanceAt c.pc 4
  obtain ⟨t₁⟩ := transition32 (o' := 40) c iStore (by decide) (by decide) (by decide)
    (decode36 _ c.board) (retireStore _ _ c.agree c.board hWin hAligned) hp hPlace
  have s₁ := t₁.cpu.trans hStore
  have hc₁ : Preserved e t₁.next.s := by
    rw [s₁]
    exact hc
  have hClear : cpuStep t₁.next.s iClear = cpuPut (cpuAdvance t₁.next.s 4) 5#5 0#64 := by
    change cpuPut (cpuAdvance t₁.next.s 4) 5#5 (t₁.next.s.reg 0#5 + 0#64) = _
    rw [regZero, BitVec.add_zero]
  obtain ⟨t₂, s₂⟩ := plain t₁.next iClear 5#5 _ (by decide) (by decide) (by decide)
    (decode40 _ t₁.next.board) (retireAddi _ _ t₁.next.agree t₁.next.board 5 0 0) hClear
  have hc₂ : Preserved e t₂.next.s := s₂.symm ▸ hc₁.put _ _ (by decide)
  have hOK : cpuStep t₂.next.s iOK = cpuPut (cpuAdvance t₂.next.s 4) 10#5 0#64 := by
    change cpuPut (cpuAdvance t₂.next.s 4) 10#5 (t₂.next.s.reg 0#5 + 0#64) = _
    rw [regZero, BitVec.add_zero]
  obtain ⟨t₃, s₃⟩ := plain t₂.next iOK 10#5 _ (by decide) (by decide) (by decide)
    (decode44 _ t₂.next.board) (retireAddi _ _ t₂.next.agree t₂.next.board 10 0 0) hOK
  have hc₃ : Preserved e t₃.next.s := s₃.symm ▸ hc₂.put _ _ (by decide)
  have heven : (t₃.next.s.reg 1#5).toNat % 2 = 0 := by rw [hc₃.ra]; exact ha.raEven
  obtain ⟨fin, hret, _, hag, hSys⟩ := retireReturn _ _ t₃.next.agree t₃.next.board heven
  let sFinal := cpuStep t₃.next.s iRet
  have hLast : SailWalk e.canRead t₃.next.m t₃.next.s fin sFinal [row e 48] := by
    have hstep := step32 t₃.next.agree t₃.next.board t₃.next.placed 48 (by decide) (by decide)
      t₃.next.pc iRet (by decide) (decode48 _ t₃.next.board) hret
    have hw := GenericSailWalk.last (instRet := isRetIns) (dataAccessesAt := accesses)
      (cpuStep := cpuStep) (by decide : isRetIns iRet = true) hstep rfl hag
    rw [t₃.next.pc, hc₃.sp] at hw
    exact hw
  have hAccess : accesses c.s iStore = [⟨true, addr a.out, 8⟩] := by
    change [DataAccess.mk true (c.s.reg 12#5 + 0#64) 8] = _
    rw [BitVec.add_zero, hOut]
  have f₁ := t₁.segment (by decide) hc.sp _ hAccess
  have f₂ := t₂.segment (by decide) hc₁.sp [] rfl
  have f₃ := t₃.segment (by decide) hc₂.sp [] rfl
  have hFinalRegs : sFinal.regs = t₃.next.s.regs := rfl
  refine ⟨⟨fin, sFinal⟩, ?_, ⟨?_, ?_⟩, (f₁.sys.trans (f₂.sys.trans f₃.sys)).trans hSys, ?_, ?_, ?_⟩
  · exact ((f₁.append f₂).append f₃).run _ _ _ hLast
  · change (t₃.next.s.reg 1#5 + 0#64) &&& ~~~1#64 = e.cpu.reg 1
    rw [BitVec.add_zero, evenMask _ heven, hc₃.ra]
    rfl
  · intro j hj
    rw [regsOf _ _ hFinalRegs]
    apply hc₃
    all_goals
      simp [lp64dPreservedRegs] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [regsOf _ _ hFinalRegs, s₃, putSelf _ _ _ _ (by decide)]
  · rw [regsOf _ _ hFinalRegs, s₃, putOther _ _ _ _ _ (by decide),
      s₂, putSelf _ _ _ _ (by decide)]
  · change t₃.next.s.mem = _
    rw [s₃, cpuPut_mem, cpuAdvance_mem, s₂, cpuPut_mem, cpuAdvance_mem, s₁]
    change written = _
    dsimp only [written]
    rw [hMem]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) (f : Final) : Prop where
  walked : SailWalk e.canRead e.sail e.cpu f.sail f.cpu (events e a (count m a))
  returned : machine.returned e f
  status : f.cpu.reg 10#5 = 0#64
  memory : f.cpu.mem = store64Mem e.cpu.mem (addr a.out) (addr (flag m a))

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : ∃ f, Replay e m a f := by
  have hpc : e.cpu.pc = e.base + addr 0 := by rw [ha.2.pc, ha.1.entryOffset]
  let initial : Cursor e.canRead e.base 0 :=
    ⟨e.sail, e.cpu, ha.1.board ▸ ha.2.board, (show StateAgrees e.canRead e.sail e.cpu from ha.1.view ▸ ha.2.view), ha.1.placed ▸ ha.2.placed, hpc⟩
  obtain ⟨s, fs, si⟩ := initScan e m a he ha.1 ha.2 initial rfl
  obtain ⟨t, ft, ti⟩ := scanPrefix e m a he ha.1 ha.2 s si _ (Nat.le_refl _)
  obtain ⟨u, fu, um, uc, uf⟩ := finishFlag e m a t ti
  obtain ⟨f, hf, habi, hsys, hstat, hclear, hmem⟩ := finishStore e m a he ha.1 ha.2 u um uc uf
  exact ⟨f, (fs.append ft).run _ _ _ (fu.run _ _ _ hf),
    ⟨habi, (fs.sys.trans ft.sys).trans (fu.sys.trans hsys), hclear⟩, hstat, hmem⟩

theorem eventsCongr {e₁ e₂ : Env} (hb : e₁.base = e₂.base)
    (hs : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5) (a : Args) (n : Nat) :
    events e₁ a n = events e₂ a n := by
  have hrow : ∀ i ac, row e₁ i ac = row e₂ i ac := by
    intro i ac
    simp [row, hb, hs]
  have hscan : scanEvents e₁ a.bytes n = scanEvents e₂ a.bytes n := by
    induction n with
    | zero => rfl
    | succ k ih => simp [scanEvents, oneEvents, ih, hrow]
  simp [events, startEvents, flagEvents, storeEvents, hscan, hrow]

theorem eventsLength (e : Env) (a : Args) (n : Nat) : (events e a n).length = 6*n+8 := by
  have hscan : (scanEvents e a.bytes n).length = 6*n := by
    induction n with
    | zero => rfl
    | succ k ih => simp [scanEvents, oneEvents, ih, Nat.mul_succ]
  simp [events, hscan, startEvents, flagEvents, storeEvents]

theorem eventInvariants (e : Env) (a : Args) (n : Nat) (ev : Event) (h : ev ∈ events e a n) :
    ev.sp = e.cpu.reg 2#5 ∧ ev.target = none := by
  have hscan (ev : Event) (he : ev ∈ scanEvents e a.bytes n) :
      ev.sp = e.cpu.reg 2#5 ∧ ev.target = none := by
    clear h
    induction n with
    | zero => cases he
    | succ k ih =>
      rcases List.mem_append.mp he with he | he
      · exact ih he
      · simp [oneEvents] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp [startEvents] at h
      rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact hscan ev h
  · rcases List.mem_append.mp h with h | h
    · simp [flagEvents] at h
      rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · simp [storeEvents] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- All ordered leaf events stay inside the already checked 52-byte body. -/
theorem eventOffsets (e : Env) (a : Args) (n : Nat) (ev : Event) (h : ev ∈ events e a n) :
    ∃ off < 52, ev.pc = e.base + addr off := by
  have hscan (ev : Event) (he : ev ∈ scanEvents e a.bytes n) :
      ∃ off < 52, ev.pc = e.base + addr off := by
    clear h
    induction n with
    | zero => cases he
    | succ k ih =>
      rcases List.mem_append.mp he with he | he
      · exact ih he
      · simp [oneEvents] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨8, by decide, rfl⟩
        · exact ⟨12, by decide, rfl⟩
        · exact ⟨16, by decide, rfl⟩
        · exact ⟨20, by decide, rfl⟩
        · exact ⟨24, by decide, rfl⟩
        · exact ⟨28, by decide, rfl⟩
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · simp [startEvents] at h
      rcases h with rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨4, by decide, rfl⟩
    · exact hscan ev h
  · rcases List.mem_append.mp h with h | h
    · simp [flagEvents] at h
      rcases h with rfl | rfl
      · exact ⟨8, by decide, rfl⟩
      · exact ⟨32, by decide, rfl⟩
    · simp [storeEvents] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨36, by decide, rfl⟩
      · exact ⟨40, by decide, rfl⟩
      · exact ⟨44, by decide, rfl⟩
      · exact ⟨48, by decide, rfl⟩

theorem eventsAccess (e : Env) (a : Args) (n : Nat) :
    (events e a n).flatMap Event.accesses =
      ([⟨false, addr a.length, 8⟩] ++ (List.range n).map (fun k => ⟨false, addr (a.bytes+k), 1⟩))
      ++ [⟨true, addr a.out, 8⟩] := by
  have hscan : (scanEvents e a.bytes n).flatMap Event.accesses =
      (List.range n).map (fun k => ⟨false, addr (a.bytes+k), 1⟩) := by
    induction n with
    | zero => rfl
    | succ k ih => simp [scanEvents, oneEvents, row, ih, List.range_succ]
  simp [events, List.flatMap_append, hscan, startEvents, flagEvents, storeEvents, row]

end Lantern.Proofs.RISCV64.lantern_all_zero

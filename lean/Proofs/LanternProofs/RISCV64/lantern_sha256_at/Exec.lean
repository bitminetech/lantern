import LanternProofs.RISCV64.lantern_sha256_at.Observations

/-! Exact Sail execution of the scalar SHA-at wrapper around its linked SHA call. -/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sha256_at

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.Sha256At
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.CryptoCall
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_sha256_at.Decode
open Lantern.Proofs.RISCV64.lantern_sha256_at.Steps

abbrev Env := Lantern.Proofs.RISCV64.Contract.Env

def shaAddress (e : Env) : Addr := e.base + BitVec.ofNat 64 (shaOffset e.textBytes)

def callDisp (textBytes : Nat) : Addr :=
  (Linked.callHi textBytes ++ 0#12).signExtend 64 + (Linked.callLo textBytes).signExtend 64

def stackSlot (e : Env) : Addr := e.cpu.reg 2#5 - 16#64

abbrev isRet := Lantern.RISCV64.lantern_sha256_short.isRetInst
abbrev shaCount := Lantern.RISCV64.lantern_sha256_short.shaCallCount
abbrev shaAfter := Lantern.RISCV64.lantern_sha256_short.shaAfterCPU
def shaEvents (textSize : Nat) (eBase : Addr) (s : CPU) (n : Nat) : List Event :=
  let low := s.reg 2#5 - 480#64
  let raw := Crypto.RISCV64.accessTrace (Crypto.RISCV64.callCode n)
    (toCryptoCPU s (Lantern.RISCV64.lantern_sha256_short.shaPerm textSize eBase))
  groupObservations low raw

def mkEvent (s : CPU) (i : instruction) : Event :=
  { Lantern.RISCV64.lantern_sha256_short.mkEvent s i with accesses := instrAccesses s i }

inductive SailWalk (eBase shaBase : Addr) (textSize : Nat) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {i : instruction} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some i) m' →
      isRet i = true →
      SystemRegistersAgree m m' →
      StateAgrees ramWindowPred m' (cpuStep s i) →
      SailWalk eBase shaBase textSize m s m' (cpuStep s i) [mkEvent s i]
  | step {m m' mf : SailMachine} {s sf : CPU} {i : instruction} {evs : List Event} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some i) m' →
      isRet i = false →
      SystemRegistersAgree m m' →
      StateAgrees ramWindowPred m' (cpuStep s i) →
      SailWalk eBase shaBase textSize m' (cpuStep s i) mf sf evs →
      SailWalk eBase shaBase textSize m s mf sf (mkEvent s i :: evs)
  | callSha {m m' mf : SailMachine} {s sf : CPU} {evs : List Event} :
      s.pc = shaBase →
      (sailRunToReturn (Crypto.RISCV64.callSteps (shaCount s))).run m = .ok true m' →
      SystemRegistersAgree m m' →
      StateAgrees ramWindowPred m' (shaAfter textSize eBase s) →
      SailWalk eBase shaBase textSize m' (shaAfter textSize eBase s) mf sf evs →
      SailWalk eBase shaBase textSize m s mf sf (shaEvents textSize eBase s (shaCount s) ++ evs)

theorem SailWalk.platform {eBase shaBase : Addr} {t : Nat} {m mf : SailMachine}
    {s sf : CPU} {evs : List Event} (run : SailWalk eBase shaBase t m s mf sf evs) :
    SystemRegistersAgree m mf := by
  induction run with
  | last _ _ _ hs _ => exact hs
  | step _ _ _ hs _ _ ih => exact hs.trans ih
  | callSha _ _ hs _ _ ih => exact hs.trans ih

theorem SailWalk.unique {eBase shaBase : Addr} {t : Nat} {m mf1 mf2 : SailMachine}
    {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : SailWalk eBase shaBase t m s mf1 sf1 evs1)
    (w2 : SailWalk eBase shaBase t m s mf2 sf2 evs2) :
    mf1 = mf2 ∧ sf1 = sf2 ∧ evs1 = evs2 := by
  induction w1 generalizing mf2 sf2 evs2 with
  | last n r ending _ _ =>
    cases w2 with
    | last _ r' _ _ _ => rw [r] at r'; cases r'; exact ⟨rfl, rfl, rfl⟩
    | step _ r' continuing _ _ _ =>
      rw [r] at r'
      cases r'
      rw [ending] at continuing
      contradiction
    | callSha h _ _ _ _ => exact absurd h n
  | step n r continuing _ _ _ ih =>
    cases w2 with
    | last _ r' ending _ _ =>
      rw [r] at r'
      cases r'
      rw [ending] at continuing
      contradiction
    | step _ r' _ _ _ rest =>
      rw [r] at r'
      cases r'
      obtain ⟨hm, hs, htrace⟩ := ih rest
      exact ⟨hm, hs, by rw [htrace]⟩
    | callSha h _ _ _ _ => exact absurd h n
  | callSha h r _ _ _ ih =>
    cases w2 with
    | last n _ _ _ _ => exact absurd h n
    | step n _ _ _ _ _ => exact absurd h n
    | callSha _ r' _ _ rest =>
      rw [r] at r'
      cases r'
      obtain ⟨hm, hs, htrace⟩ := ih rest
      exact ⟨hm, hs, by rw [htrace]⟩

def fixEnv (e : Env) : Prop :=
  e.entryOffset = 0 ∧
  shaOffset e.textBytes % 8 = 0 ∧
  38#64 + callDisp e.textBytes = BitVec.ofNat 64 (shaOffset e.textBytes) ∧
  e.base.toNat % 8 = 0 ∧
  e.calleeName = (fun p => if p == shaAddress e then "crypto_sha256" else "") ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees ramWindowPred e.sail e.cpu ∧
  e.placed = RAMWindow e.base e.textBytes ∧
  e.imageRead = CodeLoaded e.base e.textBytes e.cpu.mem ∧
  e.canRead = ramWindowPred ∧
  e.canWrite = ramWindowPred ∧
  e.execRun = SailWalk e.base (shaAddress e) e.textBytes

structure RunEnv (e : Env) (m : Reference.Memory) (a : Args) : Prop where
  fixed : fixEnv e
  valid : Admissible (argsList a) (spec.stackBound .riscv64 m a)
    (spec.readable m a) (spec.writable m a) e m
  entry : spec.entry m a

theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

theorem cpuPut_reg_eq (s : CPU) (d : Reg) (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by
  simp [cpuPut, writeRegCpu, CPU.reg, hd]

theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (hne : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · by_cases hd0 : d = 0#5 <;> simp [cpuPut, writeRegCpu, CPU.reg, hr0, hne, hd0]

theorem cpuAdvance_put_other (s : CPU) (n : Nat) (d r : Reg) (hne : r ≠ d) (v : Addr) :
    (cpuPut (cpuAdvance s n) d v).reg r = s.reg r :=
  (cpuPut_reg_ne (cpuAdvance s n) d r hne v).trans rfl

theorem cpuAdvance_put_mem (s : CPU) (n : Nat) (d : Reg) (v : Addr) :
    (cpuPut (cpuAdvance s n) d v).mem = s.mem :=
  (cpuPut_mem (cpuAdvance s n) d v).trans (cpuAdvance_mem s n)

theorem stack_sub_toNat (sp0 : Addr) (k : Nat) (hk : k ≤ sp0.toNat) :
    (sp0 - BitVec.ofNat 64 k).toNat = sp0.toNat - k := by
  have hlt := sp0.isLt
  have hklt : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  have hle : BitVec.ofNat 64 k ≤ sp0 := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat, hklt]; exact hk
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem stack_sub_add_toNat (sp0 : Addr) (k off : Nat)
    (hk : k ≤ sp0.toNat) (hoff : off ≤ k) :
    (sp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 off).toNat = sp0.toNat - k + off := by
  have hlt := sp0.isLt
  rw [BitVec.toNat_add, stack_sub_toNat sp0 k hk, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem addr_add_nat_eq (a k : Nat) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  unfold addr; rw [bv_ofNat_add]

theorem read64Mem_store64Mem_same (mem : Lantern.Reference.Memory) (a : Nat)
    (v : BitVec 64) (hfit : Fits a 8) :
    read64Mem (store64Mem mem (addr a) v) (addr a) = v := by
  rw [read64Mem_eq_ofNat_u64At _ a hfit, u64At_store64Mem mem a v hfit, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem addr_sub_add_eq (sp0 : Addr) (k off : Nat)
    (hk : k ≤ sp0.toNat) (hoff : off ≤ k) :
    sp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 off = addr (sp0.toNat - k + off) := by
  apply BitVec.eq_of_toNat_eq
  rw [stack_sub_add_toNat sp0 k off hk hoff]
  unfold addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := sp0.isLt; omega)]


theorem placed {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) : RAMWindow e.base e.textBytes := by
  exact h.fixed.2.2.2.2.2.2.2.1 ▸ h.valid.placed

theorem callerOffsetWithin (e : Env) (placed : RAMWindow e.base e.textBytes)
    {j : Nat} (hj : j < e.textBytes) : image e (e.base + BitVec.ofNat 64 j) := by
  have hh := placed.noWrap
  unfold image Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

theorem caller_ne_sha {e : Env} (hp : RAMWindow e.base e.textBytes)
    (hr : 64 + shaImageSize ≤ e.textBytes)
    (off : Nat) (hoff : off < 64) :
    e.base + BitVec.ofNat 64 off ≠ shaAddress e := by
  intro eq
  have h := congrArg BitVec.toNat eq
  have hn := hp.noWrap
  unfold shaAddress shaOffset Linked.shaDelta shaImageSize at *
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : e.textBytes - 1344 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : e.base.toNat + off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : e.base.toNat + (e.textBytes - 1344) < 2 ^ 64)] at h
  omega

theorem sameImage {e : Env} {mem mem' : Reference.Memory}
    (hp : RAMWindow e.base e.textBytes)
    (loaded : CodeLoaded e.base e.textBytes mem)
    (same : ∀ p, image e p → mem' p = mem p) : CodeLoaded e.base e.textBytes mem' := by
  refine ⟨loaded.room, fun j hj => ?_, fun j hj => ?_⟩
  · have fits : j < e.textBytes := by
      have := loaded.room
      unfold codeSize Linked.codeSize at hj
      omega
    rw [same _ (callerOffsetWithin e hp fits)]
    exact loaded.caller j hj
  · have fits : shaOffset e.textBytes + j < e.textBytes := by
      have := loaded.room
      unfold shaOffset Linked.shaDelta shaImageSize at *
      omega
    rw [same _ (callerOffsetWithin e hp fits)]
    exact loaded.sha j hj

theorem addrWithin (b len i : Nat) (fit : Fits b len) (hi : i < len) :
    Within b len (addr (b + i)) := by
  unfold Within addr Fits at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem readWindow {base len : Nat} (fit : Fits base len) (nonzero : 0 < len)
    (canRead : ∀ p, Within base len p → ramWindowPred p 1 = true) :
    RAMWindow (addr base) len := by
  have first := decide_eq_true_eq.mp (canRead _ (addrWithin base len 0 fit nonzero))
  have last := decide_eq_true_eq.mp (canRead _ (addrWithin base len (len - 1) fit (by omega)))
  unfold RAMWindow addr Fits at *
  rw [Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at first
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at last
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem stackRAM {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) : 0x80000000 + 496 ≤ (e.cpu.reg 2#5).toNat ∧
      (e.cpu.reg 2#5).toNat ≤ 0x100000000 := h.valid.stackRAM

theorem slotAddress {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) : stackSlot e = addr ((e.cpu.reg 2#5).toNat - 16) :=
  (BitVec.add_zero _).symm.trans (addr_sub_add_eq _ 16 0 (by have := (stackRAM h).1; omega) (by decide))

theorem slotRAM {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) : RAMWindow (stackSlot e) 8 := by
  have ⟨lower, upper⟩ := stackRAM h
  unfold RAMWindow stackSlot
  rw [stack_sub_toNat _ 16 (by omega)]
  exact ⟨by omega, by omega⟩

theorem slotAlign {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) : (stackSlot e).toNat % 8 = 0 := by
  have ⟨lo, _⟩ := stackRAM h
  have ha := h.valid.spAligned
  change (e.cpu.reg 2#5).toNat % 16 = 0 at ha
  unfold stackSlot
  rw [stack_sub_toNat _ 16 (by omega)]
  omega

theorem slotIsStack {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) {p : Reference.Address}
    (slot : Within ((e.cpu.reg 2#5).toNat - 16) 8 p) : stack e p := by
  have lo := (stackRAM h).1
  unfold Within at slot
  unfold stack
  rw [h.valid.stackBound]
  change (e.cpu.reg 2#5).toNat - 496 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat
  omega

theorem sameOutsideSlot {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) (p : Reference.Address) (outside : ¬stack e p) :
    store64Mem e.cpu.mem (stackSlot e) (e.cpu.reg 1#5) p = e.cpu.mem p := by
  rw [slotAddress h]
  apply store64Mem_outside
  · unfold Fits; have := (e.cpu.reg 2#5).isLt; omega
  · exact fun hw => outside (slotIsStack h hw)

private theorem countWord {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) :
    read64Mem (store64Mem e.cpu.mem (stackSlot e) (e.cpu.reg 1#5)) (addr a.lengthAddr) = addr a.length := by
  have fit := h.entry.2.2.2.2.2.2.2.1
  have count := h.entry.2.2.2.2.2.2.2.2.1
  have byteEq (i : Nat) (hi : i < 8) :
      store64Mem e.cpu.mem (stackSlot e) (e.cpu.reg 1#5) (addr a.lengthAddr + BitVec.ofNat 64 i) =
      m (addr a.lengthAddr + BitVec.ofNat 64 i) := by
    have rd : spec.readable m a (addr a.lengthAddr + BitVec.ofNat 64 i) := by
      rw [addr_add_nat_eq]; exact Or.inl (addrWithin a.lengthAddr 8 i fit hi)
    rw [sameOutsideSlot h _ (fun ht => (h.valid.stackApart _ ht).2.1 rd), h.valid.memory]
  have hzero := byteEq 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hzero
  have same : read64Mem (store64Mem e.cpu.mem (stackSlot e) (e.cpu.reg 1#5)) (addr a.lengthAddr) =
      read64Mem m (addr a.lengthAddr) := by
    simp only [read64Mem]
    rw [byteEq 7 (by decide), byteEq 6 (by decide), byteEq 5 (by decide), byteEq 4 (by decide),
      byteEq 3 (by decide), byteEq 2 (by decide), byteEq 1 (by decide), hzero]
  rw [same, read64Mem_eq_ofNat_u64At m _ fit, count.2]


private theorem sizeCarry (x n : Addr) :
    (x + n).toNat < x.toNat ↔ 2 ^ 64 ≤ x.toNat + n.toNat := by
  have hx := x.isLt
  have hn := n.isLt
  rw [BitVec.toNat_add]
  by_cases h : 2 ^ 64 ≤ x.toNat + n.toNat
  · have add : x.toNat + n.toNat = 2 ^ 64 + (x.toNat + n.toNat - 2 ^ 64) := by omega
    have rem : x.toNat + n.toNat - 2 ^ 64 < 2 ^ 64 := by omega
    have hmod : (x.toNat + n.toNat) % (2 ^ 64) = x.toNat + n.toNat - 2 ^ 64 := by
      conv_lhs => rw [add, Nat.add_mod_left, Nat.mod_eq_of_lt rem]
    rw [hmod]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem lengthHigh (n : Addr) :
    n >>> (61 : Nat) ≠ 0 ↔ 2 ^ 61 ≤ n.toNat := by
  have h : (n >>> (61 : Nat) = 0) ↔ n.toNat < 2 ^ 61 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_zero_iff_lt (by decide)
  rw [ne_eq, h, Nat.not_lt]

def checkedPC (e : Env) (a : Args) : Addr :=
  e.base + if validSize a then 30#64 else 48#64

def baseGuardEvents (e : Env) (a : Args) : List Event :=
  let sp := stackSlot e
  [⟨e.base, e.cpu.reg 2#5, [], none⟩,
   ⟨e.base + 2#64, sp, [⟨true, sp, 8⟩], none⟩,
   ⟨e.base + 4#64, sp, [], none⟩,
   ⟨e.base + 6#64, sp, [], none⟩,
   ⟨e.base + 8#64, sp, [⟨false, addr a.lengthAddr, 8⟩], none⟩,
   ⟨e.base + 10#64, sp, [], none⟩,
   ⟨e.base + 12#64, sp, [], none⟩,
   ⟨e.base + 16#64, sp, [], none⟩]

def extentGuardEvents (e : Env) : List Event :=
  let sp := stackSlot e
  [⟨e.base + 18#64, sp, [], none⟩,
   ⟨e.base + 22#64, sp, [], none⟩,
   ⟨e.base + 26#64, sp, [], none⟩]

def guardEvents (e : Env) (a : Args) : List Event :=
  baseGuardEvents e a ++ if 2 ^ 61 ≤ a.length then [] else extentGuardEvents e

structure Checked (e : Env) (a : Args) (ms : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard ms
  agrees : StateAgrees ramWindowPred ms s
  loaded : CodeLoaded e.base e.textBytes s.mem
  pc : s.pc = checkedPC e a
  mem : s.mem = store64Mem e.cpu.mem (stackSlot e) (e.cpu.reg 1#5)
  sp : s.reg 2#5 = stackSlot e
  preserves : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 →
    s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  arguments : validSize a →
    s.reg 10#5 = addr a.header ∧ s.reg 12#5 = addr a.length ∧ s.reg 13#5 = addr a.out ∧
    s.reg 14#5 = addr (a.bytes - a.header) ∧ s.reg 15#5 = addr (byteListSize a)
  prepend : ∀ {final finalCPU tail}, SailWalk e.base (shaAddress e) e.textBytes ms s final finalCPU tail →
    SailWalk e.base (shaAddress e) e.textBytes e.sail e.cpu final finalCPU (guardEvents e a ++ tail)

theorem restoreSlot {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) :
    read64Mem (store64Mem e.cpu.mem (stackSlot e) (e.cpu.reg 1#5)) (stackSlot e) = e.cpu.reg 1#5 := by
  rw [slotAddress h]
  apply read64Mem_store64Mem_same
  unfold Fits
  have := (e.cpu.reg 2#5).isLt
  omega

theorem prependStep {e : Env} {m m' mf : SailMachine} {s s' sf : CPU}
    {i : instruction} {evs : List Event}
    (hpc : s.pc ≠ shaAddress e)
    (step : stepScalar.run m = .ok (some i) m') (nr : isRet i = false)
    (platform : SystemRegistersAgree m m')
    (model : s' = cpuStep s i)
    (agrees : StateAgrees ramWindowPred m' s')
    (rest : SailWalk e.base (shaAddress e) e.textBytes m' s' mf sf evs) :
    SailWalk e.base (shaAddress e) e.textBytes m s mf sf (mkEvent s i :: evs) := by
  subst s'
  exact SailWalk.step hpc step nr platform agrees rest

private theorem functionRegs {r : Nat} (hr : r ∈ lp64dPreservedRegs) (h2 : r ≠ 2) :
    (BitVec.ofNat 5 r : Reg) ≠ 2#5 ∧
    (BitVec.ofNat 5 r : Reg) ≠ 10#5 ∧ (BitVec.ofNat 5 r : Reg) ≠ 11#5 ∧
    (BitVec.ofNat 5 r : Reg) ≠ 12#5 ∧ (BitVec.ofNat 5 r : Reg) ≠ 13#5 ∧
    (BitVec.ofNat 5 r : Reg) ≠ 14#5 ∧ (BitVec.ofNat 5 r : Reg) ≠ 15#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | contradiction | decide

private theorem offsetWord (a : Args) (h : a.header ≤ a.bytes) (hb : a.bytes < 2 ^ 64) :
    addr a.bytes - addr a.header = addr (a.bytes - a.header) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : a.header < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a.bytes - a.header < 2 ^ 64)]
  have eq : 2 ^ 64 - a.header + a.bytes = 2 ^ 64 + (a.bytes - a.header) := by omega
  rw [eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]


structure HighGuard (e : Env) (a : Args) (ms : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard ms
  agrees : StateAgrees ramWindowPred ms s
  loaded : CodeLoaded e.base e.textBytes s.mem
  pc : s.pc = e.base + if 2 ^ 61 ≤ a.length then 48#64 else 18#64
  mem : s.mem = store64Mem e.cpu.mem (stackSlot e) (e.cpu.reg 1#5)
  sp : s.reg 2#5 = stackSlot e
  preserves : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 →
    s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  arguments : s.reg 10#5 = addr a.header ∧ s.reg 11#5 = addr a.bytes ∧
    s.reg 12#5 = addr a.length ∧ s.reg 13#5 = addr a.out
  prepend : ∀ {final finalCPU tail}, SailWalk e.base (shaAddress e) e.textBytes ms s final finalCPU tail →
    SailWalk e.base (shaAddress e) e.textBytes e.sail e.cpu final finalCPU (baseGuardEvents e a ++ tail)


structure Opened (e : Env) (a : Args) (ms : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard ms
  agrees : StateAgrees ramWindowPred ms s
  loaded : CodeLoaded e.base e.textBytes s.mem
  pc : s.pc = e.base + 8#64
  mem : s.mem = store64Mem e.cpu.mem (stackSlot e) (e.cpu.reg 1#5)
  sp : s.reg 2#5 = stackSlot e
  lenArg : s.reg 11#5 = addr a.lengthAddr
  hdrArg : s.reg 10#5 = addr a.header
  bytesArg : s.reg 14#5 = addr a.bytes
  outArg : s.reg 13#5 = addr a.out
  preserves : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 →
    s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  prepend : ∀ {final finalCPU tail}, SailWalk e.base (shaAddress e) e.textBytes ms s final finalCPU tail →
    SailWalk e.base (shaAddress e) e.textBytes e.sail e.cpu final finalCPU ((baseGuardEvents e a).take 4 ++ tail)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem runOpen {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) : ∃ ms s, Opened e a ms s := by
  have p := placed h
  obtain ⟨entryOff, _, _, base8, _, boardEq, viewEq, _, loadedEq, readEq, _, _⟩ := h.fixed
  have board : ScalarBoard e.sail := boardEq ▸ h.valid.board
  have view : StateAgrees ramWindowPred e.sail e.cpu := viewEq ▸ h.valid.view
  have loaded : CodeLoaded e.base e.textBytes e.cpu.mem := loadedEq ▸ h.valid.imageRead
  have pc0 : e.cpu.pc = e.base + 0#64 := by simpa [entryOff] using h.valid.pc
  have b0 : e.cpu.reg 10#5 = addr a.bytes := h.valid.argRegs 0 (by simp [argsList])
  have b1 : e.cpu.reg 11#5 = addr a.lengthAddr := h.valid.argRegs 1 (by simp [argsList])
  have b2 : e.cpu.reg 12#5 = addr a.header := h.valid.argRegs 2 (by simp [argsList])
  have b3 : e.cpu.reg 13#5 = addr a.out := h.valid.argRegs 3 (by simp [argsList])
  have ne (off : Nat) (ho : off < 64) : e.base + BitVec.ofNat 64 off ≠ shaAddress e := caller_ne_sha p loaded.room off ho
  obtain ⟨m1, x1, sc1, ag1, hs1⟩ := step_00 board view p base8 loaded pc0
  let s1 := cpuStep e.cpu i00
  change StateAgrees ramWindowPred m1 s1 at ag1
  have s1Eq : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (stackSlot e) := by
    change cpuStep e.cpu i00 = _
    simp only [cpuStep, Lantern.RISCV64.lantern_sha256_short.cpuStep, stackSlot]
    rw [show (0x30#6 : BitVec 6).signExtend 64 = (-16#64) from by decide, BitVec.sub_eq_add_neg]
  have pc1 : s1.pc = e.base + 2#64 := by
    rw [s1Eq, cpuPut_pc, cpuAdvance_pc, pc0, BitVec.add_zero]
  have sp1 : s1.reg 2#5 = stackSlot e := by rw [s1Eq, cpuPut_reg_eq _ _ (by decide)]
  have g1 (r : Reg) (hr : r ≠ 2#5) : s1.reg r = e.cpu.reg r :=
    s1Eq ▸ cpuPut_reg_ne _ 2#5 r hr _
  have loaded1 : CodeLoaded e.base e.textBytes s1.mem := by rw [s1Eq, cpuPut_mem, cpuAdvance_mem]; exact loaded
  have st2 := step_02 sc1 ag1 p base8 loaded1 pc1
    (by rw [sp1, BitVec.add_zero]; exact slotRAM h)
    (by rw [sp1, BitVec.add_zero]; exact slotAlign h)
  obtain ⟨m2, x2, sc2, ag2, hs2⟩ := st2
  let s2 := cpuStep s1 i02
  change StateAgrees ramWindowPred m2 s2 at ag2
  have mem2 : s2.mem = store64Mem e.cpu.mem (stackSlot e) (e.cpu.reg 1#5) := by
    change store64Mem s1.mem (s1.reg 2#5 + 0#64) (s1.reg 1#5) = _
    rw [sp1, BitVec.add_zero, g1 _ (by decide), s1Eq, cpuPut_mem, cpuAdvance_mem]
  have pc2 : s2.pc = e.base + 4#64 := by change s1.pc + 2#64 = _; rw [pc1, BitVec.add_assoc]; rfl
  have sp2 : s2.reg 2#5 = stackSlot e := sp1
  have g2 (r : Reg) (hr : r ≠ 2#5) : s2.reg r = e.cpu.reg r := g1 r hr
  have loaded2 : CodeLoaded e.base e.textBytes s2.mem := sameImage p loaded (fun q hi => by
    rw [mem2]; exact sameOutsideSlot h q (fun hs => (h.valid.stackApart q hs).1 hi))
  obtain ⟨m3, x3, sc3, ag3, hs3⟩ := step_04 sc2 ag2 p base8 loaded2 pc2
  let s3 := cpuStep s2 i04
  change StateAgrees ramWindowPred m3 s3 at ag3
  have s3Eq : s3 = cpuPut (cpuAdvance s2 2) 14#5 (s2.reg 10#5) := rfl
  have pc3 : s3.pc = e.base + 6#64 := by
    rw [s3Eq, cpuPut_pc, cpuAdvance_pc, pc2, BitVec.add_assoc]; rfl
  have v3 : s3.reg 14#5 = addr a.bytes := by
    rw [s3Eq, cpuPut_reg_eq _ _ (by decide), g2 _ (by decide), b0]
  have g3 (r : Reg) (hr : r ≠ 14#5) : s3.reg r = s2.reg r :=
    (congrArg (fun st : CPU => st.reg r) s3Eq).trans (cpuAdvance_put_other s2 2 14#5 r hr (s2.reg 10#5))
  have mem3 : s3.mem = s2.mem := by
    rw [s3Eq, cpuPut_mem, cpuAdvance_mem]
  obtain ⟨m4, x4, sc4, ag4, hs4⟩ := step_06 sc3 ag3 p base8 (by rw [mem3]; exact loaded2) pc3
  let s4 := cpuStep s3 i06
  change StateAgrees ramWindowPred m4 s4 at ag4
  have s4Eq : s4 = cpuPut (cpuAdvance s3 2) 10#5 (s3.reg 12#5) := rfl
  have pc4 : s4.pc = e.base + 8#64 := by
    rw [s4Eq, cpuPut_pc, cpuAdvance_pc, pc3, BitVec.add_assoc]; rfl
  have v4 : s4.reg 10#5 = addr a.header := by
    rw [s4Eq, cpuPut_reg_eq _ _ (by decide), g3 _ (by decide), g2 _ (by decide), b2]
  have g4 (r : Reg) (hr : r ≠ 10#5) : s4.reg r = s3.reg r :=
    (congrArg (fun st : CPU => st.reg r) s4Eq).trans (cpuAdvance_put_other s3 2 10#5 r hr (s3.reg 12#5))
  have mem4 : s4.mem = s2.mem := by
    rw [s4Eq, cpuPut_mem, cpuAdvance_mem]
    exact mem3
  have plen' : s4.reg 11#5 = addr a.lengthAddr := by rw [g4 _ (by decide), g3 _ (by decide), g2 _ (by decide), b1]

  have sp3 : s3.reg 2#5 = stackSlot e := (g3 _ (by decide)).trans sp2
  have sp4 : s4.reg 2#5 = stackSlot e := (g4 _ (by decide)).trans sp3
  have ev0 : mkEvent e.cpu i00 = ⟨e.base, e.cpu.reg 2#5, [], none⟩ := by
    change Event.mk e.cpu.pc (e.cpu.reg 2#5) [] none = _
    rw [pc0, BitVec.add_zero]
  have ev1 : mkEvent s1 i02 = ⟨e.base+2#64, stackSlot e, [⟨true, stackSlot e, 8⟩], none⟩ := by
    change Event.mk s1.pc (s1.reg 2#5) [⟨true, s1.reg 2#5+0#64, 8⟩] none = _
    rw [pc1, sp1, BitVec.add_zero]
  have ev2 : mkEvent s2 i04 = ⟨e.base+4#64, stackSlot e, [], none⟩ := by
    change Event.mk s2.pc (s2.reg 2#5) [] none = _
    rw [pc2, sp2]
  have ev3 : mkEvent s3 i06 = ⟨e.base+6#64, stackSlot e, [], none⟩ := by
    change Event.mk s3.pc (s3.reg 2#5) [] none = _
    rw [pc3, sp3]
  refine ⟨m4, s4, sc4, ag4, by rw [mem4]; exact loaded2, pc4, mem4.trans mem2, sp4,
    plen', v4, ?_, ?_, ?_, ?_⟩
  · rw [g4 _ (by decide), v3]
  · rw [g4 _ (by decide), g3 _ (by decide), g2 _ (by decide), b3]
  · intro r hr h2
    obtain ⟨nr2,nr10,_,_,_,nr14,_⟩ := functionRegs hr h2
    rw [g4 _ nr10,g3 _ nr14,g2 _ nr2]
  · intro f fCPU tail w
    have same : (baseGuardEvents e a).take 4 =
        [mkEvent e.cpu i00, mkEvent s1 i02, mkEvent s2 i04, mkEvent s3 i06] := by
      rw [ev0, ev1, ev2, ev3]; rfl
    rw [same]
    have w3 := prependStep (e := e) (m := m3) (m' := m4) (s := s3) (s' := s4) (i := i06)
      (fun hs => ne 6 (by decide) (pc3.symm.trans hs)) x4 (by decide) hs4 rfl ag4 w
    have w2 := prependStep (e := e) (m := m2) (m' := m3) (s := s2) (s' := s3) (i := i04)
      (fun hs => ne 4 (by decide) (pc2.symm.trans hs)) x3 (by decide) hs3 rfl ag3 w3
    have w1 := prependStep (e := e) (m := m1) (m' := m2) (s := s1) (s' := s2) (i := i02)
      (fun hs => ne 2 (by decide) (pc1.symm.trans hs)) x2 (by decide) hs2 rfl ag2 w2
    exact prependStep (e := e) (m := e.sail) (m' := m1) (s := e.cpu) (s' := s1) (i := i00)
      (fun hs => ne 0 (by decide) (pc0.symm.trans hs)) x1 (by decide) hs1 rfl ag1 w1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 700000 in
private theorem runHighGuard {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) : ∃ ms s, HighGuard e a ms s := by

  obtain ⟨m4, s4, sc4, ag4, loaded4, pc4, mem4, sp4, plen', v4, vBytes, vOut, pres4, enter4⟩ := runOpen h
  have p := placed h
  have base8 := h.fixed.2.2.2.1
  have readEq := h.fixed.2.2.2.2.2.2.2.2.2.1
  have fit := h.entry.2.2.2.2.2.2.2.1
  have count := h.entry.2.2.2.2.2.2.2.2.1
  have win : RAMWindow (addr a.lengthAddr) 8 :=
    readWindow fit (by decide) (fun q hq => readEq ▸ h.valid.readPerm q (Or.inl hq))
  have lenAlign : (addr a.lengthAddr).toNat % 8 = 0 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at fit; omega : a.lengthAddr < 2 ^ 64)]
    exact h.entry.2.2.2.2.2.2.1
  have lenNat : (addr a.length).toNat = a.length := Nat.mod_eq_of_lt count.1
  have ne (off : Nat) (ho : off < 64) : e.base + BitVec.ofNat 64 off ≠ shaAddress e :=
    caller_ne_sha p loaded4.room off ho
  have readyLen : read64Mem s4.mem (addr a.lengthAddr) = addr a.length := by
    rw [mem4]; exact countWord h
  have plen : s4.reg 11#5 + 0#64 = addr a.lengthAddr := by simpa only [BitVec.add_zero] using plen'
  obtain ⟨m5, x5, sc5, ag5, hs5⟩ := step_08 sc4 ag4 p base8 loaded4 pc4 (by rw [plen']; exact win) (by rw [plen']; exact lenAlign)
  let s5 := cpuStep s4 i08
  change StateAgrees ramWindowPred m5 s5 at ag5
  have s5Eq : s5 = cpuPut (cpuAdvance s4 2) 12#5 (read64Mem s4.mem (s4.reg 11#5 + 0#64)) := rfl
  have pc5 : s5.pc = e.base + 10#64 := by
    rw [s5Eq, cpuPut_pc, cpuAdvance_pc, pc4, BitVec.add_assoc]; rfl
  have v5 : s5.reg 12#5 = addr a.length := by
    calc
      s5.reg 12#5 = (cpuPut (cpuAdvance s4 2) 12#5 (read64Mem s4.mem (s4.reg 11#5+0#64))).reg 12#5 :=
        congrArg (fun st : CPU => st.reg 12#5) s5Eq
      _ = read64Mem s4.mem (s4.reg 11#5+0#64) := cpuPut_reg_eq _ 12#5 (by decide) _
      _ = read64Mem s4.mem (addr a.lengthAddr) := congrArg (read64Mem s4.mem) plen
      _ = addr a.length := readyLen
  have g5 (r : Reg) (hr : r ≠ 12#5) : s5.reg r = s4.reg r := by
    have eq1 := congrArg (fun st : CPU => st.reg r) s5Eq
    have eq2 := cpuAdvance_put_other s4 2 12#5 r hr (read64Mem s4.mem (s4.reg 11#5+0#64))
    exact eq1.trans eq2
  have mem5 : s5.mem = s4.mem := by
    have eq1 := congrArg CPU.mem s5Eq
    have eq2 := cpuAdvance_put_mem s4 2 12#5 (read64Mem s4.mem (s4.reg 11#5+0#64))
    exact eq1.trans eq2
  obtain ⟨m6, x6, sc6, ag6, hs6⟩ := step_0a sc5 ag5 p base8 (by rw [mem5]; exact loaded4) pc5
  let s6 := cpuStep s5 i0a
  change StateAgrees ramWindowPred m6 s6 at ag6
  have s6Eq : s6 = cpuPut (cpuAdvance s5 2) 11#5 (s5.reg 14#5) := rfl
  have pc6 : s6.pc = e.base + 12#64 := by
    rw [s6Eq, cpuPut_pc, cpuAdvance_pc, pc5, BitVec.add_assoc]; rfl
  have v6 : s6.reg 11#5 = addr a.bytes := by
    rw [s6Eq, cpuPut_reg_eq _ _ (by decide), g5 _ (by decide), vBytes]
  have g6 (r : Reg) (hr : r ≠ 11#5) : s6.reg r = s5.reg r :=
    (congrArg (fun st : CPU => st.reg r) s6Eq).trans (cpuAdvance_put_other s5 2 11#5 r hr (s5.reg 14#5))
  have mem6 : s6.mem = s4.mem := by
    rw [s6Eq, cpuPut_mem, cpuAdvance_mem]
    exact mem5
  obtain ⟨m7, x7, sc7, ag7, hs7⟩ := step_0c sc6 ag6 p base8 (by rw [mem6]; exact loaded4) pc6
  let s7 := cpuStep s6 i0c
  change StateAgrees ramWindowPred m7 s7 at ag7
  have s7Eq : s7 = cpuPut (cpuAdvance s6 4) 14#5 (s6.reg 12#5 >>> (61 : Nat)) := rfl
  have pc7 : s7.pc = e.base + 16#64 := by
    rw [s7Eq, cpuPut_pc, cpuAdvance_pc, pc6, BitVec.add_assoc]; rfl
  have v7 : s7.reg 14#5 = addr a.length >>> (61 : Nat) := by
    rw [s7Eq, cpuPut_reg_eq _ _ (by decide), g6 _ (by decide), v5]
  have g7 (r : Reg) (hr : r ≠ 14#5) : s7.reg r = s6.reg r :=
    (congrArg (fun st : CPU => st.reg r) s7Eq).trans (cpuAdvance_put_other s6 4 14#5 r hr (s6.reg 12#5 >>> (61 : Nat)))
  have mem7 : s7.mem = s4.mem := by
    rw [s7Eq, cpuPut_mem, cpuAdvance_mem]
    exact mem6

  have regs7 (r : Reg) (h10 : r ≠ 10#5) (h11 : r ≠ 11#5) (h12 : r ≠ 12#5) (h14 : r ≠ 14#5) :
      s7.reg r = s4.reg r := by
    rw [g7 _ h14, g6 _ h11, g5 _ h12]
  have sp7 : s7.reg 2#5 = stackSlot e :=
    (regs7 _ (by decide) (by decide) (by decide) (by decide)).trans sp4
  have e4 : mkEvent s4 i08 = ⟨e.base + 8#64, stackSlot e, [⟨false, addr a.lengthAddr, 8⟩], none⟩ := by
    change Event.mk (s4.pc) (s4.reg 2#5) ([⟨false, s4.reg 11#5 + 0#64, 8⟩]) (none) = _
    rw [pc4, sp4, plen]
  have sp5 : s5.reg 2#5 = stackSlot e := (g5 _ (by decide)).trans sp4
  have e5 : mkEvent s5 i0a = ⟨e.base + 10#64, stackSlot e, [], none⟩ := by
    change Event.mk (s5.pc) (s5.reg 2#5) ([]) (none) = _
    rw [pc5, sp5]
  have sp6 : s6.reg 2#5 = stackSlot e := (g6 _ (by decide)).trans sp5
  have e6 : mkEvent s6 i0c = ⟨e.base + 12#64, stackSlot e, [], none⟩ := by
    change Event.mk (s6.pc) (s6.reg 2#5) ([]) (none) = _
    rw [pc6, sp6]
  have e7 : mkEvent s7 i10 = ⟨e.base + 16#64, stackSlot e, [], none⟩ := by
    change Event.mk (s7.pc) (s7.reg 2#5) ([]) (none) = _
    rw [pc7, sp7]
  obtain ⟨m8, x8, sc8, ag8, hs8⟩ := step_10 sc7 ag7 p base8 (by rw [mem7]; exact loaded4) pc7
  let s8 := cpuStep s7 i10
  change StateAgrees ramWindowPred m8 s8 at ag8
  have pc8 : s8.pc = e.base + if 2 ^ 61 ≤ a.length then 48#64 else 18#64 := by
    change (if s7.reg 14#5 ≠ 0 then s7.pc + 32#64 else s7.pc + 2#64) = _
    simp only [v7, lengthHigh, lenNat, pc7]
    split <;> rw [BitVec.add_assoc] <;> rfl
  have mem8 : s8.mem = s4.mem := mem7
  have sp8 : s8.reg 2#5 = stackSlot e := sp7
  let firstEight := baseGuardEvents e a
  have enter8 : ∀ {f fCPU evs}, SailWalk e.base (shaAddress e) e.textBytes m8 s8 f fCPU evs →
    SailWalk e.base (shaAddress e) e.textBytes e.sail e.cpu f fCPU (firstEight ++ evs) := by
    intro f fCPU evs w
    have same : firstEight = (baseGuardEvents e a).take 4 ++ [mkEvent s4 i08, mkEvent s5 i0a, mkEvent s6 i0c, mkEvent s7 i10] := by
      rw [e4, e5, e6, e7]; rfl
    rw [same, List.append_assoc]
    have w7 := prependStep (e := e) (m := m7) (m' := m8) (s := s7) (s' := s8) (i := i10)
      (fun hs => ne 16 (by decide) (pc7.symm.trans hs)) x8 (by decide) hs8 rfl ag8 w
    have w6 := prependStep (e := e) (m := m6) (m' := m7) (s := s6) (s' := s7) (i := i0c)
      (fun hs => ne 12 (by decide) (pc6.symm.trans hs)) x7 (by decide) hs7 rfl ag7 w7
    have w5 := prependStep (e := e) (m := m5) (m' := m6) (s := s5) (s' := s6) (i := i0a)
      (fun hs => ne 10 (by decide) (pc5.symm.trans hs)) x6 (by decide) hs6 rfl ag6 w6
    have w4 := prependStep (e := e) (m := m4) (m' := m5) (s := s4) (s' := s5) (i := i08)
      (fun hs => ne 8 (by decide) (pc4.symm.trans hs)) x5 (by decide) hs5 rfl ag5 w5
    exact enter4 w4
  have pr8 (r : Nat) (hr : r ∈ lp64dPreservedRegs) (h2 : r ≠ 2) :
    s8.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    obtain ⟨_, nr10, nr11, nr12, _, nr14, _⟩ := functionRegs hr h2
    change s7.reg _ = _
    rw [regs7 _ nr10 nr11 nr12 nr14, pres4 r hr h2]
  refine ⟨m8, s8, sc8, ag8, by rw [mem8]; exact loaded4, pc8, mem8.trans mem4, sp8, pr8, ?_, enter8⟩
  change s7.reg 10#5 = _ ∧ s7.reg 11#5 = _ ∧ s7.reg 12#5 = _ ∧ s7.reg 13#5 = _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g7 _ (by decide), g6 _ (by decide), g5 _ (by decide), v4]
  · rw [g7 _ (by decide), v6]
  · rw [g7 _ (by decide), g6 _ (by decide), v5]
  · rw [regs7 _ (by decide) (by decide) (by decide) (by decide), vOut]


set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem runChecks {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) : ∃ ms s, Checked e a ms s := by
  have p := placed h
  have base8 := h.fixed.2.2.2.1
  have count := h.entry.2.2.2.2.2.2.2.2.1
  have lenNat : (addr a.length).toNat = a.length := Nat.mod_eq_of_lt count.1
  have hOff : addr a.bytes - addr a.header = addr (a.bytes - a.header) :=
    offsetWord a (by have := h.entry.2.2.1; omega) h.entry.2.2.2.1
  have offNat : (addr (a.bytes - a.header)).toNat = a.bytes - a.header :=
    Nat.mod_eq_of_lt (by have := h.entry.2.2.2.1; omega)
  obtain ⟨m8, s8, sc8, ag8, loaded8, pc8, mem8, sp8, pr8, arg8, enter8⟩ := runHighGuard h
  have ne (off : Nat) (ho : off < 64) : e.base + BitVec.ofNat 64 off ≠ shaAddress e :=
    caller_ne_sha p loaded8.room off ho
  let firstEight := baseGuardEvents e a
  by_cases high : 2 ^ 61 ≤ a.length
  · have bad : ¬validSize a := fun good => Nat.not_lt_of_ge high good.1
    refine ⟨m8, s8, sc8, ag8, loaded8, ?_, mem8, sp8, pr8,
      fun v => False.elim (bad v), ?_⟩
    · rw [pc8, checkedPC, ite_eq_left high, ite_eq_right bad]
    · have hs : firstEight = guardEvents e a := by
        unfold firstEight guardEvents
        rw [ite_eq_left high, List.append_nil]
      intro f sf evs walk
      rw [← hs]
      exact enter8 walk
  have p8 : s8.pc = e.base + 18#64 := by rw [pc8, ite_eq_right high]
  obtain ⟨m9, x9, sc9, ag9, hs9⟩ := step_12 sc8 ag8 p base8 loaded8 p8
  let s9 := cpuStep s8 i12
  change StateAgrees ramWindowPred m9 s9 at ag9
  have e9' : s9 = cpuPut (cpuAdvance s8 4) 14#5 (s8.reg 11#5 - s8.reg 10#5) := rfl
  have off9 : s9.reg 14#5 = addr (a.bytes - a.header) := by
    rw [e9', cpuPut_reg_eq _ _ (by decide)]
    rw [arg8.2.1, arg8.1, hOff]
  have g9 (r : Reg) (hr : r ≠ 14#5) : s9.reg r = s8.reg r := (congrArg (fun st : CPU => st.reg r) e9').trans (cpuAdvance_put_other s8 4 14#5 r hr (s8.reg 11#5 - s8.reg 10#5))
  have mem9 : s9.mem = s8.mem := by rw [e9', cpuPut_mem, cpuAdvance_mem]
  have pc9 : s9.pc = e.base + 22#64 := by rw [e9', cpuPut_pc, cpuAdvance_pc, p8, BitVec.add_assoc]; rfl
  have sp9 : s9.reg 2#5 = stackSlot e := (g9 _ (by decide)).trans sp8
  obtain ⟨m10, x10, sc10, ag10, hs10⟩ := step_16 sc9 ag9 p base8 (by rw [mem9]; exact loaded8) pc9
  let s10 := cpuStep s9 i16
  change StateAgrees ramWindowPred m10 s10 at ag10
  have e10' : s10 = cpuPut (cpuAdvance s9 4) 15#5 (s9.reg 14#5 + s9.reg 12#5) := rfl
  have g10 (r : Reg) (hr : r ≠ 15#5) : s10.reg r = s9.reg r := (congrArg (fun st : CPU => st.reg r) e10').trans (cpuAdvance_put_other s9 4 15#5 r hr (s9.reg 14#5 + s9.reg 12#5))
  have len10 : s10.reg 12#5 = addr a.length := by
    rw [g10 _ (by decide), g9 _ (by decide)]
    exact arg8.2.2.1
  have off10 : s10.reg 14#5 = addr (a.bytes - a.header) := (g10 _ (by decide)).trans off9
  have size10 : s10.reg 15#5 = addr (a.bytes - a.header) + addr a.length := by
    rw [e10', cpuPut_reg_eq _ _ (by decide), off9, ← g10 _ (by decide), len10]
  have mem10 : s10.mem = s8.mem := by rw [e10', cpuPut_mem, cpuAdvance_mem]; exact mem9
  have pc10 : s10.pc = e.base + 26#64 := by
    rw [e10', cpuPut_pc, cpuAdvance_pc, pc9, BitVec.add_assoc]; rfl
  have sp10 : s10.reg 2#5 = stackSlot e := (g10 _ (by decide)).trans sp9
  obtain ⟨m11, x11, sc11, ag11, hs11⟩ := step_1a sc10 ag10 p base8 (by rw [mem10]; exact loaded8) pc10
  let s11 := cpuStep s10 i1a
  change StateAgrees ramWindowPred m11 s11 at ag11
  have pc11 : s11.pc = checkedPC e a := by
    change (if (s10.reg 15#5).toNat < (s10.reg 14#5).toNat then s10.pc + 22#64 else s10.pc + 4#64) = _
    have carry : (s10.reg 15#5).toNat < (s10.reg 14#5).toNat ↔ 2 ^ 64 ≤ (a.bytes - a.header) + a.length := by
      rw [size10, off10]
      exact (sizeCarry _ _).trans (by rw [offNat, lenNat])
    unfold checkedPC
    by_cases fitSize : 2 ^ 64 ≤ (a.bytes - a.header) + a.length
    · have bad : ¬validSize a := fun g => Nat.not_lt_of_ge fitSize g.2
      rw [ite_eq_left (carry.mpr fitSize), ite_eq_right bad, pc10, BitVec.add_assoc]; rfl
    · have good : validSize a := ⟨Nat.lt_of_not_ge high, Nat.lt_of_not_ge fitSize⟩
      rw [ite_eq_right (fun h => fitSize (carry.mp h)), ite_eq_left good, pc10, BitVec.add_assoc]; rfl
  have mem11 : s11.mem = s8.mem := mem10
  have e8 : mkEvent s8 i12 = ⟨e.base + 18#64, stackSlot e, [], none⟩ := by
    change Event.mk (s8.pc) (s8.reg 2#5) ([]) (none) = _
    rw [p8, sp8]
  have e9 : mkEvent s9 i16 = ⟨e.base + 22#64, stackSlot e, [], none⟩ := by
    change Event.mk (s9.pc) (s9.reg 2#5) ([]) (none) = _
    rw [pc9, sp9]
  have e10 : mkEvent s10 i1a = ⟨e.base + 26#64, stackSlot e, [], none⟩ := by
    change Event.mk (s10.pc) (s10.reg 2#5) ([]) (none) = _
    rw [pc10, sp10]
  refine ⟨m11, s11, sc11, ag11, by rw [mem11]; exact loaded8, pc11, mem11.trans mem8, sp10, ?_, ?_, ?_⟩
  · intro r hr nr
    obtain ⟨_, _, _, _, _, nr14, nr15⟩ := functionRegs hr nr
    change s10.reg _ = _
    rw [g10 _ nr15, g9 _ nr14]
    exact pr8 r hr nr
  · intro _
    change s10.reg 10#5 = _ ∧ s10.reg 12#5 = _ ∧ s10.reg 13#5 = _ ∧ s10.reg 14#5 = _ ∧ s10.reg 15#5 = _
    refine ⟨?_, len10, ?_, off10, size10.trans (bv_ofNat_add _ _)⟩
    · rw [g10 _ (by decide), g9 _ (by decide)]
      exact arg8.1
    · rw [g10 _ (by decide), g9 _ (by decide)]
      exact arg8.2.2.2
  · intro f fCPU evs w
    have compose : guardEvents e a = firstEight ++ [mkEvent s8 i12, mkEvent s9 i16, mkEvent s10 i1a] := by
      rw [e8, e9, e10]
      dsimp only [firstEight, guardEvents]
      rw [ite_eq_right high]
      rfl
    rw [compose, List.append_assoc]
    exact enter8 (.step (p8.symm ▸ ne 18 (by decide)) x9 (by decide) hs9 ag9
      (.step (pc9.symm ▸ ne 22 (by decide)) x10 (by decide) hs10 ag10
      (.step (pc10.symm ▸ ne 26 (by decide)) x11 (by decide) hs11 ag11 w)))

end Lantern.Proofs.RISCV64.lantern_sha256_at

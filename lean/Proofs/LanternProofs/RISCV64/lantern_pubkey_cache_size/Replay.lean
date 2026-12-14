import LanternProofs.RISCV64.lantern_pubkey_cache_size.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_size

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

def frameSp (s : CPU) : Addr := s.reg 2 - 32
def frameSlot (s : CPU) : Addr := frameSp s + 16
def frameMem (s : CPU) : Memory := store64Mem s.mem (frameSlot s) (s.reg 1)
def fits (m : Memory) (a : Args) : Prop := u64At m a.validators ≤ maxValidators a.preset

instance (m : Memory) (a : Args) : Decidable (fits m a) := inferInstanceAs (Decidable (_ ≤ _))

def evt (base : Addr) (i : Nat) (sp : Addr) (acc : List DataAccess := []) : Event :=
  ⟨base + addr i, sp, acc, none⟩

def headEvents (e : Env) (a : Args) : List Event :=
  [evt e.base 0 (e.cpu.reg 2), evt e.base 2 (frameSp e.cpu) [⟨true, frameSlot e.cpu, 8⟩],
    evt e.base 4 (frameSp e.cpu) [⟨false, addr a.validators, 8⟩]] ++
  [8, 12, 16, 18, 22, 24, 28, 30, 34].map (fun i => evt e.base i (frameSp e.cpu))

def tailEvents (e : Env) (a : Args) (fit : Bool) : List Event :=
  let sp := frameSp e.cpu
  let restore : List DataAccess := [⟨false, frameSlot e.cpu, 8⟩]
  if fit then [evt e.base 38 sp, evt e.base 42 sp, evt e.base 46 sp, evt e.base 50 sp,
    evt e.base 54 sp, evt e.base 56 sp [⟨true, addr a.size, 8⟩], evt e.base 60 sp,
    evt e.base 62 sp restore, evt e.base 64 sp, evt e.base 66 (e.cpu.reg 2)]
  else [evt e.base 68 sp, evt e.base 70 sp restore, evt e.base 72 sp, evt e.base 74 (e.cpu.reg 2)]

def events (e : Env) (a : Args) (fit : Bool) : List Event := headEvents e a ++ tailEvents e a fit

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

theorem frameNat {e : Env} (h : 0x80000000 + 32 ≤ (e.cpu.reg 2).toNat) :
    (frameSp e.cpu).toNat = (e.cpu.reg 2).toNat - 32 ∧
      (frameSlot e.cpu).toNat = (e.cpu.reg 2).toNat - 16 := by
  have hlt := (e.cpu.reg 2).isLt
  have hs : (frameSp e.cpu).toNat = (e.cpu.reg 2).toNat - 32 := by
    unfold frameSp
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ (e.cpu.reg 2).toNat; omega))]
    rfl
  refine ⟨hs, ?_⟩
  unfold frameSlot
  rw [BitVec.toNat_add, hs]
  change (_ + 16) % 2 ^ 64 = _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem frameFacts {e : Env} (hbound : e.bound = 32)
    (hwin : 0x80000000 + 32 ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000)
    (hal : (e.cpu.reg 2).toNat % 16 = 0) :
    RAMWindow (frameSlot e.cpu) 8 ∧ (frameSlot e.cpu).toNat % 8 = 0 ∧
      Fits (frameSlot e.cpu).toNat 8 ∧ ∀ p, Within (frameSlot e.cpu).toNat 8 p → stack e p := by
  have h := (frameNat hwin.1).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold RAMWindow; rw [h]; omega
  · rw [h]; omega
  · unfold Fits; rw [h]; omega
  · intro p hp; unfold Within at hp; unfold stack; rw [hbound]; omega

variable {canRead : Addr → Nat → Bool}

theorem keepImage {p : Preset} {b a : Addr} {m : Memory} (h : Placed canRead p b m)
    (ha : Fits a.toNat 8) (v : Addr)
    (hd : ∀ q, Within a.toNat 8 q → ¬Within b.toNat 76 q) :
    Placed canRead p b (store64Mem m a v) := by
  refine ⟨h.window, h.aligned, (fun j hj => ?_), h.mapped⟩
  have haddr : addr a.toNat = a := by simp [addr]
  rw [← haddr, store64Mem_outside _ _ _ ha _ ?_, h.loaded j hj]
  intro hda
  have hcode := pcNat h hj
  exact hd _ hda (by unfold Within; rw [hcode]; omega)

theorem addressIn {a : Addr} (ha : Fits a.toNat 8) {j : Nat} (hj : j < 8) :
    Within a.toNat 8 (a + addr j) := by
  have h := wordIn ha hj
  rwa [show addr a.toNat = a by simp [addr]] at h

theorem readWordEq (l r : Memory) (a : Addr)
    (h : ∀ j < 8, l (a + addr j) = r (a + addr j)) : read64Mem l a = read64Mem r a := by
  unfold read64Mem
  have h0 : l a = r a := by simpa only [BitVec.add_zero] using h 0 (by decide)
  have hb (k : Nat) (hk : k < 8) : l (a + BitVec.ofNat 64 k) = r (a + BitVec.ofNat 64 k) := h k hk
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

theorem readSaved (m : Memory) (a v : Addr) (h : Fits a.toNat 8) :
    read64Mem (store64Mem m a v) a = v := by
  rw [← show addr a.toNat = a by simp [addr]]
  rw [read64Mem_eq_ofNat_u64At _ _ h]
  rw [u64At_store64Mem _ _ _ h]
  simp [addr]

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

theorem limitWord (p : Preset) :
    ((((((0xd7943#64 <<< 12) + 0x5e5#64) <<< 13) + 0x179#64) <<< 12) +
      (limitLow p).signExtend 64 : Addr) = addr (maxValidators p) := by cases p <;> decide

theorem prefixWord (p : Preset) :
    ((prefixHi p ++ 0#12).signExtend 64 : Addr) + (prefixLow p).signExtend 64 =
      addr (fixedBytes p) := by cases p <;> decide

theorem sizeWord (p : Preset) (n : Nat) :
    addr n * 152#64 + addr (fixedBytes p) = addr (exactSize p n) := by
  rw [← show addr 152 = 152#64 by rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  change n * 152 + fixedBytes p = fixedBytes p + 152 * n
  omega

structure Cursor (canRead : Addr → Nat → Bool) (p : Preset) (base : Addr) (off : Nat) where
  m : SailMachine
  s : CPU
  board : ScalarBoard m
  agree : Agrees canRead m s
  placed : Placed canRead p base s.mem
  pc : s.pc = base + addr off

structure Transition {p : Preset} {base : Addr} {off off' : Nat}
    (cur : Cursor canRead p base off) (i : instruction) where
  next : Cursor canRead p base off'
  cpu : next.s = cpuStep cur.s i
  retired : stepScalar.run cur.m = .ok (some i) next.m
  system : SystemRegistersAgree cur.m next.m

theorem transition16 {p : Preset} {b : Addr} {o o' : Nat} (cur : Cursor canRead p b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 2 ≤ 76) (hw : o + 4 ≤ 76 ∨ o % 4 = 2)
    (wide : isRVC (half p o) = true) (hd : Dec16 p cur.m o i) (rt : Retired canRead cur.m cur.s 2 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed canRead p b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step16 cur.agree cur.board cur.placed o he hr cur.pc hw i wide hd hret, hsys⟩⟩

theorem transition32 {p : Preset} {b : Addr} {o o' : Nat} (cur : Cursor canRead p b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 4 ≤ 76) (wide : isRVC (half p o) = false)
    (hd : Dec32 p cur.m o i) (rt : Retired canRead cur.m cur.s 4 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed canRead p b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step32 cur.agree cur.board cur.placed o he hr cur.pc i wide hd hret, hsys⟩⟩

theorem chain {p : Preset} {b : Addr} {o o' : Nat} {c : Cursor canRead p b o} {i : instruction}
    (t : Transition (off' := o') c i) (hn : isRetIns i = false) {mf sf es}
    (hs : SailWalk canRead t.next.m t.next.s mf sf es)
    {ev : Event} (he : ⟨c.s.pc, c.s.reg 2, accesses c.s i, none⟩ = ev) :
    SailWalk canRead c.m c.s mf sf (ev :: es) := by
  rw [← he]
  exact .step hn t.retired t.cpu t.next.agree hs

theorem noAccess {p : Preset} {b : Addr} {o : Nat} (c : Cursor canRead p b o) (i : instruction)
    {sp} (hs : c.s.reg 2 = sp) (ha : accesses c.s i = []) :
    (⟨c.s.pc, c.s.reg 2, accesses c.s i, none⟩ : Event) = evt b o sp := by rw [c.pc, hs, ha]; rfl


structure BodyStart (e : Env) (m : Memory) (a : Args) where
  cur : Cursor e.canRead a.preset e.base (if fits m a then 38 else 68)
  chainTo : ∀ {mf sf es}, SailWalk e.canRead cur.m cur.s mf sf es →
    SailWalk e.canRead e.sail e.cpu mf sf (headEvents e a ++ es)
  sp : cur.s.reg 2 = frameSp e.cpu
  count : cur.s.reg 5 = addr (u64At m a.validators)
  out : cur.s.reg 11 = addr a.size
  memory : cur.s.mem = frameMem e.cpu
  system : SystemRegistersAgree e.sail cur.m
  preserved : ∀ r : Reg, r ≠ 2 → r ≠ 5 → r ≠ 6 → cur.s.reg r = e.cpu.reg r

private theorem branchReg (s : CPU) (r : Reg) : (cpuStep s branch).reg r = s.reg r := by
  simp only [cpuStep]
  split <;> rfl

private theorem noOffset : (0 : BitVec 12).signExtend 64 = 0#64 := rfl

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem bodyStart (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) : Nonempty (BodyStart e m a) := by
  obtain ⟨hm, hv⟩ := ha
  have b0 : ScalarBoard e.sail := hm.board ▸ hv.board
  have ag0 : Agrees e.canRead e.sail e.cpu := by
    change StateAgrees e.canRead e.sail e.cpu
    rw [← hm.view]
    exact hv.view
  have pl0 : Placed e.canRead a.preset e.base e.cpu.mem := hm.placed ▸ hv.placed
  have pc0 : e.cpu.pc = e.base + addr 0 := by rw [hv.pc, hm.entryOffset]
  let c0 : Cursor e.canRead a.preset e.base 0 := ⟨e.sail, e.cpu, b0, ag0, pl0, pc0⟩
  let n := u64At m a.validators
  let sp := frameSp e.cpu
  let slot := frameSlot e.cpu
  obtain ⟨winStack, alStack, fitStack, inStack⟩ := frameFacts hv.stackBound hv.stackRAM hv.spAligned
  have hmem := funext hv.memory
  have hin : e.cpu.reg 10 = addr a.validators := hv.argRegs 0 (by change 0 < 2; decide)
  have hout : e.cpu.reg 11 = addr a.size := hv.argRegs 1 (by change 1 < 2; decide)
  have hfitIn := he.2.1
  have hinLt : a.validators < 2 ^ 64 := by unfold Fits at hfitIn; omega
  have hwinIn : RAMWindow (addr a.validators) 8 :=
    ramOfBytes _ hfitIn (fun p hp => hm.dataRAM p (hv.readPerm p hp))
  have halIn : (addr a.validators).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinLt]
    exact he.1
  have hspanIn : canReadSpan e.canRead (addr a.validators) 8 = true := by
    apply bytePermissions
    intro j hj
    exact hv.readPerm _ (wordIn hfitIn hj)
  have hread : read64Mem (frameMem e.cpu) (addr a.validators) = addr n := by
    have heq : read64Mem (frameMem e.cpu) (addr a.validators) = read64Mem m (addr a.validators) := by
      apply readWordEq
      intro j hj
      change store64Mem e.cpu.mem slot (e.cpu.reg 1) (addr a.validators + addr j) = _
      rw [← show addr slot.toNat = slot by simp [addr], store64Mem_outside _ _ _ fitStack]
      · exact hv.memory _
      · intro hs
        exact (hv.stackApart _ (inStack _ hs)).2.1 (wordIn hfitIn hj)
    rw [heq, read64Mem_eq_ofNat_u64At _ _ hfitIn]
  have hframeLoad : Placed e.canRead a.preset e.base (frameMem e.cpu) := by
    exact keepImage pl0 fitStack _ (fun p hp => by
      have h := (hv.stackApart p (inStack p hp)).1
      simpa only [image, hm.size] using h)
  have hbAlign : Sail.BitVec.access (e.base + addr 68) 0 = 0#1 := by
    have hnat := pcNat pl0 (off := 68) (by decide)
    have htwo : (e.base + addr 68).toNat % 2 = 0 := by rw [hnat]; have := pl0.aligned; omega
    exact access0_of_mod2 htwo
  obtain ⟨t0⟩ := transition16 c0 (subSp) (o' := 2)
    (by decide) (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec16 a.preset c0.m c0.board).1)
    (retireSubSp c0.m c0.s c0.agree c0.board)
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c0.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c0.placed)
  let c1 := t0.next
  have sp1 : c1.s.reg 2 = sp := by
    rw [t0.cpu]
    change (cpuPut (cpuAdvance c0.s 2) 2 (c0.s.reg 2 + 0xffffffffffffffe0#64)).reg 2 = _
    rw [putSelf c0.s 2 2 _ (by decide)]
    change e.cpu.reg 2 + 0xffffffffffffffe0#64 = e.cpu.reg 2 - 32
    bv_omega
  have ra1 : c1.s.reg 1 = e.cpu.reg 1 := by rw [t0.cpu]; exact putOther c0.s 2 2 1 _ (by decide)
  have mem1 : c1.s.mem = e.cpu.mem := by rw [t0.cpu]; simp only [cpuStep, cpuPut_mem, cpuAdvance_mem]; rfl
  obtain ⟨t1⟩ := transition16 c1 (saveRa) (o' := 4)
    (by decide) (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec16 a.preset c1.m c1.board).2.1)
    (retireSave c1.m c1.s c1.agree c1.board (by rw [sp1]; exact winStack) (by rw [sp1]; exact alStack))
    (advanceAt c1.pc 2)
    (by change Placed e.canRead a.preset e.base (store64Mem c1.s.mem (c1.s.reg 2 + 16#64) (c1.s.reg 1)); rw [sp1, ra1, mem1]; exact hframeLoad)
  let c2 := t1.next
  have sp2 : c2.s.reg 2 = sp := by
    rw [t1.cpu]
    exact sp1
  have mem2 : c2.s.mem = frameMem e.cpu := by
    rw [t1.cpu]
    change store64Mem c1.s.mem (c1.s.reg 2 + 16#64) (c1.s.reg 1) = _
    rw [mem1, sp1, ra1]
    rfl
  have in1 : c1.s.reg 10 = addr a.validators := by
    rw [t0.cpu]
    exact (putOther c0.s 2 2 10 _ (by decide)).trans hin
  have in2 : c2.s.reg 10 = addr a.validators := by
    rw [t1.cpu]
    exact in1
  obtain ⟨t2⟩ := transition32 c2 (loadCount) (o' := 8)
    (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec32 a.preset c2.m c2.board).1)
    (retireCount c2.m c2.s c2.agree c2.board (by rw [in2]; exact hwinIn) (by rw [in2]; exact halIn) (by rw [in2]; exact hspanIn))
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c2.pc 4)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c2.placed)
  let c3 := t2.next
  have sp3 : c3.s.reg 2 = sp := by
    rw [t2.cpu]
    exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 5)).trans sp2
  have count3 : c3.s.reg 5 = addr n := by
    rw [t2.cpu]
    change (cpuPut (cpuAdvance c2.s 4) 5 (read64Mem c2.s.mem (c2.s.reg 10 + 0#64))).reg 5 = _
    rw [putSelf _ _ _ _ (by decide), BitVec.add_zero, mem2, in2, hread]
  have mem3 : c3.s.mem = frameMem e.cpu := by
    rw [t2.cpu]
    simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem2
  obtain ⟨t3⟩ := transition32 c3 (lui 6 0xd8) (o' := 12)
    (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec32 a.preset c3.m c3.board).2.1)
    (retireLui c3.m c3.s c3.agree c3.board 6 0xd8)
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c3.pc 4)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c3.placed)
  let c4 := t3.next
  have sp4 : c4.s.reg 2 = sp := by
    rw [t3.cpu]
    exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 6)).trans sp3
  have count4 : c4.s.reg 5 = addr n := by
    rw [t3.cpu]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans count3
  have v4 : c4.s.reg 6 = 0xd8000#64 := by rw [t3.cpu]; simp only [cpuStep]; exact putSelf _ _ _ _ (by decide)
  have mem4 : c4.s.mem = frameMem e.cpu := by
    rw [t3.cpu]
    simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem3
  obtain ⟨t4⟩ := transition32 c4 (addi 6 6 0x943) (o' := 16)
    (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec32 a.preset c4.m c4.board).2.2.1)
    (retireAddi c4.m c4.s c4.agree c4.board 6 6 0x943)
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c4.pc 4)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c4.placed)
  let c5 := t4.next
  have sp5 : c5.s.reg 2 = sp := by
    rw [t4.cpu]
    exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 6)).trans sp4
  have count5 : c5.s.reg 5 = addr n := by
    rw [t4.cpu]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans count4
  have v5 : c5.s.reg 6 = 0xd7943#64 := by rw [t4.cpu]; simp only [cpuStep]; rw [putSelf _ _ _ _ (by decide), v4]; rfl
  have mem5 : c5.s.mem = frameMem e.cpu := by
    rw [t4.cpu]
    simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem4
  obtain ⟨t5⟩ := transition16 c5 (cslli 6 12) (o' := 18)
    (by decide) (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec16 a.preset c5.m c5.board).2.2.1)
    (retireShift c5.m c5.s c5.agree c5.board 12)
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c5.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c5.placed)
  let c6 := t5.next
  have sp6 : c6.s.reg 2 = sp := by
    rw [t5.cpu]
    exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 6)).trans sp5
  have count6 : c6.s.reg 5 = addr n := by
    rw [t5.cpu]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans count5
  have v6 : c6.s.reg 6 = (0xd7943#64 <<< 12) := by rw [t5.cpu]; simp only [cpuStep]; rw [putSelf _ _ _ _ (by decide), v5]; rfl
  have mem6 : c6.s.mem = frameMem e.cpu := by
    rw [t5.cpu]
    simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem5
  obtain ⟨t6⟩ := transition32 c6 (addi 6 6 0x5e5) (o' := 22)
    (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec32 a.preset c6.m c6.board).2.2.2.1)
    (retireAddi c6.m c6.s c6.agree c6.board 6 6 0x5e5)
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c6.pc 4)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c6.placed)
  let c7 := t6.next
  have sp7 : c7.s.reg 2 = sp := by
    rw [t6.cpu]
    exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 6)).trans sp6
  have count7 : c7.s.reg 5 = addr n := by
    rw [t6.cpu]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans count6
  have v7 : c7.s.reg 6 = ((0xd7943#64 <<< 12) + 0x5e5#64) := by rw [t6.cpu]; simp only [cpuStep]; rw [putSelf _ _ _ _ (by decide), v6]; rfl
  have mem7 : c7.s.mem = frameMem e.cpu := by
    rw [t6.cpu]
    simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem6
  obtain ⟨t7⟩ := transition16 c7 (cslli 6 13) (o' := 24)
    (by decide) (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec16 a.preset c7.m c7.board).2.2.2.1)
    (retireShift c7.m c7.s c7.agree c7.board 13)
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c7.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c7.placed)
  let c8 := t7.next
  have sp8 : c8.s.reg 2 = sp := by
    rw [t7.cpu]
    exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 6)).trans sp7
  have count8 : c8.s.reg 5 = addr n := by
    rw [t7.cpu]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans count7
  have v8 : c8.s.reg 6 = (((0xd7943#64 <<< 12) + 0x5e5#64) <<< 13) := by rw [t7.cpu]; simp only [cpuStep]; rw [putSelf _ _ _ _ (by decide), v7]; rfl
  have mem8 : c8.s.mem = frameMem e.cpu := by
    rw [t7.cpu]
    simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem7
  obtain ⟨t8⟩ := transition32 c8 (addi 6 6 0x179) (o' := 28)
    (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec32 a.preset c8.m c8.board).2.2.2.2.1)
    (retireAddi c8.m c8.s c8.agree c8.board 6 6 0x179)
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c8.pc 4)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c8.placed)
  let c9 := t8.next
  have sp9 : c9.s.reg 2 = sp := by
    rw [t8.cpu]
    exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 6)).trans sp8
  have count9 : c9.s.reg 5 = addr n := by
    rw [t8.cpu]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans count8
  have v9 : c9.s.reg 6 = ((((0xd7943#64 <<< 12) + 0x5e5#64) <<< 13) + 0x179#64) := by rw [t8.cpu]; simp only [cpuStep]; rw [putSelf _ _ _ _ (by decide), v8]; rfl
  have mem9 : c9.s.mem = frameMem e.cpu := by
    rw [t8.cpu]
    simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem8
  obtain ⟨t9⟩ := transition16 c9 (cslli 6 12) (o' := 30)
    (by decide) (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec16 a.preset c9.m c9.board).2.2.2.2.1)
    (retireShift c9.m c9.s c9.agree c9.board 12)
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c9.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c9.placed)
  let c10 := t9.next
  have sp10 : c10.s.reg 2 = sp := by
    rw [t9.cpu]
    exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 6)).trans sp9
  have count10 : c10.s.reg 5 = addr n := by
    rw [t9.cpu]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans count9
  have v10 : c10.s.reg 6 = (((((0xd7943#64 <<< 12) + 0x5e5#64) <<< 13) + 0x179#64) <<< 12) := by rw [t9.cpu]; simp only [cpuStep]; rw [putSelf _ _ _ _ (by decide), v9]; rfl
  have mem10 : c10.s.mem = frameMem e.cpu := by
    rw [t9.cpu]
    simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem9
  obtain ⟨t10⟩ := transition32 c10 (addi 6 6 (limitLow a.preset)) (o' := 34)
    (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec32 a.preset c10.m c10.board).2.2.2.2.2.1)
    (retireAddi c10.m c10.s c10.agree c10.board 6 6 (limitLow a.preset))
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c10.pc 4)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c10.placed)
  let c11 := t10.next
  have sp11 : c11.s.reg 2 = sp := by
    rw [t10.cpu]
    exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 6)).trans sp10
  have count11 : c11.s.reg 5 = addr n := by
    rw [t10.cpu]
    exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans count10
  have v11 : c11.s.reg 6 = addr (maxValidators a.preset) := by rw [t10.cpu]; simp only [cpuStep]; rw [putSelf _ _ _ _ (by decide), v10]; exact limitWord _
  have mem11 : c11.s.mem = frameMem e.cpu := by
    rw [t10.cpu]
    simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem10
  have hbCond : (c11.s.reg 6).toNat < (c11.s.reg 5).toNat ↔ ¬fits m a := by
    rw [v11, count11, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by cases a.preset <;> decide : maxValidators a.preset < 2 ^ 64),
      Nat.mod_eq_of_lt (PubkeyCacheSize.u64At_lt _ _)]
    exact ⟨Nat.not_le.mpr, Nat.lt_of_not_ge⟩
  obtain ⟨t11⟩ := transition32 c11 (branch) (o' := if fits m a then 38 else 68)
    (by decide) (by decide) (by cases a.preset <;> decide)
    ((dec32 a.preset c11.m c11.board).2.2.2.2.2.2.1)
    (retireBranch c11.m c11.s c11.agree c11.board (by rw [c11.pc, BitVec.add_assoc]; exact hbAlign))
    (by
      simp only [cpuStep, hbCond]
      by_cases h : fits m a
      · simpa only [h, not_true_eq_false, ite_false, ite_true] using advanceAt c11.pc 4
      · rw [ite_eq_right h]
        simp only [h, not_false_eq_true, ite_true]
        rw [c11.pc, BitVec.add_assoc]
        rfl)
    (by by_cases h : (c11.s.reg 6).toNat < (c11.s.reg 5).toNat <;> simpa only [cpuStep, h, ite_true, ite_false, cpuAdvance_mem] using c11.placed)
  let c12 := t11.next
  have sp12 : c12.s.reg 2 = sp := by
    rw [t11.cpu]
    exact (branchReg _ _).trans sp11
  have count12 : c12.s.reg 5 = addr n := by
    rw [t11.cpu]
    exact (branchReg _ _).trans count11
  have mem12 : c12.s.mem = frameMem e.cpu := by
    rw [t11.cpu]
    by_cases h : fits m a <;> simpa only [cpuStep, hbCond, h, not_true_eq_false, not_false_eq_true, ite_true, ite_false, cpuAdvance_mem] using mem11
  have preserved (r : Reg) (h2 : r ≠ 2) (h5 : r ≠ 5) (h6 : r ≠ 6) :
      c12.s.reg r = e.cpu.reg r := by
    calc
      _ = c11.s.reg r := by
        rw [t11.cpu]
        by_cases h : fits m a <;>
          simp only [cpuStep, hbCond, h, not_true_eq_false, not_false_eq_true, ite_true, ite_false, cpuAdvance_reg] <;> rfl
      _ = c10.s.reg r := by rw [t10.cpu]; exact putOther _ _ _ _ _ h6
      _ = c9.s.reg r := by rw [t9.cpu]; exact putOther _ _ _ _ _ h6
      _ = c8.s.reg r := by rw [t8.cpu]; exact putOther _ _ _ _ _ h6
      _ = c7.s.reg r := by rw [t7.cpu]; exact putOther _ _ _ _ _ h6
      _ = c6.s.reg r := by rw [t6.cpu]; exact putOther _ _ _ _ _ h6
      _ = c5.s.reg r := by rw [t5.cpu]; exact putOther _ _ _ _ _ h6
      _ = c4.s.reg r := by rw [t4.cpu]; exact putOther _ _ _ _ _ h6
      _ = c3.s.reg r := by rw [t3.cpu]; exact putOther _ _ _ _ _ h6
      _ = c2.s.reg r := by rw [t2.cpu]; exact putOther _ _ _ _ _ h5
      _ = c1.s.reg r := by rw [t1.cpu]; rfl
      _ = c0.s.reg r := by rw [t0.cpu]; exact putOther _ _ _ _ _ h2
  have hsys : SystemRegistersAgree e.sail c12.m := (((((((((((t0.system.trans t1.system).trans t2.system).trans t3.system).trans t4.system).trans t5.system).trans t6.system).trans t7.system).trans t8.system).trans t9.system).trans t10.system).trans t11.system)
  refine ⟨⟨c12, ?_, sp12, count12, (preserved 11 (by decide) (by decide) (by decide)).trans hout,
    mem12, hsys, preserved⟩⟩
  intro mf sf es walk
  simp only [headEvents, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  refine chain t0 rfl ?_ (noAccess c0 _ rfl rfl)
  refine chain t1 rfl ?_ (by simp only [c1.pc, sp1, accesses, evt, frameSlot] <;> rfl)
  refine chain t2 rfl ?_ (by simp only [c2.pc, sp2, in2, accesses, evt, noOffset, BitVec.add_zero] <;> rfl)
  refine chain t3 rfl ?_ (noAccess c3 _ sp3 rfl)
  refine chain t4 rfl ?_ (noAccess c4 _ sp4 rfl)
  refine chain t5 rfl ?_ (noAccess c5 _ sp5 rfl)
  refine chain t6 rfl ?_ (noAccess c6 _ sp6 rfl)
  refine chain t7 rfl ?_ (noAccess c7 _ sp7 rfl)
  refine chain t8 rfl ?_ (noAccess c8 _ sp8 rfl)
  refine chain t9 rfl ?_ (noAccess c9 _ sp9 rfl)
  refine chain t10 rfl ?_ (noAccess c10 _ sp10 rfl)
  exact chain t11 rfl walk (noAccess c11 _ sp11 rfl)


def Cursor.reindex {p : Preset} {b : Addr} {o o' : Nat}
    (c : Cursor canRead p b o) (eq : o = o') : Cursor canRead p b o' :=
  ⟨c.m, c.s, c.board, c.agree, c.placed, eq ▸ c.pc⟩

private theorem restore {e : Env} {p : Preset} {o : Nat} (c : Cursor e.canRead p e.base o)
    (hcase : o = 62 ∨ o = 70) (hsp : c.s.reg 2 = frameSp e.cpu)
    (hwin : RAMWindow (frameSlot e.cpu) 8) (hal : (frameSlot e.cpu).toNat % 8 = 0)
    (hspan : canReadSpan e.canRead (frameSlot e.cpu) 8 = true)
    (hread : read64Mem c.s.mem (frameSlot e.cpu) = e.cpu.reg 1)
    (hra : (e.cpu.reg 1).toNat % 2 = 0) :
    ∃ final : Final,
      SailWalk e.canRead c.m c.s final.sail final.cpu
        [evt e.base o (frameSp e.cpu) [⟨false, frameSlot e.cpu, 8⟩],
          evt e.base (o + 2) (frameSp e.cpu), evt e.base (o + 4) (e.cpu.reg 2)] ∧
      final.cpu.pc = e.cpu.reg 1 ∧ final.cpu.reg 1 = e.cpu.reg 1 ∧
      final.cpu.reg 2 = e.cpu.reg 2 ∧ final.cpu.mem = c.s.mem ∧
      SystemRegistersAgree c.m final.sail ∧
      ∀ r : Reg, r ≠ 1 → r ≠ 2 → final.cpu.reg r = c.s.reg r := by
  have wide1 : isRVC (half p o) = true := by rcases hcase with rfl | rfl <;> cases p <;> decide
  have dec1 : Dec16 p c.m o restoreRa := by
    rcases hcase with rfl | rfl
    · exact (dec16 p c.m c.board).2.2.2.2.2.2.2.1
    · exact (dec16 p c.m c.board).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨t1⟩ := transition16 c restoreRa (o' := o + 2) (by omega) (by omega) (by omega) wide1 dec1
    (retireRestore c.m c.s c.agree c.board (by rw [hsp]; exact hwin) (by rw [hsp]; exact hal) (by rw [hsp]; exact hspan))
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c.placed)
  let c1 := t1.next
  have sp1 : c1.s.reg 2 = frameSp e.cpu := by rw [t1.cpu]; exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 1)).trans hsp
  have ra1 : c1.s.reg 1 = e.cpu.reg 1 := by
    rw [t1.cpu]
    change (cpuPut (cpuAdvance c.s 2) 1 (read64Mem c.s.mem (c.s.reg 2 + 16#64))).reg 1 = _
    rw [putSelf _ _ _ _ (by decide), hsp]
    exact hread
  have wide2 : isRVC (half p (o + 2)) = true := by rcases hcase with rfl | rfl <;> cases p <;> decide
  have dec2 : Dec16 p c1.m (o + 2) addSp := by
    rcases hcase with rfl | rfl
    · exact (dec16 p c1.m c1.board).2.2.2.2.2.2.2.2.1
    · exact (dec16 p c1.m c1.board).2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨t2⟩ := transition16 c1 addSp (o' := o + 4) (by omega) (by omega) (by omega) wide2 dec2
    (retireAddSp c1.m c1.s c1.agree c1.board)
    (by simp only [cpuStep, cpuPut_pc]; simpa only [Nat.add_assoc] using advanceAt c1.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c1.placed)
  let c2 := t2.next
  have sp2 : c2.s.reg 2 = e.cpu.reg 2 := by
    rw [t2.cpu]
    change (cpuPut (cpuAdvance c1.s 2) 2 (c1.s.reg 2 + 32#64)).reg 2 = _
    rw [putSelf _ _ _ _ (by decide), sp1]
    unfold frameSp
    bv_omega
  have ra2 : c2.s.reg 1 = e.cpu.reg 1 := by rw [t2.cpu]; exact (putOther _ _ _ _ _ (by decide : (1 : Reg) ≠ 2)).trans ra1
  have wide3 : isRVC (half p (o + 4)) = true := by rcases hcase with rfl | rfl <;> cases p <;> decide
  have dec3 : Dec16 p c2.m (o + 4) returnInst := by
    rcases hcase with rfl | rfl
    · exact (dec16 p c2.m c2.board).2.2.2.2.2.2.2.2.2.1
    · exact (dec16 p c2.m c2.board).2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨mf, hret, _, agf, hsys⟩ := retireReturn c2.m c2.s c2.agree c2.board (by rw [ra2]; exact hra)
  have hstep := step16 c2.agree c2.board c2.placed (o + 4) (by omega) (by omega) c2.pc
    (by omega) returnInst wide3 dec3 hret
  let sf := cpuStep c2.s returnInst
  have hpc : sf.pc = e.cpu.reg 1 := by
    change c2.s.reg 1 &&& ~~~(1#64) = _
    rw [ra2]
    exact evenMask _ hra

  refine ⟨⟨mf, sf⟩, ?_, hpc, ra2, sp2, ?_, t1.system.trans (t2.system.trans hsys), ?_⟩
  · refine chain t1 rfl ?_ (by simp only [accesses, c.pc, hsp, evt, frameSlot] <;> rfl)
    refine chain t2 rfl ?_ (noAccess c1 _ sp1 rfl)
    rw [← noAccess c2 returnInst sp2 rfl]
    exact .last rfl hstep rfl agf
  · change c2.s.mem = c.s.mem
    rw [t2.cpu, cpuStep, cpuPut_mem, cpuAdvance_mem, t1.cpu, cpuStep, cpuPut_mem, cpuAdvance_mem]
  · intro r h1 h2
    change c2.s.reg r = c.s.reg r
    calc
      _ = c1.s.reg r := by rw [t2.cpu]; exact putOther _ _ _ _ _ h2
      _ = _ := by rw [t1.cpu]; exact putOther _ _ _ _ _ h1

structure Replay (e : Env) (m : Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e a (decide (fits m a)))
  ret : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  status : final.cpu.reg 10 = if fits m a then 0 else 4
  memory : final.cpu.mem = if fits m a then store64Mem (frameMem e.cpu) (addr a.size)
    (addr (exactSize a.preset (u64At m a.validators))) else frameMem e.cpu

private theorem preservedReturn (e : Env) (f : Final) (hp : f.cpu.pc = e.cpu.reg 1)
    (h1 : f.cpu.reg 1 = e.cpu.reg 1) (h2 : f.cpu.reg 2 = e.cpu.reg 2)
    (hr : ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 10 → r ≠ 1 → r ≠ 2 → f.cpu.reg r = e.cpu.reg r) :
    Returned e f := by
  refine ⟨hp, ?_⟩
  intro r h
  have truth : ∀ k : Fin lp64dPreservedRegs.length, let v := BitVec.ofNat 5 lp64dPreservedRegs[k.val];
    v = 1 ∨ v = 2 ∨ (v ≠ 5 ∧ v ≠ 6 ∧ v ≠ 10 ∧ v ≠ 1 ∧ v ≠ 2) := by decide
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  rcases truth ⟨k, hk⟩ with ht | ht | ⟨h5, h6, h10, h1', h2'⟩
  · rw [ht]; exact h1
  · rw [ht]; exact h2
  · exact hr _ h5 h6 h10 h1' h2'

theorem replay (e : Env) (m : Memory) (a : Args) (ha : admitted e m a) (he : entry m a) :
    Nonempty (Replay e m a) := by
  obtain ⟨start⟩ := bodyStart e m a ha he
  obtain ⟨hm, hv⟩ := ha
  obtain ⟨winStack, alStack, fitStack, inStack⟩ := frameFacts hv.stackBound hv.stackRAM hv.spAligned
  have hspanStack : canReadSpan e.canRead (frameSlot e.cpu) 8 = true := by
    apply bytePermissions
    intro j hj
    exact (hv.stackPerm _ (inStack _ (addressIn fitStack hj))).1
  have saved := readSaved e.cpu.mem (frameSlot e.cpu) (e.cpu.reg 1) fitStack
  let n := u64At m a.validators
  let sp := frameSp e.cpu
  let v := addr (exactSize a.preset n)
  have houtfit := he.2.2.2.1
  have houtlt : a.size < 2 ^ 64 := by unfold Fits at houtfit; omega
  have houtfit' : Fits (addr a.size).toNat 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt houtlt]
    exact houtfit
  have houtal : (addr a.size).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt houtlt]
    exact he.2.2.1
  have houtRAM : RAMWindow (addr a.size) 8 :=
    ramOfBytes _ houtfit (fun q hq => hm.dataRAM q (hv.writePerm q hq).1)
  by_cases hf : fits m a
  · obtain ⟨c0, hc0⟩ : ∃ c : Cursor e.canRead a.preset e.base 38, c = start.cur.reindex (by simp [hf]) :=
      ⟨_, rfl⟩
    have pcpu : c0.s = start.cur.s := by rw [hc0] <;> rfl
    have psail : c0.m = start.cur.m := by rw [hc0] <;> rfl
    have sp0 : c0.s.reg 2 = sp := by rw [pcpu]; exact start.sp
    have mem0 : c0.s.mem = frameMem e.cpu := by rw [pcpu]; exact start.memory
    have count0 : c0.s.reg 5 = addr n := by rw [pcpu]; exact start.count
    have out0 : c0.s.reg 11 = addr a.size := by rw [pcpu]; exact start.out
    obtain ⟨t0⟩ := transition32 c0 (addi 6 0 152) (o' := 42)
      (by decide) (by decide) (by cases a.preset <;> decide) ((dec32 a.preset c0.m c0.board).2.2.2.2.2.2.2.1)
      (retireAddi c0.m c0.s c0.agree c0.board 6 0 152)
      (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c0.pc 4)
      (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c0.placed)
    let c1 := t0.next
    have sp1 : c1.s.reg 2 = sp := by rw [t0.cpu]; exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 6)).trans sp0
    have out1 : c1.s.reg 11 = addr a.size := by rw [t0.cpu]; exact (putOther _ _ _ _ _ (by decide : (11 : Reg) ≠ 6)).trans out0
    have mem1 : c1.s.mem = frameMem e.cpu := by
      rw [t0.cpu]
      simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem0
    have v1 : c1.s.reg 6 = 152#64 := by rw [t0.cpu]; exact putSelf _ _ _ _ (by decide)
    have count1 : c1.s.reg 5 = addr n := by rw [t0.cpu]; exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans count0
    obtain ⟨t1⟩ := transition32 c1 (multiply) (o' := 46)
      (by decide) (by decide) (by cases a.preset <;> decide) (decMul a.preset c1.m c1.board)
      (retireMultiply c1.m c1.s c1.agree c1.board v1)
      (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c1.pc 4)
      (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c1.placed)
    let c2 := t1.next
    have sp2 : c2.s.reg 2 = sp := by rw [t1.cpu]; exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 5)).trans sp1
    have out2 : c2.s.reg 11 = addr a.size := by rw [t1.cpu]; exact (putOther _ _ _ _ _ (by decide : (11 : Reg) ≠ 5)).trans out1
    have mem2 : c2.s.mem = frameMem e.cpu := by
      rw [t1.cpu]
      simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem1
    have prod2 : c2.s.reg 5 = addr n * 152#64 := by rw [t1.cpu]; simp only [cpuStep, putSelf _ _ 5 _ (by decide), count1, v1]
    obtain ⟨t2⟩ := transition32 c2 (lui 6 (prefixHi a.preset)) (o' := 50)
      (by decide) (by decide) (by cases a.preset <;> decide) ((dec32 a.preset c2.m c2.board).2.2.2.2.2.2.2.2.1)
      (retireLui c2.m c2.s c2.agree c2.board 6 (prefixHi a.preset))
      (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c2.pc 4)
      (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c2.placed)
    let c3 := t2.next
    have sp3 : c3.s.reg 2 = sp := by rw [t2.cpu]; exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 6)).trans sp2
    have out3 : c3.s.reg 11 = addr a.size := by rw [t2.cpu]; exact (putOther _ _ _ _ _ (by decide : (11 : Reg) ≠ 6)).trans out2
    have mem3 : c3.s.mem = frameMem e.cpu := by
      rw [t2.cpu]
      simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem2
    have prod3 : c3.s.reg 5 = addr n * 152#64 := by rw [t2.cpu]; exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans prod2
    have hi3 : c3.s.reg 6 = ((prefixHi a.preset ++ 0#12).signExtend 64 : Addr) := by rw [t2.cpu]; exact putSelf _ _ _ _ (by decide)
    obtain ⟨t3⟩ := transition32 c3 (addi 6 6 (prefixLow a.preset)) (o' := 54)
      (by decide) (by decide) (by cases a.preset <;> decide) ((dec32 a.preset c3.m c3.board).2.2.2.2.2.2.2.2.2.1)
      (retireAddi c3.m c3.s c3.agree c3.board 6 6 (prefixLow a.preset))
      (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c3.pc 4)
      (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c3.placed)
    let c4 := t3.next
    have sp4 : c4.s.reg 2 = sp := by rw [t3.cpu]; exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 6)).trans sp3
    have out4 : c4.s.reg 11 = addr a.size := by rw [t3.cpu]; exact (putOther _ _ _ _ _ (by decide : (11 : Reg) ≠ 6)).trans out3
    have mem4 : c4.s.mem = frameMem e.cpu := by
      rw [t3.cpu]
      simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem3
    have prod4 : c4.s.reg 5 = addr n * 152#64 := by rw [t3.cpu]; exact (putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)).trans prod3
    have fixed4 : c4.s.reg 6 = addr (fixedBytes a.preset) := by rw [t3.cpu]; simp only [cpuStep, putSelf _ _ 6 _ (by decide), hi3]; exact prefixWord _
    obtain ⟨t4⟩ := transition16 c4 (addFixed) (o' := 56)
      (by decide) (by decide) (by decide) (by cases a.preset <;> decide) ((dec16 a.preset c4.m c4.board).2.2.2.2.2.1)
      (retireAddFixed c4.m c4.s c4.agree c4.board)
      (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c4.pc 2)
      (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c4.placed)
    let c5 := t4.next
    have sp5 : c5.s.reg 2 = sp := by rw [t4.cpu]; exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 5)).trans sp4
    have out5 : c5.s.reg 11 = addr a.size := by rw [t4.cpu]; exact (putOther _ _ _ _ _ (by decide : (11 : Reg) ≠ 5)).trans out4
    have mem5 : c5.s.mem = frameMem e.cpu := by
      rw [t4.cpu]
      simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem4
    have size5 : c5.s.reg 5 = v := by rw [t4.cpu]; simp only [cpuStep, putSelf _ _ 5 _ (by decide), prod4, fixed4]; exact sizeWord _ _
    obtain ⟨t5⟩ := transition32 c5 (storeSize) (o' := 60)
      (by decide) (by decide) (by cases a.preset <;> decide) ((dec32 a.preset c5.m c5.board).2.2.2.2.2.2.2.2.2.2)
      (retireWrite c5.m c5.s c5.agree c5.board (by rw [out5]; exact houtRAM) (by rw [out5]; exact houtal))
      (advanceAt c5.pc 4)
      (by
        change Placed e.canRead a.preset e.base (store64Mem c5.s.mem (c5.s.reg 11 + 0#64) (c5.s.reg 5))
        rw [BitVec.add_zero, out5]
        apply keepImage c5.placed houtfit'
        intro q hq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt houtlt] at hq
        simpa only [image, hm.size] using hv.dataApart q hq)
    let c6 := t5.next
    have sp6 : c6.s.reg 2 = sp := by rw [t5.cpu]; exact sp5
    have mem6 : c6.s.mem = store64Mem (frameMem e.cpu) (addr a.size) v := by
      rw [t5.cpu]
      change store64Mem c5.s.mem (c5.s.reg 11 + 0#64) (c5.s.reg 5) = _
      rw [BitVec.add_zero, out5, size5, mem5]
    obtain ⟨t6⟩ := transition16 c6 (cStatus 0) (o' := 62)
      (by decide) (by decide) (by decide) (by cases a.preset <;> decide) ((dec16 a.preset c6.m c6.board).2.2.2.2.2.2.1)
      (retireStatus c6.m c6.s c6.agree c6.board 0 (by simp))
      (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c6.pc 2)
      (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c6.placed)
    let c7 := t6.next
    have sp7 : c7.s.reg 2 = sp := by rw [t6.cpu]; exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 10)).trans sp6
    have mem7 : c7.s.mem = store64Mem (frameMem e.cpu) (addr a.size) v := by
      rw [t6.cpu]
      simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem6
    have hsread : read64Mem c7.s.mem (frameSlot e.cpu) = e.cpu.reg 1 := by
      rw [mem7]
      apply Eq.trans _ saved
      apply readWordEq
      intro j hj
      apply store64Mem_outside _ _ _ houtfit
      exact (hv.stackApart _ (inStack _ (addressIn fitStack hj))).2.2
    obtain ⟨f, walk, pc, ra, rsp, mem, hsys, reg⟩ := restore c7 (Or.inl rfl) sp7 winStack alStack hspanStack hsread hv.raEven
    have pre : SailWalk e.canRead c0.m c0.s f.sail f.cpu (tailEvents e a true) := by
      simp only [tailEvents, ite_true]
      refine chain t0 rfl ?_ (noAccess c0 _ sp0 rfl)
      refine chain t1 rfl ?_ (noAccess c1 _ sp1 rfl)
      refine chain t2 rfl ?_ (noAccess c2 _ sp2 rfl)
      refine chain t3 rfl ?_ (noAccess c3 _ sp3 rfl)
      refine chain t4 rfl ?_ (noAccess c4 _ sp4 rfl)
      refine chain t5 rfl ?_ (by simp only [c5.pc, sp5, out5, accesses, evt, noOffset, BitVec.add_zero]; rfl)
      exact chain t6 rfl walk (noAccess c6 _ sp6 rfl)
    have hr (r : Reg) (h5 : r ≠ 5) (h6 : r ≠ 6) (h10 : r ≠ 10) (h1 : r ≠ 1) (h2 : r ≠ 2) :
        f.cpu.reg r = e.cpu.reg r := by
      calc
        _ = c7.s.reg r := reg r h1 h2
        _ = c6.s.reg r := by rw [t6.cpu]; exact putOther _ _ _ _ _ h10
        _ = c5.s.reg r := by rw [t5.cpu]; rfl
        _ = c4.s.reg r := by rw [t4.cpu]; exact putOther _ _ _ _ _ h5
        _ = c3.s.reg r := by rw [t3.cpu]; exact putOther _ _ _ _ _ h6
        _ = c2.s.reg r := by rw [t2.cpu]; exact putOther _ _ _ _ _ h6
        _ = c1.s.reg r := by rw [t1.cpu]; exact putOther _ _ _ _ _ h5
        _ = c0.s.reg r := by rw [t0.cpu]; exact putOther _ _ _ _ _ h6
        _ = _ := by rw [pcpu]; exact start.preserved r h2 h5 h6
    have initialSystem : SystemRegistersAgree e.sail c0.m := by
      rw [psail]
      exact start.system
    have finalSystem := initialSystem.trans (((((((t0.system.trans t1.system).trans t2.system).trans t3.system).trans t4.system).trans t5.system).trans t6.system).trans hsys)
    refine ⟨⟨f, ?_, ⟨preservedReturn e f pc ra rsp hr, finalSystem⟩, ?_, ?_⟩⟩
    · have pre' : SailWalk e.canRead start.cur.m start.cur.s f.sail f.cpu (tailEvents e a true) := by rwa [← psail, ← pcpu]
      simpa only [events, hf, decide_true] using start.chainTo pre'
    · rw [ite_eq_left hf, reg 10 (by decide) (by decide), t6.cpu]
      exact putSelf _ _ _ _ (by decide)
    · rw [ite_eq_left hf, mem, mem7]
  · obtain ⟨c0, hc0⟩ : ∃ c : Cursor e.canRead a.preset e.base 68, c = start.cur.reindex (by simp [hf]) :=
      ⟨_, rfl⟩
    have pcpu : c0.s = start.cur.s := by rw [hc0] <;> rfl
    have psail : c0.m = start.cur.m := by rw [hc0] <;> rfl
    have sp0 : c0.s.reg 2 = sp := by rw [pcpu]; exact start.sp
    have mem0 : c0.s.mem = frameMem e.cpu := by rw [pcpu]; exact start.memory
    obtain ⟨t⟩ := transition16 c0 (cStatus 4) (o' := 70) (by decide) (by decide) (by decide)
      (by cases a.preset <;> decide) (dec16 a.preset c0.m c0.board).2.2.2.2.2.2.2.2.2.2.1
      (retireStatus c0.m c0.s c0.agree c0.board 4 (by simp))
      (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c0.pc 2)
      (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c0.placed)
    let c1 := t.next
    have sp1 : c1.s.reg 2 = sp := by rw [t.cpu]; exact (putOther _ _ _ _ _ (by decide : (2 : Reg) ≠ 10)).trans sp0
    have mem1 : c1.s.mem = frameMem e.cpu := by rw [t.cpu]; simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using mem0
    obtain ⟨f, walk, pc, ra, rsp, mem, hsys, reg⟩ := restore c1 (Or.inr rfl) sp1 winStack alStack hspanStack
      (by rw [mem1]; exact saved) hv.raEven
    have pre : SailWalk e.canRead c0.m c0.s f.sail f.cpu (tailEvents e a false) :=
      chain t rfl walk (noAccess c0 _ sp0 rfl)
    have hr (r : Reg) (h5 : r ≠ 5) (h6 : r ≠ 6) (h10 : r ≠ 10) (h1 : r ≠ 1) (h2 : r ≠ 2) :
        f.cpu.reg r = e.cpu.reg r := by
      calc
        _ = c1.s.reg r := reg r h1 h2
        _ = c0.s.reg r := by rw [t.cpu]; exact putOther _ _ _ _ _ h10
        _ = _ := by rw [pcpu]; exact start.preserved r h2 h5 h6
    have initialSystem : SystemRegistersAgree e.sail c0.m := by
      rw [psail]
      exact start.system
    have finalSystem := initialSystem.trans (t.system.trans hsys)
    refine ⟨⟨f, ?_, ⟨preservedReturn e f pc ra rsp hr, finalSystem⟩, ?_, ?_⟩⟩
    · have pre' : SailWalk e.canRead start.cur.m start.cur.s f.sail f.cpu (tailEvents e a false) := by rwa [← psail, ← pcpu]
      simpa only [events, hf, decide_false] using start.chainTo pre'
    · rw [ite_eq_right hf, reg 10 (by decide) (by decide), t.cpu]
      exact putSelf _ _ _ _ (by decide)
    · rw [ite_eq_right hf, mem, mem1]

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_size

import LanternProofs.RISCV64.lantern_zero_deltas.Step

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

noncomputable section

set_option maxHeartbeats 2100000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

abbrev Admit (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Admissible (argsList a) 16 (readable m a) (writable m a) e m

abbrev frame (e : Env) : Addr := e.cpu.reg 2#5 - 16#64
abbrev saveRA (e : Env) : Addr := frame e + 8#64

structure Ctx (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Addr) (hi : BitVec 20) (lo : BitVec 12) : Prop where
  entry : Entry m a
  admissible : Admit e m a
  linked : Match e c hi lo

theorem Ctx.argCount {e m a c hi lo} (h : Ctx e m a c hi lo) :
    e.cpu.reg 10#5 = addr a.countPtr := h.admissible.argRegs 0 (by simp [argsList])

theorem Ctx.argList {e m a c hi lo} (h : Ctx e m a c hi lo) :
    e.cpu.reg 11#5 = addr a.list := h.admissible.argRegs 1 (by simp [argsList])

theorem Ctx.ready {e m a c hi lo} (h : Ctx e m a c hi lo) :
    Ready e hi lo e.sail e.cpu := by
  have ha := h.admissible
  have hm := h.linked
  refine ⟨hm.board ▸ ha.board, hm.view ▸ ha.view, ?_, hm.imageRead ▸ ha.imageRead⟩
  change Loaded e hi lo
  exact hm.loaded ▸ ha.placed

theorem Ctx.start {e m a c hi lo} (h : Ctx e m a c hi lo) : e.cpu.pc = pcAt e 0 := by
  rw [h.admissible.pc, h.linked.entry]

theorem frameNat {e m a c hi lo} (h : Ctx e m a c hi lo) : (frame e).toNat = (e.cpu.reg 2#5).toNat - 16 := by
  have hs : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat := h.admissible.stackRAM.1
  have hh : 16 ≤ (e.cpu.reg 2#5).toNat := by omega
  exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr hh)

theorem frameWindow {e m a c hi lo} (h : Ctx e m a c hi lo) : RAMWindow (frame e) 16 := by
  have hs : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := h.admissible.stackRAM
  unfold RAMWindow
  rw [frameNat h]
  omega

theorem frameSpan {e m a c hi lo} (h : Ctx e m a c hi lo) {p : Address}
    (hp : Within (frame e).toNat 16 p) : stack e p := by
  unfold stack
  rw [h.admissible.stackBound]
  change (e.cpu.reg 2#5).toNat - 16 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat
  rw [frameNat h] at hp
  unfold Within at hp
  have hs : 16 ≤ (e.cpu.reg 2#5).toNat := by
    have hh : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat := h.admissible.stackRAM.1
    omega
  omega

theorem stackRead {e m a c hi lo} (h : Ctx e m a c hi lo) {p : Address}
    (hp : Within (frame e).toNat 16 p) : e.canRead p 1 = true :=
  (h.admissible.stackPerm p (frameSpan h hp)).1

theorem dataWindow {e m a c hi lo} (h : Ctx e m a c hi lo)
    {base : Nat} (hf : Fits base 8) (hread : ∀ p, Within base 8 p → e.canRead p 1 = true) :
    RAMWindow (addr base) 8 := by
  have hbase : (addr base).toNat = base := Nat.mod_eq_of_lt (by unfold Fits at hf; omega)
  have hlast : (addr (base + 7)).toNat = base + 7 := Nat.mod_eq_of_lt (by unfold Fits at hf; omega)
  have ha : Within base 8 (addr base) := by unfold Within; rw [hbase]; omega
  have hb : Within base 8 (addr (base + 7)) := by unfold Within; rw [hlast]; omega
  have h₀ := h.linked.canReadRAM _ (hread _ ha)
  have h₇ := h.linked.canReadRAM _ (hread _ hb)
  unfold RAMWindow at *
  rw [hbase] at h₀ ⊢
  rw [hlast] at h₇
  omega

theorem wordReady {e m a c hi lo} (h : Ctx e m a c hi lo)
    {base : Nat} (hf : Fits base 8) (hal : base % 8 = 0) (hread : ∀ p, Within base 8 p → e.canRead p 1 = true) :
    RAMWindow (addr base) 8 ∧ (addr base).toNat % 8 = 0 ∧ canReadSpan e.canRead (addr base) 8 = true := by
  refine ⟨dataWindow h hf hread, ?_, ?_⟩
  · have hbase : (addr base).toNat = base := Nat.mod_eq_of_lt (by unfold Fits at hf; omega)
    rwa [hbase]
  · apply canReadBytes
    intro i hi
    apply hread
    simpa only [Nat.add_zero] using addr_within_sub (off := 0) hf (by decide) hi

theorem countReady {e m a c hi lo} (h : Ctx e m a c hi lo) :
    RAMWindow (addr a.countPtr) 8 ∧ (addr a.countPtr).toNat % 8 = 0 ∧
      canReadSpan e.canRead (addr a.countPtr) 8 = true :=
  wordReady h h.entry.countFits h.entry.countAligned (fun p hp => h.admissible.readPerm p (Or.inl hp))

theorem stackWordReady {e m a c hi lo} (h : Ctx e m a c hi lo) (off : Nat)
    (hoff : off + 8 ≤ 16) (hal : off % 8 = 0) :
    RAMWindow (frame e + addr off) 8 ∧ (frame e + addr off).toNat % 8 = 0 ∧
      canReadSpan e.canRead (frame e + addr off) 8 = true := by
  have hw := (frameWindow h).offset hoff
  refine ⟨hw, ?_, ?_⟩
  · have hn : (e.cpu.reg 2#5).toNat % 16 = 0 := h.admissible.spAligned
    have hr : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := h.admissible.stackRAM
    have hsmall : (e.cpu.reg 2#5).toNat - 16 + off < 2 ^ 64 := by
      apply Nat.lt_of_le_of_lt _ (show (0x100000000 : Nat) < 2 ^ 64 by decide)
      have hlow := hr.1
      have hup := hr.2
      omega
    rw [BitVec.toNat_add, frameNat h, show (addr off).toNat = off from Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hsmall]
    omega
  · apply canReadBytes
    intro i hi
    have hf := (frameWindow h).noWrap
    have he : addr (frame e).toNat = frame e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have ha := addr_within_sub (off := off) hf hoff hi
    rw [show addr ((frame e).toNat + off) = addr (frame e).toNat + addr off from (BitVec.ofNat_add _ _), he] at ha
    exact stackRead h ha

theorem stackWriteSafe {e m a c hi lo} (h : Ctx e m a c hi lo) (s : CPU)
    (off : Nat) (hfit : off + 8 ≤ 16) (v : Addr) (p : Address) (hp : ¬stack e p) :
    store64Mem s.mem (frame e + addr off) v p = s.mem p := by
  have hw := (frameWindow h).offset hfit
  have hnat : (frame e + addr off).toNat = (frame e).toNat + off := by
    rw [BitVec.toNat_add, show (addr off).toNat = off from Nat.mod_eq_of_lt (by omega)]
    have := (frameWindow h).noWrap
    exact Nat.mod_eq_of_lt (by omega)
  have haddr : addr (frame e + addr off).toNat = frame e + addr off := by
    simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← haddr]
  apply store64Mem_outside _ _ _ hw.noWrap
  intro hwithin
  apply hp
  apply frameSpan h
  rw [hnat] at hwithin
  unfold Within at *
  omega

theorem loadedAfter {e m a c hi lo} (h : Ctx e m a c hi lo) {s s' : CPU}
    (hl : BytesLoaded e hi lo s)
    (hp : ∀ p, ¬stack e p → ¬writable m a p → s'.mem p = s.mem p) :
    BytesLoaded e hi lo s' := by
  intro i hi'
  have hin : image e (pcAt e i) := by
    unfold image Within
    rw [pcArithmetic h.linked hi', h.linked.elfSize]
    omega
  rw [hp _ (fun hs => (h.admissible.stackApart _ hs).1 hin) (fun hw => h.admissible.dataApart _ hw hin)]
  exact hl i hi'

theorem leafLoadedAfter {e m a c hi lo} (h : Ctx e m a c hi lo) {s s' : CPU}
    (hl : Lantern.RISCV64.lantern_zero.Loaded c s)
    (hp : ∀ p, ¬stack e p → ¬writable m a p → s'.mem p = s.mem p) :
    Lantern.RISCV64.lantern_zero.Loaded c s' := by
  refine ⟨hl.1, hl.2.1, ?_⟩
  intro i hi'
  have his : i < 32 := hi'
  have hr := h.linked.placement.2.2.2.2.2.2.1
  have hin : Within c.toNat 32 (c + addr i) := by
    unfold Within
    rw [BitVec.toNat_add, show (addr i).toNat = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hro := (h.linked.calleePerm _ hin).2
  have hns : ¬stack e (c + addr i) := by
    intro hs
    have he := (h.admissible.stackPerm _ hs).2
    rw [hro] at he
    contradiction
  have hnw : ¬writable m a (c + addr i) := by
    intro hs
    have he := (h.admissible.writePerm _ hs).2
    rw [hro] at he
    contradiction
  rw [hp _ hns hnw]
  exact hl.2.2 i hi'

theorem pcAdd (e : Env) (i j : Nat) : pcAt e i + addr j = pcAt e (i + j) := by
  simp only [pcAt, addr, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem regSame (s : CPU) (d : Reg) (v : Addr) (h : d ≠ 0#5) :
    (cpuPut s d v).reg d = v := reg_writeRegCpu_self s h v

theorem regOther (s : CPU) (d r : Reg) (v : Addr) (_h : r ≠ 0#5) (hd : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := reg_writeRegCpu_other s hd v

def Prefix (e : Env) (m : SailMachine) (s : CPU) (m' : SailMachine) (s' : CPU) (evs : List Event) :=
  ∀ {fS fC rest}, Walk e.canRead false m' s' fS fC rest →
    Walk e.canRead false m s fS fC (evs ++ rest)

theorem prefixStep {e : Env} {m m' m'' : SailMachine} {s s' : CPU} {i : instruction} {vs : List Event}
    (hp : Prefix e m s m' s' vs)
    (hn : instRet i = false) (hnc : instCall i = false)
    (ht : stepScalar.run m' = .ok (some i) m'')
    (ha : StateAgrees e.canRead m'' (cpuStep s' i)) :
    Prefix e m s m'' (cpuStep s' i) (vs ++ [stepEvent false s' i]) := by
  intro fS fC rest hw
  have hh : Walk e.canRead (stepDepth false i) m'' (cpuStep s' i) fS fC rest := by
    simpa only [stepDepth, Bool.false_eq_true, ite_false, hnc] using hw
  rw [List.append_assoc]
  exact hp (Walk.step (Or.inr hn) ht rfl ha hh)

structure Reached (e : Env) (c : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (m : SailMachine) (s : CPU) (evs : List Event) : Prop where
  ready : Ready e hi lo m s
  leafLoaded : Lantern.RISCV64.lantern_zero.Loaded c s
  system : SystemRegistersAgree e.sail m
  compose : Prefix e e.sail e.cpu m s evs

theorem initial {e m a c hi lo} (h : Ctx e m a c hi lo) :
    Reached e c hi lo e.sail e.cpu [] :=
  ⟨h.ready, h.linked.calleeLoaded, fun _ _ => rfl, fun hw => hw⟩

theorem Reached.step {e m a c hi lo} (h : Ctx e m a c hi lo) {mS : SailMachine} {s : CPU} {evs : List Event}
    (hp : Reached e c hi lo mS s evs) {i : instruction} (hn : instRet i = false) (hnc : instCall i = false)
    (hs : StepAt e mS s i)
    (hkeep : ∀ p, ¬stack e p → ¬writable m a p → (cpuStep s i).mem p = s.mem p) :
    ∃ m', Reached e c hi lo m' (cpuStep s i) (evs ++ [stepEvent false s i]) := by
  obtain ⟨m', hrun, hb, ha, hsys⟩ := hs
  exact ⟨m', ⟨⟨hb, ha, loadedAfter h hp.ready.loaded hkeep, hp.ready.executable⟩,
    leafLoadedAfter h hp.leafLoaded hkeep, hp.system.trans hsys, prefixStep hp.compose hn hnc hrun ha⟩⟩

theorem quietData {canRead : Addr → Nat → Bool} {s : CPU} {i : instruction}
    (h : accesses s i = []) : DataReady canRead s i := by
  intro da hd
  rw [h] at hd
  exact (List.not_mem_nil hd).elim

theorem singleData {canRead : Addr → Nat → Bool} {s : CPU} {i : instruction} {d : DataAccess}
    (h : accesses s i = [d]) (hw : RAMWindow d.address d.bytes ∧ d.address.toNat % d.bytes = 0 ∧
      canReadSpan canRead d.address d.bytes = true) : DataReady canRead s i := by
  intro a ha
  rw [h, List.mem_singleton] at ha
  rwa [ha]

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas

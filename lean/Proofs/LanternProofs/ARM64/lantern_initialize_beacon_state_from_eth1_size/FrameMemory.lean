import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Replay

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference Lantern.Reference.GenesisSize

set_option linter.unusedSimpArgs false

theorem readdr (x : BitVec 64) : addr x.toNat = x := by
  unfold addr
  rw [BitVec.ofNat_toNat]
  rfl

def stackBase (e : Env) : BitVec 64 := e.state.sp - 112
def frameSlot (e : Env) (off : Nat) : BitVec 64 := stackBase e + addr off

theorem slotNat (e : Env) (hsp : 112 ≤ e.state.sp.toNat) {off j : Nat}
    (ho : off ≤ 104) (hj : j < 8) :
    (frameSlot e off + addr j).toNat = e.state.sp.toNat - 112 + off + j := by
  unfold frameSlot stackBase
  unfold addr
  bv_omega

theorem slotFits (e : Env) (hsp : 112 ≤ e.state.sp.toNat) {off : Nat} (ho : off ≤ 104) :
    Fits (frameSlot e off).toNat 8 := by
  have hx := slotNat e hsp ho (j := 0) (by decide)
  simp only [show frameSlot e off + addr 0 = frameSlot e off from BitVec.add_zero _, Nat.add_zero] at hx
  unfold Fits
  rw [hx]
  have := e.state.sp.isLt
  omega

theorem slotStack (e : Env) (hb : e.stackBytes = 112) (hsp : 112 ≤ e.state.sp.toNat)
    {off j : Nat} (ho : off ≤ 104) (hj : j < 8) : stack e (frameSlot e off + addr j) := by
  unfold stack
  rw [hb, slotNat e hsp ho hj]
  omega

structure FrameMemory (e : Env) (mem : Arm64.Memory) : Prop where
  outside : ∀ q, ¬stack e q → mem.read8 q = e.state.mem.read8 q
  perms : ∀ q, mem.perm q = e.state.mem.perm q
  ready : ∀ q, e.state.mem.isLazyFree q = false → mem.isLazyFree q = false

theorem FrameMemory.initial (e : Env) : FrameMemory e e.state.mem :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩

theorem withinSlot {e : Env} {off : Nat} (hb : e.stackBytes = 112)
    (hsp : 112 ≤ e.state.sp.toNat) (ho : off ≤ 104) {q : BitVec 64}
    (h : Within (frameSlot e off).toNat 8 q) : stack e q := by
  let j := q.toNat - (frameSlot e off).toNat
  have hj : j < 8 := by unfold Within at h; unfold j; omega
  have hq : q = frameSlot e off + addr j := by
    apply BitVec.eq_of_toNat_eq
    rw [slotNat e hsp ho hj]
    have hx := slotNat e hsp ho (j := 0) (by decide)
    simp only [show frameSlot e off + addr 0 = frameSlot e off from BitVec.add_zero _, Nat.add_zero] at hx
    unfold j
    unfold Within at h
    omega
  rw [hq]
  exact slotStack e hb hsp ho hj

theorem FrameMemory.save {e : Env} {mem : Arm64.Memory} (h : FrameMemory e mem)
    (hb : e.stackBytes = 112) (hsp : 112 ≤ e.state.sp.toNat) {off : Nat} (ho : off ≤ 104)
    (v : BitVec 64) : FrameMemory e (mem.write64 (frameSlot e off) v) := by
  have hadd : addr (frameSlot e off).toNat = frameSlot e off := readdr _
  refine ⟨fun q hq => ?_, fun q => (perm_write64 mem _ q v).trans (h.perms q),
    fun q hq => isLazyFree_write64_false mem _ q v (h.ready q hq)⟩
  rw [← hadd]
  rw [read8_write64_outside mem _ (slotFits e hsp ho) v q
    (fun hu => hq (withinSlot hb hsp ho hu))]
  exact h.outside q hq

theorem FrameMemory.code {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Arm64.Memory} (h : FrameMemory e mem) :
    e.prog.CodeLoaded mem := by
  have loaded := ha.2.loaded
  unfold Program.CodeLoaded at loaded ⊢
  obtain ⟨hal, hfit, hb⟩ := loaded
  refine ⟨hal, hfit, fun i hi => ?_⟩
  let q := e.prog.base + addr i
  obtain ⟨hr, hp, hl⟩ := hb i hi
  have loadBase : e.prog.base = e.base := by rw [ha.1.program]; rfl
  have loadLength : e.prog.code.length = e.textBytes := by
    rw [ha.1.program, ha.1.size, program, ofWords_code_length, Array.length_toList]
  have hi' : i < e.textBytes := loadLength ▸ hi
  have hq : image e q := by
    unfold image Within
    have hnat : q.toNat = e.base.toNat + i := by
      unfold q
      rw [loadBase, BitVec.toNat_add, addr_exact (by have := ha.2.placed; omega)]
      exact Nat.mod_eq_of_lt (by have := ha.2.placed; omega)
    rw [hnat]
    omega
  exact ⟨(h.outside q (fun hs => (ha.2.stackApart q hs).1 hq)).trans hr,
    (h.perms q).trans hp, h.ready q hl⟩

theorem FrameMemory.canWrite1 {e : Env} {mem : Arm64.Memory} (h : FrameMemory e mem) (q : BitVec 64) :
    e.state.mem.canWrite q 1 = true → mem.canWrite q 1 = true := by
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, h.perms]
  exact id

theorem FrameMemory.canRead1 {e : Env} {mem : Arm64.Memory} (h : FrameMemory e mem) (q : BitVec 64) :
    e.state.mem.canRead q 1 = true → mem.canRead q 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Bool.and_true,
    Bool.and_eq_true, Bool.not_eq_true', h.perms]
  exact fun hr => ⟨hr.1, h.ready q hr.2⟩

theorem FrameMemory.slotWrite {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Arm64.Memory} (h : FrameMemory e mem) {off : Nat} (ho : off ≤ 104) :
    mem.canWrite (frameSlot e off) 8 = true :=
  canWrite8_of_canWrite1 mem _ (fun _ hj => h.canWrite1 _
    (ha.2.stackPerm _ (slotStack e ha.2.stackBytes ha.2.stackRoom ho hj)).2)

theorem FrameMemory.slotRead {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Arm64.Memory} (h : FrameMemory e mem) {off : Nat} (ho : off ≤ 104) :
    mem.canRead (frameSlot e off) 8 = true :=
  canRead8_of_canRead1 mem _ (fun _ hj => h.canRead1 _
    (ha.2.stackPerm _ (slotStack e ha.2.stackBytes ha.2.stackRoom ho hj)).1)

theorem readSlotSaved (e : Env) (hsp : 112 ≤ e.state.sp.toNat) {off : Nat} (ho : off ≤ 104)
    (mem : Arm64.Memory) (v : BitVec 64) :
    (mem.write64 (frameSlot e off) v).read64 (frameSlot e off) = v := by
  apply BitVec.eq_of_toNat_eq
  have hv := readLE_write64 mem _ v (slotFits e hsp ho)
  rw [readdr] at hv
  have hr := read64_toNat_eq_u64At (mem.write64 (frameSlot e off) v) _ (fun _ => rfl) (frameSlot e off).toNat
  rw [readdr, hv] at hr
  exact hr

theorem read64Congr (m n : Arm64.Memory) (q : BitVec 64)
    (h : ∀ j < 8, m.read8 (q+addr j) = n.read8 (q+addr j)) : m.read64 q = n.read64 q := by
  unfold Arm64.Memory.read64
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem readOtherSlot (e : Env) (hsp : 112 ≤ e.state.sp.toNat) {off saved : Nat}
    (hw : off ≤ 104) (hs : saved ≤ 104) (hapart : off+8 ≤ saved ∨ saved+8 ≤ off)
    (mem : Arm64.Memory) (v : BitVec 64) :
    (mem.write64 (frameSlot e off) v).read64 (frameSlot e saved) = mem.read64 (frameSlot e saved) := by
  apply read64Congr
  intro j hj
  have hbase := slotNat e hsp hw (j := 0) (by decide)
  simp only [show frameSlot e off + addr 0 = frameSlot e off from BitVec.add_zero _, Nat.add_zero] at hbase
  have haway : ¬Within (frameSlot e off).toNat 8 (frameSlot e saved + addr j) := by
    unfold Within
    rw [hbase, slotNat e hsp hs hj]
    omega
  have hc := read8_write64_outside mem _ (slotFits e hsp hw) v _ haway
  rwa [readdr] at hc

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

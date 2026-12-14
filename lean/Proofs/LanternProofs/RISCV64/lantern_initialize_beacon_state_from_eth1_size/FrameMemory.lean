import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Replay

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def frameBase (e : Env) : Addr := e.cpu.reg 2 - 112

def frameSlot (e : Env) (off : Nat) : Addr := frameBase e + addr off

theorem addrExact {n : Nat} (h : n < 2^64) : (addr n).toNat = n := by
  simp [addr, Nat.mod_eq_of_lt h]

theorem readdr (x : Addr) : addr x.toNat = x := by
  unfold addr
  rw [BitVec.ofNat_toNat]
  rfl

theorem slotNat (e : Env) (hsp : 112 ≤ (e.cpu.reg 2).toNat) {off j : Nat}
    (ho : off ≤ 104) (hj : j < 8) :
    (frameSlot e off + addr j).toNat = (e.cpu.reg 2).toNat - 112 + off + j := by
  unfold frameSlot frameBase addr
  bv_omega

theorem slotBaseNat (e : Env) (hsp : 112 ≤ (e.cpu.reg 2).toNat) {off : Nat}
    (ho : off ≤ 104) : (frameSlot e off).toNat = (e.cpu.reg 2).toNat - 112 + off := by
  have h := slotNat e hsp ho (j := 0) (by decide)
  rw [show frameSlot e off + addr 0 = frameSlot e off from BitVec.add_zero _, Nat.add_zero] at h
  exact h

theorem slotFits (e : Env) (hsp : 112 ≤ (e.cpu.reg 2).toNat) {off : Nat} (ho : off ≤ 104) :
    Fits (frameSlot e off).toNat 8 := by
  unfold Fits
  rw [slotBaseNat e hsp ho]
  have := (e.cpu.reg 2).isLt
  omega

theorem slotInStack (e : Env) (hbound : e.bound = 112) (hsp : 112 ≤ (e.cpu.reg 2).toNat)
    {off : Nat} (ho : off ≤ 104) {q : Addr} (h : Within (frameSlot e off).toNat 8 q) : stack e q := by
  unfold Within at h
  rw [slotBaseNat e hsp ho] at h
  unfold stack
  rw [hbound]
  omega

theorem slotRAMAndAlign {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) {off : Nat} (ho : off ≤ 104) (hal : off % 8 = 0) :
    RAMWindow (frameSlot e off) 8 ∧ (frameSlot e off).toNat % 8 = 0 := by
  have hlow := ha.2.stackRAM.1
  have hhigh := ha.2.stackRAM.2
  have hs := ha.2.spAligned
  have he := slotBaseNat e (by omega) ho
  unfold RAMWindow
  rw [he]
  exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem slotReadPerm {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) {off : Nat} (ho : off ≤ 104) :
    canReadSpan e.canRead (frameSlot e off) 8 = true := by
  apply bytePermissions
  intro j hj
  have hlow := ha.2.stackRAM.1
  have he := slotBaseNat e (by omega) ho
  exact (ha.2.stackPerm _ (slotInStack e ha.2.stackBound (by omega) ho (by
    unfold Within
    rw [slotNat e (by omega) ho hj, he]
    omega))).1

theorem frameStoreOutside {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (mem : Memory) {off : Nat} (ho : off ≤ 104) (v : Addr) (q : Addr) (hq : ¬stack e q) :
    store64Mem mem (frameSlot e off) v q = mem q := by
  have hlow := ha.2.stackRAM.1
  have h := store64Mem_outside mem (frameSlot e off).toNat v (slotFits e (by omega) ho) q
    (fun hv => hq (slotInStack e ha.2.stackBound (by omega) ho hv))
  rwa [readdr] at h

theorem placedOfOutside {e : Env} {m mem mem' : Memory} {a : Args} (ha : admitted e m a)
    (h : Placed a.preset e.canRead e.base mem) (hr : ∀ q, ¬stack e q → mem' q = mem q) :
    Placed a.preset e.canRead e.base mem' := by
  refine ⟨h.window, h.aligned, ?_, h.mapped⟩
  intro j hj
  have hj' := Nat.lt_of_lt_of_le hj (bodyFits a.preset)
  have hq : image e (e.base + addr j) := by
    unfold image Within
    rw [ha.1.size, pcNat h hj']
    omega
  exact (hr _ (fun q => (ha.2.stackApart _ q).1 hq)).trans (h.loaded j hj)

theorem readOwnSlot {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} (ho : off ≤ 104) (mem : Memory) (v : Addr) :
    read64Mem (store64Mem mem (frameSlot e off) v) (frameSlot e off) = v := by
  have hs := ha.2.stackRAM.1
  have hf := slotFits e (by omega) ho
  apply BitVec.eq_of_toNat_eq
  have h := read64Mem_eq_u64At (store64Mem mem (addr (frameSlot e off).toNat) v) _ hf
  rw [u64At_store64Mem _ _ _ hf, readdr] at h
  exact h

theorem readOtherSlot {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off other : Nat} (ho : off ≤ 104) (ho' : other ≤ 104) (hapart : off+8 ≤ other ∨ other+8 ≤ off)
    (mem : Memory) (v : Addr) :
    read64Mem (store64Mem mem (frameSlot e off) v) (frameSlot e other) = read64Mem mem (frameSlot e other) := by
  have hs := ha.2.stackRAM.1
  have hf := slotFits e (by omega) ho
  have ht (j : Nat) (hj : j < 8) :
      store64Mem mem (frameSlot e off) v (frameSlot e other + addr j) = mem (frameSlot e other + addr j) := by
    have h := store64Mem_outside mem (frameSlot e off).toNat v hf (frameSlot e other + addr j)
    rw [readdr] at h
    apply h
    unfold Within
    rw [slotBaseNat e (by omega) ho, slotNat e (by omega) ho' hj]
    omega
  unfold read64Mem
  have hh : frameSlot e other + addr 0 = frameSlot e other := BitVec.add_zero _
  have ht0 := ht 0 (by decide)
  rw [hh] at ht0
  rw [ht0, ht 1 (by decide), ht 2 (by decide), ht 3 (by decide), ht 4 (by decide), ht 5 (by decide),
    ht 6 (by decide), ht 7 (by decide)]

def frameReg (j : Nat) : Reg := if j = 0 then 1 else if j = 1 then 9 else BitVec.ofNat 5 (16+j)

theorem slotDecoded (p : Preset) (k : Fin 11) :
    ∃ r ∈ program p, r.offset = 2*(k.val+1) ∧ r.width = 2 ∧
      r.ins = cSave (BitVec.ofNat 6 (k.val+2)) (frameReg k.val) := by
  have hf : k.val+1 < prologue.length := by
    have := k.isLt
    change k.val+1 < 14
    omega
  refine ⟨prologue[k.val+1], List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem (l := prologue) rfl)), ?_, ?_, ?_⟩
  all_goals
    obtain ⟨k, hk⟩ := k
    have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

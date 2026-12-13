import LanternProofs.RISCV64.lantern_sha256_at.Call
import LanternReference.GetMaxPayloadGasLimit

/-! The linked scalar SHA-at wrapper constructs and passes the exact ByteList. -/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sha256_at

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.Sha256At
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_sha256_at.Decode
open Lantern.Proofs.RISCV64.lantern_sha256_at.Steps

private theorem u64_store_apart (mem : Reference.Memory) (b a : Nat) (v : BitVec 64)
    (fit : Fits b 8) (readFit : Fits a 8) (apart : b + 8 ≤ a ∨ a + 8 ≤ b) :
    u64At (store64Mem mem (addr b) v) a = u64At mem a := by
  apply Lantern.Reference.GetMaxPayloadGasLimit.u64At_congr
  intro i hi
  apply store64Mem_outside _ _ _ fit
  unfold Within addr
  rw [BitVec.toNat_ofNat]
  have ha : a + 8 ≤ 2 ^ 64 := readFit
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private def headerMem (s : CPU) (a : Args) : Reference.Memory :=
  let s0 := store64Mem s.mem (addr a.header) (addr (byteListSize a))
  let s1 := store64Mem s0 (addr (a.header + 8)) (addr (a.bytes - a.header))
  store64Mem s1 (addr (a.header + 16)) (addr a.length)

private theorem headerOutside (s : CPU) (a : Args) (fit : Fits a.header 24)
    (p : Reference.Address) (outside : ¬Within a.header 24 p) :
    headerMem s a p = s.mem p := by
  unfold headerMem
  unfold Fits at fit
  have out (k : Nat) (hk : k + 8 ≤ 24) (mem : Reference.Memory) (value : Addr) :
      store64Mem mem (addr (a.header + k)) value p = mem p :=
    store64Mem_outside mem (a.header+k) value (by unfold Fits; omega) p (by unfold Within at *; omega)
  rw [out 16 (by decide), out 8 (by decide)]
  exact out 0 (by decide) _ _

private theorem headerWords (s : CPU) (a : Args)
    (fit : Fits a.header 24) (good : validSize a) :
    HoldsU64 (headerMem s a) a.header (byteListSize a) ∧
    HoldsU64 (headerMem s a) (a.header + 8) (a.bytes - a.header) ∧
    HoldsU64 (headerMem s a) (a.header + 16) a.length := by
  have h0 : Fits a.header 8 := by unfold Fits at *; omega
  have h1 : Fits (a.header + 8) 8 := by unfold Fits at *; omega
  have h2 : Fits (a.header + 16) 8 := by unfold Fits at *; omega
  have hsize := good.2
  have hcount : a.length < 2 ^ 64 := by have := good.1; omega
  have hoff : a.bytes - a.header < 2 ^ 64 := by unfold byteListSize at hsize; omega
  refine ⟨⟨hsize, ?_⟩, ⟨hoff, ?_⟩, ⟨hcount, ?_⟩⟩
  · unfold headerMem
    rw [u64_store_apart _ _ _ _ h2 h0 (by omega), u64_store_apart _ _ _ _ h1 h0 (by omega),
      u64At_store64Mem _ _ _ h0, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize]
  · unfold headerMem
    rw [u64_store_apart _ _ _ _ h2 h1 (by omega), u64At_store64Mem _ _ _ h1, addr,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff]
  · unfold headerMem
    rw [u64At_store64Mem _ _ _ h2, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcount]

def enterEvents (e : Env) (a : Args) : List Event :=
  let sp := stackSlot e
  [⟨e.base+30#64, sp, [⟨true, addr a.header, 8⟩], none⟩,
   ⟨e.base+32#64, sp, [⟨true, addr (a.header+8), 8⟩], none⟩,
   ⟨e.base+34#64, sp, [⟨true, addr (a.header+16), 8⟩], none⟩,
   ⟨e.base+36#64, sp, [], none⟩,
   ⟨e.base+38#64, sp, [], none⟩,
   ⟨e.base+42#64, sp, [], some (shaAddress e)⟩]

private theorem rwHeaderRam {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) (off : Nat) (offFit : off + 8 ≤ 24) (off8 : off % 8 = 0) :
    RAMWindow (addr (a.header + off)) 8 ∧ (addr (a.header + off)).toNat % 8 = 0 := by
  have fit : Fits a.header 24 := by
    unfold Fits
    have := h.entry.2.2.1
    have := h.entry.2.2.2.1
    omega
  have subFit : Fits (a.header + off) 8 := by unfold Fits at *; omega
  refine ⟨readWindow subFit (by decide) ?_, ?_⟩
  · intro p hp
    have inHdr : Within a.header 24 p := by unfold Within at *; omega
    exact h.fixed.2.2.2.2.2.2.2.2.2.1 ▸ (h.valid.writePerm p (Or.inl inHdr)).1
  · unfold addr
    have lt : a.header + off < 2 ^ 64 := by unfold Fits at subFit; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, Nat.add_mod, h.entry.1, off8]

private theorem shaEven {e : Env} {m : Reference.Memory} {a : Args}
    (h : RunEnv e m a) (loaded : CodeLoaded e.base e.textBytes e.cpu.mem) :
    (shaAddress e).toNat % 2 = 0 := by
  have p := (placed h).noWrap
  have room := loaded.room
  have off := h.fixed.2.1
  have base := h.fixed.2.2.2.1
  have lt : shaOffset e.textBytes < 2 ^ 64 := by unfold shaOffset Linked.shaDelta at *; omega
  have noWrap : e.base.toNat + shaOffset e.textBytes < 2 ^ 64 := by
    unfold shaOffset Linked.shaDelta at *
    omega
  unfold shaAddress
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt noWrap]
  omega

private theorem clearLowBit (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem enterSha {e : Env} {m : Reference.Memory} {a : Args} (h : RunEnv e m a)
    {ms : SailMachine} {s : CPU} (ck : Checked e a ms s) (good : validSize a) :
    ∃ ns t, ScalarBoard ns ∧ StateAgrees ramWindowPred ns t ∧ ShaEntry e m a t ∧
      (∀ {f fCPU tail}, SailWalk e.base (shaAddress e) e.textBytes ns t f fCPU tail →
        SailWalk e.base (shaAddress e) e.textBytes ms s f fCPU (enterEvents e a ++ tail)) := by
  have p := placed h
  have base8 := h.fixed.2.2.2.1
  have cap := ck.loaded.room
  have ne (off : Nat) (ho : off < 64) : e.base + BitVec.ofNat 64 off ≠ shaAddress e := caller_ne_sha p cap off ho
  have base := h.entry.2.2.1
  have fit : Fits a.header 24 := by unfold Fits; have := h.entry.2.2.2.1; omega
  obtain ⟨h0, h12, h13, h14, h15⟩ := ck.arguments good
  have wn (off : Nat) (hf : off + 8 ≤ 24) (ha : off % 8 = 0) :
      RAMWindow (s.reg 10#5 + BitVec.ofNat 64 off) 8 ∧ (s.reg 10#5 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    rw [h0, addr_add_nat_eq]
    exact rwHeaderRam h off hf ha
  have c0 : s.pc = e.base + 30#64 := by rw [ck.pc, checkedPC, ite_eq_left good]
  have w0 := wn 0 (by decide) (by decide)
  obtain ⟨m1, x1, hb1, ag1, hs1⟩ := step_1e ck.board ck.agrees p base8 ck.loaded c0 w0.1 w0.2
  let s1 := cpuStep s i1e
  change StateAgrees ramWindowPred m1 s1 at ag1
  have pc1 : s1.pc = e.base + 32#64 := by change s.pc + 2#64 = _; rw [c0, BitVec.add_assoc]; rfl
  have g1 (r : Reg) : s1.reg r = s.reg r := rfl
  have mem1 : s1.mem = store64Mem s.mem (addr a.header) (addr (byteListSize a)) := by
    change store64Mem s.mem (s.reg 10#5 + 0#64) (s.reg 15#5) = _
    rw [h0, BitVec.add_zero, h15]
  have keepImage (mem : Reference.Memory)
      (outside : ∀ q, ¬Within a.header 24 q → mem q = s.mem q) : CodeLoaded e.base e.textBytes mem :=
    sameImage p ck.loaded (fun q hi => outside q (fun hq => h.valid.dataApart q (Or.inl hq) hi))
  have loaded1 : CodeLoaded e.base e.textBytes s1.mem := keepImage _ (fun q hq => by
    rw [mem1]; apply store64Mem_outside
    · unfold Fits at *; omega
    · unfold Within at *; omega)
  have w1 := wn 8 (by decide) (by decide)
  obtain ⟨m2, x2, hb2, ag2, hs2⟩ := step_20 hb1 ag1 p base8 loaded1 pc1
    (by rw [g1]; exact w1.1) (by rw [g1]; exact w1.2)
  let s2 := cpuStep s1 i20
  change StateAgrees ramWindowPred m2 s2 at ag2
  have pc2 : s2.pc = e.base + 34#64 := by change s1.pc + 2#64 = _; rw [pc1, BitVec.add_assoc]; rfl
  have g2 (r : Reg) : s2.reg r = s.reg r := rfl
  have mem2 : s2.mem = store64Mem s1.mem (addr (a.header + 8)) (addr (a.bytes - a.header)) := by
    change store64Mem s1.mem (s1.reg 10#5 + 8#64) (s1.reg 14#5) = _
    rw [g1, h0, addr_add_nat_eq, g1, h14]
  have loaded2 : CodeLoaded e.base e.textBytes s2.mem := sameImage p loaded1 (fun q hi => by
    have hq : ¬Within a.header 24 q := fun hw => h.valid.dataApart q (Or.inl hw) hi
    rw [mem2]; apply store64Mem_outside
    · unfold Fits at *; omega
    · unfold Within at *; omega)
  have w2 := wn 16 (by decide) (by decide)
  obtain ⟨m3, x3, hb3, ag3, hs3⟩ := step_22 hb2 ag2 p base8 loaded2 pc2
    (by rw [g2]; exact w2.1) (by rw [g2]; exact w2.2)
  let s3 := cpuStep s2 i22
  change StateAgrees ramWindowPred m3 s3 at ag3
  have pc3 : s3.pc = e.base + 36#64 := by change s2.pc + 2#64 = _; rw [pc2, BitVec.add_assoc]; rfl
  have g3 (r : Reg) : s3.reg r = s.reg r := rfl
  have mem3 : s3.mem = headerMem s a := by
    change store64Mem s2.mem (s2.reg 10#5 + 16#64) (s2.reg 12#5) = _
    rw [g2, h0, addr_add_nat_eq, g2, h12, mem2, mem1]; rfl
  have loaded3 : CodeLoaded e.base e.textBytes s3.mem := keepImage _ (fun q hw => by
    rw [mem3]; exact headerOutside s a fit q hw)
  obtain ⟨m4, x4, hb4, ag4, hs4⟩ := step_24 hb3 ag3 p base8 loaded3 pc3
  let s4 := cpuStep s3 i24
  change StateAgrees ramWindowPred m4 s4 at ag4
  have e4 : s4 = cpuPut (cpuAdvance s3 2) 11#5 (s3.reg 13#5) := rfl
  have pc4 : s4.pc = e.base + 38#64 := by rw [e4, cpuPut_pc, cpuAdvance_pc, pc3, BitVec.add_assoc]; rfl
  have g4 (r : Reg) (hr : r ≠ 11#5) : s4.reg r = s.reg r :=
    (e4 ▸ cpuPut_reg_ne _ _ r hr _).trans (g3 r)
  have out4 : s4.reg 11#5 = addr a.out := by rw [e4, cpuPut_reg_eq _ _ (by decide), g3, h13]
  have mem4 : s4.mem = headerMem s a := by rw [e4, cpuPut_mem, cpuAdvance_mem, mem3]
  obtain ⟨m5, x5, hb5, ag5, hs5⟩ := step_26 hb4 ag4 p base8 (by rw [mem4, ← mem3]; exact loaded3) pc4
  let s5 := cpuStep s4 (i26 e.textBytes)
  change StateAgrees ramWindowPred m5 s5 at ag5
  have e5 : s5 = cpuPut (cpuAdvance s4 4) 1#5 (s4.pc + (Linked.callHi e.textBytes ++ 0#12).signExtend 64) := rfl
  have pc5 : s5.pc = e.base + 42#64 := by rw [e5, cpuPut_pc, cpuAdvance_pc, pc4, BitVec.add_assoc]; rfl
  have g5 (r : Reg) (hr : r ≠ 1#5) : s5.reg r = s4.reg r :=
    e5 ▸ cpuPut_reg_ne _ _ r hr _
  have ra5 : s5.reg 1#5 + (Linked.callLo e.textBytes).signExtend 64 = shaAddress e := by
    rw [e5, cpuPut_reg_eq _ _ (by decide), pc4, BitVec.add_assoc, BitVec.add_assoc]
    change e.base + (38#64 + callDisp e.textBytes) = _
    rw [h.fixed.2.2.1]; rfl
  have sha2 : (shaAddress e).toNat % 2 = 0 := shaEven h (h.fixed.2.2.2.2.2.2.2.2.1 ▸ h.valid.imageRead)
  have mem5 : s5.mem = headerMem s a := by rw [e5, cpuPut_mem, cpuAdvance_mem, mem4]
  obtain ⟨m6, x6, hb6, ag6, hs6⟩ := step_2a hb5 ag5 p base8 (by rw [mem5, ← mem3]; exact loaded3) pc5 (by rw [ra5]; exact sha2)
  let s6 := cpuStep s5 (i2a e.textBytes)
  change StateAgrees ramWindowPred m6 s6 at ag6
  have e6 : s6 = cpuPut {s5 with pc := (s5.reg 1#5 + (Linked.callLo e.textBytes).signExtend 64) &&& (~~~1#64)}
      1#5 (s5.pc + 4#64) := rfl
  have pc6 : s6.pc = shaAddress e := by rw [e6, cpuPut_pc]; change (_ &&& _) = _; rw [ra5, clearLowBit _ sha2]
  have g6 (r : Reg) (hr : r ≠ 1#5) : s6.reg r = s5.reg r :=
    e6 ▸ cpuPut_reg_ne _ _ r hr _
  have ra6 : s6.reg 1#5 = e.base + 46#64 := by
    rw [e6, cpuPut_reg_eq _ _ (by decide), pc5, BitVec.add_assoc]; rfl
  have mem6 : s6.mem = headerMem s a := by rw [e6, cpuPut_mem]; exact mem5
  have sp (r : CPU) (eq : r.reg 2#5 = s.reg 2#5) : r.reg 2#5 = stackSlot e := eq.trans ck.sp
  have sp6 : s6.reg 2#5 = stackSlot e := sp _ (by rw [g6 _ (by decide), g5 _ (by decide), g4 _ (by decide)])
  have notHdr (q : Reference.Address) (hq : stack e q) : ¬Within a.header 24 q :=
    fun hw => (h.valid.stackApart q hq).2.2 (Or.inl hw)
  have slotEq : read64Mem s6.mem (stackSlot e) = e.cpu.reg 1#5 := by
    let slot := (e.cpu.reg 2#5).toNat - 16
    have slotFits : Fits slot 8 := by unfold Fits slot; have := (e.cpu.reg 2#5).isLt; omega
    have same : u64At (headerMem s a) slot = u64At s.mem slot := by
      apply Lantern.Reference.GetMaxPayloadGasLimit.u64At_congr
      intro i hi
      exact headerOutside s a fit _ (notHdr _ (slotIsStack h (addrWithin slot 8 i slotFits hi)))
    rw [mem6, slotAddress h, read64Mem_eq_ofNat_u64At _ _ slotFits, same,
      ← read64Mem_eq_ofNat_u64At _ _ slotFits, ← slotAddress h, ck.mem]
    exact restoreSlot h
  obtain ⟨hSz, hO, hLen⟩ := headerWords s a fit good
  refine ⟨m6, s6, hb6, ag6, ⟨good, pc6, ra6, sp6, ?_, ?_, ?_, ?_, ?_, slotEq,
    mem6.symm ▸ hSz, mem6.symm ▸ hO, mem6.symm ▸ hLen⟩, ?_⟩
  · rw [g6 _ (by decide), g5 _ (by decide), g4 _ (by decide), h0]
  · rw [g6 _ (by decide), g5 _ (by decide), out4]
  · intro r hr hn
    have h1 : (BitVec.ofNat 5 r : Reg) ≠ 1#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : (BitVec.ofNat 5 r : Reg) ≠ 11#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [g6 _ h1, g5 _ h1, g4 _ h11, ck.preserves r hr hn]
  · rw [mem6, ← mem3]; exact loaded3
  · intro q nq nh
    rw [mem6, headerOutside s a fit q nh, ck.mem, sameOutsideSlot h q nq, h.valid.memory]
  · intro f fCPU tail walk
    have ev0 : mkEvent s i1e = ⟨e.base+30#64, stackSlot e, [⟨true, addr a.header, 8⟩], none⟩ := by
      change Event.mk (s.pc) (s.reg 2#5) [⟨true, s.reg 10#5 + 0#64, 8⟩] (none) = _
      rw [c0, ck.sp, h0, BitVec.add_zero]
    have ev1 : mkEvent s1 i20 = ⟨e.base+32#64, stackSlot e, [⟨true, addr (a.header+8), 8⟩], none⟩ := by
      change Event.mk (s1.pc) (s1.reg 2#5) [⟨true, s1.reg 10#5 + 8#64, 8⟩] (none) = _
      rw [pc1, g1, ck.sp, g1, h0, addr_add_nat_eq]
    have ev2 : mkEvent s2 i22 = ⟨e.base+34#64, stackSlot e, [⟨true, addr (a.header+16), 8⟩], none⟩ := by
      change Event.mk (s2.pc) (s2.reg 2#5) [⟨true, s2.reg 10#5 + 16#64, 8⟩] (none) = _
      rw [pc2, g2, ck.sp, g2, h0, addr_add_nat_eq]
    have ev3 : mkEvent s3 i24 = ⟨e.base+36#64, stackSlot e, [], none⟩ := by
      change Event.mk (s3.pc) (s3.reg 2#5) [] (none) = _
      rw [pc3, g3, ck.sp]
    have ev4 : mkEvent s4 (i26 e.textBytes) = ⟨e.base+38#64, stackSlot e, [], none⟩ := by
      change Event.mk (s4.pc) (s4.reg 2#5) [] (none) = _
      rw [pc4, g4 _ (by decide), ck.sp]
    have ev5 : mkEvent s5 (i2a e.textBytes) = ⟨e.base+42#64, stackSlot e, [], some (shaAddress e)⟩ := by
      change Event.mk (s5.pc) (s5.reg 2#5) [] (some ((s5.reg 1#5 + (Linked.callLo e.textBytes).signExtend 64) &&& (~~~1#64))) = _
      rw [pc5, g5 _ (by decide), g4 _ (by decide), ck.sp, ra5, clearLowBit _ sha2]
    rw [show enterEvents e a = [mkEvent s i1e, mkEvent s1 i20, mkEvent s2 i22,
      mkEvent s3 i24, mkEvent s4 (i26 e.textBytes), mkEvent s5 (i2a e.textBytes)] from by
        rw [ev0, ev1, ev2, ev3, ev4, ev5]; rfl]
    exact .step (c0.symm ▸ ne 30 (by decide)) x1 (by decide) hs1 ag1
      (.step (pc1.symm ▸ ne 32 (by decide)) x2 (by decide) hs2 ag2
      (.step (pc2.symm ▸ ne 34 (by decide)) x3 (by decide) hs3 ag3
      (.step (pc3.symm ▸ ne 36 (by decide)) x4 (by decide) hs4 ag4
      (.step (pc4.symm ▸ ne 38 (by decide)) x5 rfl hs5 ag5
      (.step (pc5.symm ▸ ne 42 (by decide)) x6 rfl hs6 ag6 walk)))))
end Lantern.Proofs.RISCV64.lantern_sha256_at

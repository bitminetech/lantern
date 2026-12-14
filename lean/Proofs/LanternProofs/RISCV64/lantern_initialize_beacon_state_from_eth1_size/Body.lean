import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Restore
import LanternReference.SaturatingSub

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 6000000

theorem coreRow (p : Preset) (k : Nat) (hk : k < core.length) :
    let r := core[k]
    { r with offset := bodyOffset p r.offset } ∈ program p := by
  dsimp
  apply List.mem_append_right
  apply List.mem_map.mpr
  exact ⟨core[k], List.mem_append_left _ (List.mem_of_getElem (l := core) rfl), rfl⟩

abbrev pcAt (e : Env) (off : Nat) := e.base + addr off

theorem bodyAdvance (p : Preset) (off k : Nat) (h : 2 ≤ off) :
    bodyOffset p off + k = bodyOffset p (off+k) := by
  cases p <;> simp [bodyOffset] <;> omega

theorem Cursor.pcEven {e : Env} {p : Preset} {off : Nat} (c : Cursor e p off)
    (h : off < fetchBytes p) (hal : off % 2 = 0) : c.cpu.pc.toNat % 2 = 0 := by
  rw [c.pc, pcNat c.placed h]
  have := c.placed.aligned
  omega

theorem lowBitOfEven (x : Addr) (h : x.toNat % 2 = 0) :
    Sail.BitVec.access x 0 = 0#1 := by
  have he : x[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  simp [Sail.BitVec.access, he]

theorem Cursor.branchEven {e : Env} {p : Preset} {off target : Nat} (c : Cursor e p off)
    {imm : BitVec 13} (h : c.cpu.pc + imm.signExtend 64 = pcAt e target)
    (hf : target < fetchBytes p) (hal : target % 2 = 0) :
    Sail.BitVec.access (c.cpu.pc + imm.signExtend 64) 0 = 0#1 := by
  rw [h]
  apply lowBitOfEven
  rw [pcNat c.placed hf]
  have := c.placed.aligned
  omega

structure BodyState (e : Env) (p : Preset) (off : Nat) where
  cursor : Cursor e p off
  frame : RestoreReady e cursor.cpu
  outside : ∀ q, ¬stack e q → cursor.cpu.mem q = e.cpu.mem q

def BodyState.fromFrame {e : Env} {p : Preset} (f : FramePrefix e p 11) : BodyState e p 24 :=
  ⟨f.cursor, ⟨f.sp, f.saved, fun r h => f.regs r (by
    rcases h with h|h|h|h <;> rw [h] <;> decide)⟩, f.outside⟩

def BodyState.reindex {e : Env} {p : Preset} {off next : Nat} (s : BodyState e p off)
    (h : off = next) : BodyState e p next :=
  ⟨s.cursor.reindex h, s.frame, s.outside⟩

theorem BodyState.retireSameMem {e : Env} {p : Preset} {r : Decoded} {next : Nat}
    (s : BodyState e p r.offset) (hm : r ∈ program p) (hret : isRetIns r.ins = false)
    (hr : Retired e.canRead s.cursor.sail s.cursor.cpu r.width r.ins)
    (hpc : (cpuStep s.cursor.cpu r.ins).pc = pcAt e next)
    (hmemory : (cpuStep s.cursor.cpu r.ins).mem = s.cursor.cpu.mem)
    (hreg : ∀ q, q = 2 ∨ keptReg q → (cpuStep s.cursor.cpu r.ins).reg q = s.cursor.cpu.reg q) :
    ∃ d : BodyState e p next, d.cursor.cpu = cpuStep s.cursor.cpu r.ins ∧
      Chunk e.canRead s.cursor.sail s.cursor.cpu d.cursor.sail d.cursor.cpu [observed s.cursor.cpu r.ins] := by
  obtain ⟨c, he, hrun⟩ := s.cursor.advance hr hm hret hpc (hmemory.symm ▸ s.cursor.placed)
  have hmem : c.cpu.mem = s.cursor.cpu.mem := by rw [he, hmemory]
  have hget (q : Reg) (hq : q = 2 ∨ keptReg q) : c.cpu.reg q = s.cursor.cpu.reg q := by rw [he]; exact hreg q hq
  let d : BodyState e p next := ⟨c, ⟨(hget 2 (.inl rfl)).trans s.frame.sp,
    fun j hj => hmem.symm ▸ s.frame.saved j hj, fun q hq => (hget q (.inr hq)).trans (s.frame.kept q hq)⟩,
    hmem.symm ▸ s.outside⟩
  exact ⟨d, he, hrun⟩

def workingReg (r : Reg) : Prop := r ≠ 2 ∧ ¬keptReg r

theorem BodyState.retireReg {e : Env} {p : Preset} {r : Decoded} {next : Nat}
    (s : BodyState e p r.offset) (hm : r ∈ program p) (hret : isRetIns r.ins = false)
    (hr : Retired e.canRead s.cursor.sail s.cursor.cpu r.width r.ins) (dreg : Reg) (v : Addr)
    (hdreg : workingReg dreg)
    (he : cpuStep s.cursor.cpu r.ins = cpuPut (cpuAdvance s.cursor.cpu r.width) dreg v)
    (hnext : r.offset + r.width = next) :
    ∃ d : BodyState e p next,
      Chunk e.canRead s.cursor.sail s.cursor.cpu d.cursor.sail d.cursor.cpu [observed s.cursor.cpu r.ins] ∧
      (dreg ≠ 0 → d.cursor.cpu.reg dreg = v) ∧
      ∀ q, q ≠ dreg → d.cursor.cpu.reg q = s.cursor.cpu.reg q := by
  have hpc : (cpuStep s.cursor.cpu r.ins).pc = pcAt e next := by
    rw [he,cpuPut_pc,cpuAdvance_pc,s.cursor.pc,pcNext,hnext]
  have hmem : (cpuStep s.cursor.cpu r.ins).mem = s.cursor.cpu.mem := by
    rw [he, cpuPut_mem]
    rfl
  have hreg q (hq : q ≠ dreg) : (cpuStep s.cursor.cpu r.ins).reg q = s.cursor.cpu.reg q := by
    rw [he, regPutOther _ _ _ _ hq, cpuAdvance_reg]
  obtain ⟨d, hd, hrun⟩ := s.retireSameMem hm hret hr hpc hmem (fun q hq =>
    hreg q (fun hn => by subst q; exact hq.elim hdreg.1 hdreg.2))
  refine ⟨d, hrun, fun hz => ?_, fun q hq => ?_⟩
  · rw [hd, he]
    exact regPutSame _ _ _ hz
  · rw [hd]
    exact hreg q hq

theorem BodyState.retireBranch {e : Env} {p : Preset} {r : Decoded} {next : Nat}
    (s : BodyState e p r.offset) (hm : r ∈ program p) (hret : isRetIns r.ins = false)
    (hr : Retired e.canRead s.cursor.sail s.cursor.cpu r.width r.ins)
    (he : cpuStep s.cursor.cpu r.ins = {s.cursor.cpu with pc := pcAt e next}) :
    ∃ d : BodyState e p next,
      Chunk e.canRead s.cursor.sail s.cursor.cpu d.cursor.sail d.cursor.cpu [observed s.cursor.cpu r.ins] ∧
      ∀ q, d.cursor.cpu.reg q = s.cursor.cpu.reg q := by
  have hp : (cpuStep s.cursor.cpu r.ins).pc = pcAt e next := by rw [he]
  have hm' : (cpuStep s.cursor.cpu r.ins).mem = s.cursor.cpu.mem := by rw [he]
  have hg q : (cpuStep s.cursor.cpu r.ins).reg q = s.cursor.cpu.reg q := by rw [he]; rfl
  obtain ⟨d, hd, hrun⟩ := s.retireSameMem hm hret hr hp hm' (fun q _ => hg q)
  exact ⟨d, hrun, fun q => hd ▸ hg q⟩

theorem usableArg {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (s : BodyState e a.preset off) {q : Nat}
    (hf : Fits q 8) (hal : q % 8 = 0) (hp : ∀ r, Within q 8 r → readable m a r) :
    RAMWindow (addr q) 8 ∧ (addr q).toNat % 8 = 0 ∧ canReadSpan e.canRead (addr q) 8 = true ∧
      read64Mem s.cursor.cpu.mem (addr q) = addr (u64At m q) := by
  have hq : q < 2^64 := by unfold Fits at hf; omega
  have hv (j : Nat) (hj : j < 8) : Within q 8 (addr q + addr j) := by
    unfold Within Fits at *
    change q ≤ (BitVec.ofNat 64 q + BitVec.ofNat 64 j).toNat ∧ _
    rw [← BitVec.ofNat_add, addrExact (by omega : q+j < 2^64)]
    omega
  have hp' (j : Nat) (hj : j < 8) := ha.2.readPerm _ (hp _ (hv j hj))
  have hr0 := ha.1.dataRAM _ (hp' 0 (by decide))
  have hr7 := ha.1.dataRAM _ (hp' 7 (by decide))
  have hj7 : (addr q + addr 7).toNat = q+7 := by
    rw [← BitVec.ofNat_add, addrExact (by unfold Fits at hf; omega)]
  have hj0 : addr q + addr 0 = addr q := BitVec.add_zero _
  rw [hj0] at hr0
  have hx : (addr q).toNat = q := addrExact hq
  have hram : RAMWindow (addr q) 8 := by
    obtain ⟨hl, _⟩ := hr0
    obtain ⟨_, hh⟩ := hr7
    rw [hj7] at hh
    exact ⟨hl, by rw [hx]; omega⟩
  refine ⟨hram, by rw [hx]; exact hal, bytePermissions hp', ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ hf, addrExact (GenesisSize.u64At_lt _ _)]
  apply Lantern.Reference.SaturatingSub.u64At_of_sameBytes
  intro j hj
  change s.cursor.cpu.mem (BitVec.ofNat 64 (q+j)) = m (BitVec.ofNat 64 (q+j))
  rw [BitVec.ofNat_add]
  exact (s.outside _ (fun hs => (ha.2.stackApart _ hs).2.1 (hp _ (hv j hj)))).trans (ha.2.memory _)

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

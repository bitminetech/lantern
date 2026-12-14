import LanternProofs.RISCV64.lantern_committee_cache_init.Capacity

namespace Lantern.RISCV64.lantern_committee_cache_init

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open lantern_committee_cache_size (pcAdd)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem store64AsWord (m : Lantern.Reference.Memory) (b v : Nat) (hf : Fits b 8) :
    store64Mem m (addr b) (addr v) = writeWord m b v := by
  funext q
  by_cases hq : Within b 8 q
  · let j := q.toNat - b
    have hj : j < 8 := by unfold Within at hq; omega
    have hn : b + j = q.toNat := by unfold Within at hq; omega
    have hh := store64Mem_byte m b (addr v) hf j hj
    rw [hn, show addr q.toNat = q by simp] at hh
    simpa only [writeWord, hq, ite_true, j] using hh
  · rw [writeWord_outside _ _ _ _ hq]
    exact store64Mem_outside m b (addr v) hf q hq

theorem writableWord {e : Env} (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (hc : required m a ≤ a.extent) (b v : Nat) (hw : (b, v) ∈ writes a (count m a)) :
    Fits b 8 ∧ RAMWindow (addr b) 8 ∧ (addr b).toNat % 8 = 0 ∧
      ∀ q, Within b 8 q → writable m a q := by
  obtain ⟨hlo, hhi, hal⟩ := writeRange m a hc (b, v) hw
  change a.cache + 8 ≤ b at hlo
  change b + 8 ≤ a.cache + a.extent at hhi
  have hf : Fits b 8 := by
    have hn := he.2.2.2.2.1
    unfold Fits at *
    omega
  have hz : a.cache + (b - a.cache) = b := by omega
  have hr := ha.2.2.2.2.2.2.2.2.2.offset (k := b - a.cache) (size := 8) (by omega)
  rw [← BitVec.ofNat_add, hz] at hr
  refine ⟨hf, hr, addressAligned hf (hal he.2.2.1), ?_⟩
  intro q hq
  unfold Within at hq
  change Within a.cache a.extent q
  unfold Within
  omega

def cursor (a : Args) (n i : Nat) : Nat := a.cache + validOffset n i

theorem markerMember (a : Args) (n i : Nat) (hi : i < 4) :
    (cursor a n i, 0) ∈ writes a n := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem cursorAdd (a : Args) (n i : Nat) : addr (cursor a n i) + addr (stride n) = addr (cursor a n (i + 1)) := by
  rw [← BitVec.ofNat_add]
  simp [cursor, validOffset, Nat.add_mul, Nat.add_assoc]

theorem shiftStride (n : Nat) (hn : n < 2^64) : (addr n <<< (3 : Nat)) + 152#64 = addr (stride n) := by
  have hshift : addr n <<< (3 : Nat) = addr (8 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, Nat.mul_comm n]
  rw [hshift, ← show addr 152 = 152#64 by rfl, ← BitVec.ofNat_add, stride_eq, Nat.add_comm]

theorem loadedWrite {e : Env} {m : Lantern.Reference.Memory} {a : Args} {mem : Lantern.Reference.Memory}
    (ha : admitted e m a) (hl : CodeLoaded e.base a.preset mem) (b v : Nat)
    (hw : ∀ q, Within b 8 q → writable m a q) :
    CodeLoaded e.base a.preset (writeWord mem b v) := by
  intro j hj
  have hq := codeByte ha.2.2.2.2.2.2.1 ha.2.2.2.1 hj
  rw [writeWord_outside _ _ _ _ (fun hin => (ha.1.dataApart _ (hw _ hin)) hq)]
  exact hl j hj

theorem cpuPut_pc (s : CPU) (r : Reg) (v : Addr) : (cpuPut s r v).pc = s.pc := by
  unfold cpuPut writeRegCpu
  split <;> rfl

structure Point (e : Env) (a : Args) (off : Nat) where
  sail : SailMachine
  s : CPU
  board : ScalarBoard sail
  agree : StateAgrees ramWindowPred sail s
  code : CodeLoaded e.base a.preset s.mem
  pc : s.pc = e.base + addr off

structure RegStep {e : Env} {a : Args} {off : Nat} (src : Point e a off)
    (i : instruction) (dest : Nat) (r : Reg) (value : Addr) where
  t : Transition src.sail src.s i
  step : t.view = cpuPut (cpuAdvance src.s dest) r value

def RegStep.point {e : Env} {a : Args} {off bytes : Nat} {src : Point e a off}
    {i : instruction} {r : Reg} {value : Addr} (t : RegStep src i bytes r value) :
    Point e a (off + bytes) where
  sail := t.t.next
  s := t.t.view
  board := t.t.board
  agree := t.t.agree
  code := by rw [t.step, cpuPut_mem, cpuAdvance_mem]; exact src.code
  pc := by rw [t.step, cpuPut_pc]; exact pcAdd src.pc

theorem RegStep.mem {e : Env} {a : Args} {off bytes : Nat} {src : Point e a off}
    {i : instruction} {r : Reg} {value : Addr} (t : RegStep src i bytes r value) :
    t.point.s.mem = src.s.mem := by change t.t.view.mem = _; rw [t.step, cpuPut_mem, cpuAdvance_mem]

theorem RegStep.reg {e : Env} {a : Args} {off bytes : Nat} {src : Point e a off}
    {i : instruction} {r : Reg} {value : Addr} (t : RegStep src i bytes r value) (hr : r ≠ 0#5) :
    t.point.s.reg r = value := by change t.t.view.reg r = _; rw [t.step]; exact regPutSame _ _ _ hr

theorem RegStep.other {e : Env} {a : Args} {off bytes : Nat} {src : Point e a off}
    {i : instruction} {r : Reg} {value : Addr} (t : RegStep src i bytes r value) (q : Reg) (hq : q ≠ r) :
    t.point.s.reg q = src.s.reg q := by change t.t.view.reg q = _; rw [t.step]; exact regPutOther _ _ _ _ hq

structure StoreStep {e : Env} {a : Args} {off : Nat} (src : Point e a off)
    (i : instruction) (b v : Nat) where
  t : Transition src.sail src.s i
  step : t.view = {src.s with pc := (cpuAdvance src.s 4).pc, mem := store64Mem src.s.mem (addr b) (addr v)}
  mem : t.view.mem = writeWord src.s.mem b v

def StoreStep.point {e : Env} {m : Lantern.Reference.Memory} {a : Args} {off b v : Nat}
    {src : Point e a off} {i : instruction} (t : StoreStep src i b v)
    (ha : admitted e m a) (hw : ∀ q, Within b 8 q → writable m a q) : Point e a (off + 4) where
  sail := t.t.next
  s := t.t.view
  board := t.t.board
  agree := t.t.agree
  code := by rw [t.mem]; exact loadedWrite ha src.code b v hw
  pc := by rw [t.step]; exact pcAdd src.pc

theorem storeStep {e : Env} {m : Lantern.Reference.Memory} {a : Args} {off b v : Nat}
    (ha : admitted e m a) (he : entry m a) (hc : required m a ≤ a.extent)
    (src : Point e a off) (j : Nat) (bits : BitVec 32) (r q : Reg) (imm : BitVec 12)
    (enc : (encoded a.preset)[j]? = some (off, .inr bits))
    (inst : (cpuProgram a.preset)[j]? = some (.Make_instruction_S (.STORE (imm, .Regidx r, .Regidx q, 8))))
    (hev : off % 2 = 0) (hb : src.s.reg q + imm.signExtend 64 = addr b) (hv : src.s.reg r = addr v)
    (hw : (b, v) ∈ writes a (count m a)) :
    Nonempty (StoreStep src (.Make_instruction_S (.STORE (imm, .Regidx r, .Regidx q, 8))) b v) := by
  obtain ⟨hf, hram, hal, _⟩ := writableWord m a ha he hc b v hw
  have ram := hb.symm ▸ hram
  have al := hb.symm ▸ hal
  obtain ⟨t⟩ := stepWord src.board src.agree ha.2.2.2.1 ha.2.2.2.2.2.1 src.code src.pc j bits
    _ enc inst hev (retireStore src.board src.agree q r imm ram al)
  have hs : t.view =
      {src.s with pc := (cpuAdvance src.s 4).pc, mem := store64Mem src.s.mem (addr b) (addr v)} := by
    rw [t.viewEq]
    change {src.s with pc := (cpuAdvance src.s 4).pc, mem := store64Mem src.s.mem (src.s.reg q + imm.signExtend 64) (src.s.reg r)} = _
    rw [hb, hv]
  have hm : t.view.mem = writeWord src.s.mem b v := by
    rw [hs]; exact store64AsWord _ _ _ hf
  exact ⟨⟨t, hs, hm⟩⟩

end Lantern.RISCV64.lantern_committee_cache_init

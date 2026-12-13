import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Restore

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 6000000

theorem addrToNat {n : Nat} (h : n < 2 ^ 64) : (addr n).toNat = n := by
  simp [addr, Nat.mod_eq_of_lt h]

theorem addrPlus (n k : Nat) : addr n + addr k = addr (n + k) := (BitVec.ofNat_add _ _).symm

theorem lowProduct {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    (Value.mulPair .q (addr n) (addr k)).1 = addr (n * k) := by
  rw [BitVec.toNat_eq]
  simp [Value.mulPair, uval_q, Size.bits, addrToNat hn, addrToNat hk, BitVec.toNat_ofNat]

theorem productCarry {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    Value.mulOverflow .q (addr n) (addr k) = decide (2 ^ 64 ≤ n * k) := by
  change ((addr ((Value.uval .q (addr n) * Value.uval .q (addr k)) / 2 ^ 64) : Val) != 0) = _
  simp only [uval_q, addrToNat hn, addrToNat hk]
  have hmul := Nat.mul_lt_mul'' hn hk
  have hdiv : n * k / 2 ^ 64 < 2 ^ 64 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    simpa only [Nat.mul_comm] using hmul
  have hn0 : addr (n * k / 2 ^ 64) = 0 ↔ n * k / 2 ^ 64 = 0 := by
    constructor
    · intro he
      have hval := congrArg BitVec.toNat he
      rwa [addrToNat hdiv] at hval
    · intro he
      rw [he]
      rfl
  by_cases h : 2 ^ 64 ≤ n * k
  · have hnonzero : addr (n * k / 2 ^ 64) ≠ 0 := fun he => by
      have hh := hn0.mp he
      omega
    rw [decide_eq_true h]
    exact bne_iff_ne.mpr hnonzero
  · have hz : addr (n * k / 2 ^ 64) = 0 := hn0.mpr (by omega)
    simp [h, hz]

theorem sumCarry {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) (f : Flags) :
    (Flags.add .q (addr n) (addr k) f).cf = decide (2 ^ 64 ≤ n + k) := by
  simp [Flags.add, Flags.addCF, Size.bits, uval_q, addrToNat hn, addrToNat hk]

abbrev carryJump (disp : Nat) : Instr := ⟨.jcc .b (addr disp), 2⟩

theorem takeCarry {s : Cpu} {off d : Nat} (e : Env)
    (hpc : s.rip = e.base + addr off) (h : Live s)
    (hc : canonical (e.base + addr 116) = true) (hd : off + 2 + d = 116) :
    step (carryJump d) s = { s with rip := e.base + addr (if s.flags.cf then 116 else off + 2) } := by
  have hdest : s.rip + addr 2 + addr d = e.base + addr 116 := by
    rw [hpc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, hd]
  rw [step_jcc .b (addr d) h (fun _ => by rwa [hdest])]
  simp only [Cc.eval]
  by_cases hcf : s.flags.cf = true
  · simp only [hcf, ite_true, hdest]
  · simp only [hcf, Bool.false_eq_true, ite_false, hpc]
    rw [BitVec.add_assoc]
    rw [addrPlus off 2]

theorem readAdmitted {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cpu} (hout : ∀ q, ¬stack e q → s.mem.read q = e.cpu.mem.read q)
    {b : Nat} (hb : Fits b 8) (hr : ∀ q, Within b 8 q → readable m a q) :
    s.mem.readSize .q (addr b) = addr (u64At m b) := by
  have he : s.mem.readSize .q (addr b) = e.cpu.mem.readSize .q (addr b) := by
    apply readQwordCongr
    intro j hj
    have hw := within_of_add hb hj
    exact hout _ (fun h => (ha.2.stackApart _ h).2.1 (hr _ hw))
  rw [he]
  exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory hb

theorem readRoomFits {a : Args} {m : Memory} (h : entry m a) {off : Nat}
    (hoff : off + 8 ≤ 80) :
    Fits (a.room + off) 8 ∧ ∀ q, Within (a.room + off) 8 q → readable m a q := by
  have hf := h.2.2.2.1
  unfold Fits at hf
  refine ⟨by unfold Fits; omega, ?_⟩
  intro q hq
  apply Or.inr
  unfold Within at *
  omega

theorem preservedData {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (hmem : s.mem = e.cpu.mem) :
    ∀ q, s.mem.read q = m q := by rw [hmem]; exact ha.2.memory

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

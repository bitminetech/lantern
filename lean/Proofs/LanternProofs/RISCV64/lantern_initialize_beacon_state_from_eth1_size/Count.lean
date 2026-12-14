import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Input

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 6000000

def loadDeposits (p : Preset) :
    RegisterRow p (bodyOffset p 36) (bodyOffset p 40) (load64 6 10 0) 4 :=
  ⟨standard (bodyOffset p 36) 0x00053303 (load64 6 10 0), coreRow p 0 (by decide),
    rfl, rfl, rfl, bodyAdvance p 36 4 (by decide)⟩

def loadValidators (p : Preset) :
    RegisterRow p (bodyOffset p 40) (bodyOffset p 44) (load64 7 18 0) 4 :=
  ⟨standard (bodyOffset p 40) 0x00093383 (load64 7 18 0), coreRow p 1 (by decide),
    rfl, rfl, rfl, bodyAdvance p 40 4 (by decide)⟩

def addCount (p : Preset) :
    RegisterRow p (bodyOffset p 44) (bodyOffset p 46) (cAdd 6 7) 2 :=
  ⟨compressed (bodyOffset p 44) 0x931e (cAdd 6 7), coreRow p 2 (by decide),
    rfl, rfl, rfl, bodyAdvance p 44 2 (by decide)⟩

theorem countBranch {e : Env} {p : Preset} (s : BodyState e p (bodyOffset p 46))
    (test : Prop) [Decidable test] (h : (s.cursor.cpu.reg 6).toNat < (s.cursor.cpu.reg 7).toNat ↔ test) :
    ∃ d : BodyState e p (if test then overflowOffset p else bodyOffset p 50), ∃ ev,
      Chunk e.canRead s.cursor.sail s.cursor.cpu d.cursor.sail d.cursor.cpu ev ∧
      ev = [instructionEvent e (bodyOffset p 46) (frameBase e) []] ∧ ∀ q, d.cursor.cpu.reg q = s.cursor.cpu.reg q := by
  let r := standard (bodyOffset p 46) 0x08736063 (branch 6 7 128 .BLTU)
  have htarget : s.cursor.cpu.pc + (128#13).signExtend 64 = pcAt e (overflowOffset p) := by
    rw [s.cursor.pc]
    change e.base + addr (bodyOffset p 46) + addr 128 = _
    rw [pcNext]
    cases p <;> rfl
  have hr : Retired e.canRead s.cursor.sail s.cursor.cpu 4 (branch 6 7 128 .BLTU) :=
    retireBltu s.cursor.sail s.cursor.cpu s.cursor.view s.cursor.board 6 7 128
      (s.cursor.branchEven htarget (by cases p <;> decide) (by cases p <;> decide))
  have he : cpuStep s.cursor.cpu (branch 6 7 128 .BLTU) = { s.cursor.cpu with
      pc := pcAt e (if test then overflowOffset p else bodyOffset p 50) } := by
    change (if decide ((s.cursor.cpu.reg 6).toNat < (s.cursor.cpu.reg 7).toNat) then _ else _) = _
    by_cases ht : test
    · rw [decide_eq_true (h.mpr ht), ite_eq_left ht]
      change {s.cursor.cpu with pc := s.cursor.cpu.pc + (128#13).signExtend 64} = _
      rw [htarget]
    · rw [decide_eq_false (fun hz => ht (h.mp hz)), ite_eq_right ht]
      change cpuAdvance s.cursor.cpu 4 = _
      have hp : s.cursor.cpu.pc + addr 4 = pcAt e (bodyOffset p 50) := by
        rw [s.cursor.pc, pcNext, bodyAdvance p 46 4 (by decide)]
      exact congrArg (fun pc => {s.cursor.cpu with pc}) hp
  obtain ⟨d, hd, hregs⟩ := s.retireBranch (r := r) (coreRow p 3 (by decide)) rfl hr he
  exact ⟨d, _, hd, congrArg List.singleton (s.cursor.event s.frame.sp (ac := []) rfl), hregs⟩

def countEvents (e : Env) (a : Args) : List Event :=
  [fieldEvent e (bodyOffset a.preset 36) a.depositCount] ++
    [fieldEvent e (bodyOffset a.preset 40) a.room] ++
    [instructionEvent e (bodyOffset a.preset 44) (frameBase e) []] ++
    [instructionEvent e (bodyOffset a.preset 46) (frameBase e) []]

theorem checkedCount {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    (s : BodyState e a.preset (bodyOffset a.preset 36)) (hd : s.cursor.cpu.reg 10 = addr a.depositCount)
    (hr : s.cursor.cpu.reg 18 = addr a.room) (ho : s.cursor.cpu.reg 19 = addr a.size)
    (hfix : s.cursor.cpu.reg 22 = addr (fixedBytes a.preset)) :
    let n := validatorCount (Counts.fromMemory m a)
    ∃ d : BodyState e a.preset (if 2^64 ≤ n then overflowOffset a.preset else bodyOffset a.preset 50), ∃ ev,
      Chunk e.canRead s.cursor.sail s.cursor.cpu d.cursor.sail d.cursor.cpu ev ∧
      ev = countEvents e a ∧ d.cursor.cpu.reg 6 = addr n ∧ d.cursor.cpu.reg 18 = addr a.room ∧
      d.cursor.cpu.reg 19 = addr a.size ∧ d.cursor.cpu.reg 22 = addr (fixedBytes a.preset) := by
  dsimp only
  let p := a.preset
  let n := u64At m a.depositCount
  let v := u64At m a.room
  have hz0 : s.cursor.cpu.reg 10 + (0#12).signExtend 64 = addr a.depositCount := (BitVec.add_zero _).trans hd
  obtain ⟨s1, ev0, h0, hlen0, hdeposits, hregs0⟩ := readField ha s (loadDeposits p)
    he.2.1 he.1 (fun _ h => Or.inl h) (by unfold workingReg keptReg; decide) (by decide) hz0
  have hz1 : s1.cursor.cpu.reg 18 + (0#12).signExtend 64 = addr a.room :=
    (BitVec.add_zero _).trans ((hregs0 18 (by decide)).trans hr)
  have hfield := roomFieldFits he (off := 0) (by decide)
  simp only [Nat.add_zero] at hfield
  obtain ⟨s2, ev1, h1, hlen1, hvalidators, hregs1⟩ := readField ha s1 (loadValidators p)
    hfield.1 he.2.2.1 hfield.2 (by unfold workingReg keptReg; decide) (by decide) hz1
  have hadd : cpuStep s2.cursor.cpu (cAdd 6 7) = cpuPut (cpuAdvance s2.cursor.cpu 2) 6 (addr (n+v)) := by
    change cpuPut (cpuAdvance s2.cursor.cpu 2) 6 (s2.cursor.cpu.reg 6 + s2.cursor.cpu.reg 7) = _
    rw [(hregs1 6 (by decide)).trans hdeposits, hvalidators]
    exact congrArg (cpuPut (cpuAdvance s2.cursor.cpu 2) 6) (BitVec.ofNat_add _ _).symm
  obtain ⟨s3, ev2, h2, hlen2, hsum, hregs2⟩ := (addCount p).replay s2 rfl
    (retireCAdd s2.cursor.sail s2.cursor.cpu s2.cursor.view s2.cursor.board 6 7) 6 _
    (by unfold workingReg keptReg; decide) (by decide) hadd (ac := []) rfl
  have hcarry : (s3.cursor.cpu.reg 6).toNat < (s3.cursor.cpu.reg 7).toNat ↔ 2^64 ≤ n+v := by
    rw [hsum, (hregs2 7 (by decide)).trans hvalidators]
    exact carryTest (GenesisSize.u64At_lt _ _) (GenesisSize.u64At_lt _ _)
  obtain ⟨d, ev3, h3, hlen3, hregs3⟩ := countBranch s3 (2^64 ≤ n+v) hcarry
  have hpres (q : Reg) (h6 : q ≠ 6) (h7 : q ≠ 7) : d.cursor.cpu.reg q = s.cursor.cpu.reg q :=
    (hregs3 q).trans ((hregs2 q h6).trans ((hregs1 q h7).trans (hregs0 q h6)))
  exact ⟨d, ev0++ev1++ev2++ev3, ((h0.append h1).append h2).append h3,
    by rw [hlen0, hlen1, hlen2, hlen3]; rfl,
    (hregs3 6).trans hsum, (hpres 18 (by decide) (by decide)).trans hr,
    (hpres 19 (by decide) (by decide)).trans ho, (hpres 22 (by decide) (by decide)).trans hfix⟩

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

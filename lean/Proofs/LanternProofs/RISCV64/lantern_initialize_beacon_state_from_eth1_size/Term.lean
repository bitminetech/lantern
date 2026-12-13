import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 6000000

inductive Term where
  | validators | votes | roots | attestations

def Term.lane : Term → Nat
  | .validators => 0
  | .votes => 1
  | .roots => 2
  | .attestations => 3

def Term.start (t : Term) : Nat := 50 + 30*t.lane
def Term.stride : Term → Nat
  | .validators => 136
  | .votes => 72
  | .roots => 32
  | .attestations => 848

theorem Term.rowBound (t : Term) (k : Fin 7) : 4+8*t.lane+k.val < core.length := by
  have h := k.isLt
  rw [show core.length = 39 from rfl]
  cases t <;> simp only [Term.lane] <;> omega

def Term.row (t : Term) (p : Preset) (k : Fin 7) : Decoded :=
  let r := core[4+8*t.lane+k.val]'(t.rowBound k)
  { r with offset := bodyOffset p r.offset }

theorem Term.member (t : Term) (p : Preset) (k : Fin 7) : t.row p k ∈ program p :=
  coreRow p _ (t.rowBound k)

def Term.highDisp (t : Term) : BitVec 13 := BitVec.ofNat 13 (174 - (t.start+8))
def Term.sumDisp (t : Term) : BitVec 13 := BitVec.ofNat 13 (174 - (t.start+20))

theorem Term.highDisp_eq (t : Term) : t.highDisp.signExtend 64 = addr (174 - (t.start+8)) := by
  cases t <;> decide

theorem Term.sumDisp_eq (t : Term) : t.sumDisp.signExtend 64 = addr (174 - (t.start+20)) := by
  cases t <;> decide

theorem Term.offset (t : Term) (p : Preset) (k : Fin 7) :
    (t.row p k).offset = bodyOffset p (t.start+4*k.val) := by
  cases t <;> cases p <;> decide +revert

theorem Term.width (t : Term) (p : Preset) (k : Fin 7) :
    (t.row p k).width = if k.val = 6 then 2 else 4 := by
  cases t <;> cases p <;> decide +revert

theorem Term.next (t : Term) (p : Preset) (k : Fin 7) :
    (t.row p k).offset + (t.row p k).width =
      bodyOffset p (if k.val = 6 then t.start+26 else t.start+4*(k.val+1)) := by
  cases t <;> cases p <;> decide +revert

theorem Term.ins0 (t : Term) (p : Preset) :
    (t.row p 0).ins = addi 7 0 (BitVec.ofNat 12 t.stride) := by cases t <;> cases p <;> rfl
theorem Term.ins1 (t : Term) (p : Preset) :
    (t.row p 1).ins = multiply 28 mulHigh := by cases t <;> cases p <;> rfl
theorem Term.ins2 (t : Term) (p : Preset) :
    (t.row p 2).ins = branch 28 0 t.highDisp .BNE := by cases t <;> cases p <;> rfl
theorem Term.ins3 (t : Term) (p : Preset) :
    (t.row p 3).ins = multiply 6 mulLow := by cases t <;> cases p <;> rfl
theorem Term.ins4 (t : Term) (p : Preset) :
    (t.row p 4).ins = alu 28 22 6 .ADD := by cases t <;> cases p <;> rfl
theorem Term.ins5 (t : Term) (p : Preset) :
    (t.row p 5).ins = branch 28 22 t.sumDisp .BLTU := by cases t <;> cases p <;> rfl
theorem Term.ins6 (t : Term) (p : Preset) :
    (t.row p 6).ins = cMove 22 28 := by cases t <;> cases p <;> rfl

theorem Term.fits (t : Term) : t.stride < 2^64 := by cases t <;> decide

theorem Term.addressHigh (t : Term) (p : Preset) (b : Addr) :
    b + addr (bodyOffset p (t.start+8)) + t.highDisp.signExtend 64 = b + addr (overflowOffset p) := by
  rw [t.highDisp_eq, pcNext]
  cases t <;> cases p <;> rfl

theorem Term.addressSum (t : Term) (p : Preset) (b : Addr) :
    b + addr (bodyOffset p (t.start+20)) + t.sumDisp.signExtend 64 = b + addr (overflowOffset p) := by
  rw [t.sumDisp_eq, pcNext]
  cases t <;> cases p <;> rfl

theorem regZero (s : CPU) : s.reg 0#5 = 0 := by simp [CPU.reg]

theorem Term.stepHigh {e : Env} {p : Preset} (t : Term) (s : BodyState e p (bodyOffset p (t.start+8)))
    (test : Prop) [Decidable test] (h : s.cursor.cpu.reg 28 ≠ 0 ↔ test) :
    ∃ c : BodyState e p (if test then overflowOffset p else bodyOffset p (t.start+12)), ∃ ev,
      Chunk e.canRead s.cursor.sail s.cursor.cpu c.cursor.sail c.cursor.cpu ev ∧
      ev = [instructionEvent e (bodyOffset p (t.start+8)) (frameBase e) []] ∧ ∀ q, c.cursor.cpu.reg q = s.cursor.cpu.reg q := by
  let r := t.row p 2
  let x := s.reindex (t.offset p 2).symm
  have hr : Retired e.canRead x.cursor.sail x.cursor.cpu r.width r.ins := by
    rw [t.width p 2, t.ins2 p]
    have h1 : (t.highDisp.signExtend 64).toNat % 2 = 0 := by cases t <;> decide
    have h2 : s.cursor.cpu.pc.toNat % 2 = 0 :=
      s.cursor.pcEven (by cases t <;> cases p <;> decide) (by cases t <;> cases p <;> decide)
    exact retireBne x.cursor.sail x.cursor.cpu x.cursor.view x.cursor.board 28 0 t.highDisp h1 h2
  have hn : isRetIns r.ins = false := by rw [t.ins2 p]; rfl
  have he : cpuStep x.cursor.cpu r.ins = { x.cursor.cpu with
      pc := pcAt e (if test then overflowOffset p else bodyOffset p (t.start+12)) } := by
    rw [t.ins2 p]
    change (if decide (x.cursor.cpu.reg 28#5 ≠ x.cursor.cpu.reg 0#5) then _ else _) = _
    have hx : x.cursor.cpu.reg 28#5 ≠ x.cursor.cpu.reg 0#5 ↔ test := by
      rw [regZero]
      exact h
    by_cases ht : test
    · rw [decide_eq_true (hx.mpr ht), ite_eq_left ht]
      change { x.cursor.cpu with pc := x.cursor.cpu.pc + t.highDisp.signExtend 64 } = _
      have hp : x.cursor.cpu.pc + t.highDisp.signExtend 64 = pcAt e (overflowOffset p) := by
        rw [x.cursor.pc, t.offset p 2]
        exact t.addressHigh p e.base
      exact congrArg (fun pc => { x.cursor.cpu with pc }) hp
    · rw [decide_eq_false (fun hy => ht (hx.mp hy)), ite_eq_right ht]
      change cpuAdvance x.cursor.cpu 4 = _
      have hp : x.cursor.cpu.pc + addr 4 = pcAt e (bodyOffset p (t.start+12)) := by
        rw [x.cursor.pc, pcNext, t.offset p 2, bodyAdvance _ _ _ (by unfold Term.start; omega)]
        rfl
      exact congrArg (fun pc => { x.cursor.cpu with pc }) hp
  obtain ⟨c, hc, hregs⟩ := x.retireBranch (t.member p 2) hn hr he
  refine ⟨c, _, hc, ?_, hregs⟩
  have ha : accesses x.cursor.cpu r.ins = [] := by rw [t.ins2 p]; rfl
  rw [x.cursor.event s.frame.sp ha, t.offset p 2]
  rfl

theorem Term.stepSum {e : Env} {p : Preset} (t : Term) (s : BodyState e p (bodyOffset p (t.start+20)))
    (test : Prop) [Decidable test] (h : (s.cursor.cpu.reg 28).toNat < (s.cursor.cpu.reg 22).toNat ↔ test) :
    ∃ c : BodyState e p (if test then overflowOffset p else bodyOffset p (t.start+24)), ∃ ev,
      Chunk e.canRead s.cursor.sail s.cursor.cpu c.cursor.sail c.cursor.cpu ev ∧
      ev = [instructionEvent e (bodyOffset p (t.start+20)) (frameBase e) []] ∧ ∀ q, c.cursor.cpu.reg q = s.cursor.cpu.reg q := by
  let r := t.row p 5
  let x := s.reindex (t.offset p 5).symm
  have htarget : x.cursor.cpu.pc + t.sumDisp.signExtend 64 = pcAt e (overflowOffset p) := by
    rw [x.cursor.pc, t.offset p 5]
    exact t.addressSum p e.base
  have hr : Retired e.canRead x.cursor.sail x.cursor.cpu r.width r.ins := by
    rw [t.width p 5, t.ins5 p]
    exact retireBltu x.cursor.sail x.cursor.cpu x.cursor.view x.cursor.board 28 22 t.sumDisp
      (x.cursor.branchEven htarget (by cases p <;> decide) (by cases p <;> decide))
  have hn : isRetIns r.ins = false := by rw [t.ins5 p]; rfl
  have he : cpuStep x.cursor.cpu r.ins = { x.cursor.cpu with
      pc := pcAt e (if test then overflowOffset p else bodyOffset p (t.start+24)) } := by
    rw [t.ins5 p]
    change (if decide ((x.cursor.cpu.reg 28).toNat < (x.cursor.cpu.reg 22).toNat) then _ else _) = _
    have hx : (x.cursor.cpu.reg 28).toNat < (x.cursor.cpu.reg 22).toNat ↔ test := h
    by_cases ht : test
    · rw [decide_eq_true (hx.mpr ht), ite_eq_left ht]
      change { x.cursor.cpu with pc := x.cursor.cpu.pc + t.sumDisp.signExtend 64 } = _
      rw [htarget]
    · rw [decide_eq_false (fun hy => ht (hx.mp hy)), ite_eq_right ht]
      change cpuAdvance x.cursor.cpu 4 = _
      have hp : x.cursor.cpu.pc + addr 4 = pcAt e (bodyOffset p (t.start+24)) := by
        rw [x.cursor.pc, pcNext, t.offset p 5, bodyAdvance _ _ _ (by unfold Term.start; omega)]
        rfl
      exact congrArg (fun pc => { x.cursor.cpu with pc }) hp
  obtain ⟨c, hc, hregs⟩ := x.retireBranch (t.member p 5) hn hr he
  refine ⟨c, _, hc, ?_, hregs⟩
  have ha : accesses x.cursor.cpu r.ins = [] := by rw [t.ins5 p]; rfl
  rw [x.cursor.event s.frame.sp ha, t.offset p 5]
  rfl


theorem Term.retireReg {e : Env} {p : Preset} (t : Term) (k : Fin 7)
    (s : BodyState e p (bodyOffset p (t.start+4*k.val))) {i : instruction} {n : Nat}
    (hi : (t.row p k).ins = i) (hn : (t.row p k).width = n) (hc : isRetIns i = false)
    (hr : Retired e.canRead s.cursor.sail s.cursor.cpu n i) (d : Reg) (v : Addr)
    (hd : workingReg d) (hz : d ≠ 0)
    (he : cpuStep s.cursor.cpu i = cpuPut (cpuAdvance s.cursor.cpu n) d v)
    (ha : accesses s.cursor.cpu i = []) :
    ∃ z : BodyState e p (bodyOffset p (if k.val = 6 then t.start+26 else t.start+4*(k.val+1))), ∃ events,
      Chunk e.canRead s.cursor.sail s.cursor.cpu z.cursor.sail z.cursor.cpu events ∧
      events = [instructionEvent e (bodyOffset p (t.start+4*k.val)) (frameBase e) []] ∧ z.cursor.cpu.reg d = v ∧
      ∀ q, q ≠ d → z.cursor.cpu.reg q = s.cursor.cpu.reg q := by
  let r := t.row p k
  let x := s.reindex (t.offset p k).symm
  have hr' : Retired e.canRead x.cursor.sail x.cursor.cpu r.width r.ins := by rw [hi, hn]; exact hr
  have he' : cpuStep x.cursor.cpu r.ins = cpuPut (cpuAdvance x.cursor.cpu r.width) d v := by
    rw [hi, hn]
    exact he
  obtain ⟨z, hrun, hv, hreg⟩ := x.retireReg (t.member p k) (hi.symm ▸ hc) hr' d v hd he' (t.next p k)
  refine ⟨z, _, hrun, ?_, hv hz, hreg⟩
  have ha' : accesses x.cursor.cpu r.ins = [] := by rw [hi]; exact ha
  rw [x.cursor.event s.frame.sp ha', t.offset p k]

def termEvents (e : Env) (p : Preset) (t : Term) (n : Nat) : List Event :=
  (List.range n).map fun k => instructionEvent e (bodyOffset p (t.start+4*k)) (frameBase e) []

theorem Term.replay {e : Env} {p : Preset} (t : Term)
    (s : BodyState e p (bodyOffset p t.start)) (x acc : Nat) (hx : x < 2^64) (ha : acc < 2^64)
    (hvalue : s.cursor.cpu.reg 6 = addr x) (hacc : s.cursor.cpu.reg 22 = addr acc) :
    let product := x * t.stride
    let total := acc + product
    ∃ d : BodyState e p (if 2^64 ≤ total then overflowOffset p else bodyOffset p (t.start+26)), ∃ events,
      Chunk e.canRead s.cursor.sail s.cursor.cpu d.cursor.sail d.cursor.cpu events ∧
      events = termEvents e p t (if 2^64 ≤ product then 3 else if 2^64 ≤ total then 6 else 7) ∧
      d.cursor.cpu.reg 18 = s.cursor.cpu.reg 18 ∧ d.cursor.cpu.reg 19 = s.cursor.cpu.reg 19 ∧
      (total < 2^64 → d.cursor.cpu.reg 22 = addr total) := by
  dsimp only
  let product := x*t.stride
  let total := acc+product
  have ht : (BitVec.ofNat 12 t.stride).signExtend 64 = addr t.stride := by cases t <;> decide
  have he0 : cpuStep s.cursor.cpu (addi 7 0 (BitVec.ofNat 12 t.stride)) =
      cpuPut (cpuAdvance s.cursor.cpu 4) 7 (addr t.stride) := by
    change cpuPut (cpuAdvance s.cursor.cpu 4) 7 (s.cursor.cpu.reg 0#5 + _) = _
    rw [regZero, ht]
    exact congrArg (cpuPut (cpuAdvance s.cursor.cpu 4) 7) (BitVec.zero_add _)
  obtain ⟨s1, ev0, h0, he0len, hs1, hreg1⟩ := t.retireReg (p := p) 0 s (t.ins0 p) (t.width p 0)
    rfl (retireAddi s.cursor.sail s.cursor.cpu s.cursor.view s.cursor.board 7 0 _) 7 _
    (by unfold workingReg keptReg; decide) (by decide) he0 rfl
  let high := mult_to_bits_half .Unsigned .Unsigned (addr x) (addr t.stride) .High
  have he1 : cpuStep s1.cursor.cpu (multiply 28 mulHigh) =
      cpuPut (cpuAdvance s1.cursor.cpu 4) 28 high := by
    change cpuPut (cpuAdvance s1.cursor.cpu 4) 28
      (mult_to_bits_half .Unsigned .Unsigned (s1.cursor.cpu.reg 6) (s1.cursor.cpu.reg 7) .High) = _
    rw [(hreg1 6 (by decide)).trans hvalue, hs1]
  obtain ⟨s2, ev1, h1, he1len, hs2, hreg2⟩ := t.retireReg (p := p) 1 s1 (t.ins1 p) (t.width p 1)
    rfl (retireMultiply s1.cursor.sail s1.cursor.cpu s1.cursor.view s1.cursor.board 28 _) 28 _
    (by unfold workingReg keptReg; decide) (by decide) he1 rfl
  have hehigh : s2.cursor.cpu.reg 28 ≠ 0 ↔ 2^64 ≤ product := by
    rw [hs2]
    exact mulHighNonzero hx t.fits
  obtain ⟨s3, ev2, h2, he2len, hreg3⟩ := t.stepHigh s2 (2^64 ≤ product) hehigh
  by_cases hp : 2^64 ≤ product
  · have htot : 2^64 ≤ total := by unfold total; omega
    rw [show (if 2^64 ≤ acc+x*t.stride then overflowOffset p else bodyOffset p (t.start+26)) =
      overflowOffset p from ite_eq_left htot]
    let d := s3.reindex (ite_eq_left hp)
    refine ⟨d, ev0++ev1++ev2, (h0.append h1).append h2, ?_, ?_, ?_, fun h => (Nat.not_lt.mpr htot h).elim⟩
    · rw [he0len, he1len, he2len, ite_eq_left hp]; rfl
    · exact (hreg3 18).trans ((hreg2 18 (by decide)).trans (hreg1 18 (by decide)))
    · exact (hreg3 19).trans ((hreg2 19 (by decide)).trans (hreg1 19 (by decide)))
  · let d := s3.reindex (ite_eq_right hp)
    have hprod : product < 2^64 := Nat.lt_of_not_ge hp
    have hr6 : d.cursor.cpu.reg 6 = addr x :=
      (hreg3 6).trans ((hreg2 6 (by decide)).trans ((hreg1 6 (by decide)).trans hvalue))
    have hr7 : d.cursor.cpu.reg 7 = addr t.stride :=
      (hreg3 7).trans ((hreg2 7 (by decide)).trans hs1)
    have he3 : cpuStep d.cursor.cpu (multiply 6 mulLow) = cpuPut (cpuAdvance d.cursor.cpu 4) 6 (addr product) := by
      change cpuPut (cpuAdvance d.cursor.cpu 4) 6
        (mult_to_bits_half .Signed .Signed (d.cursor.cpu.reg 6) (d.cursor.cpu.reg 7) .Low) = _
      rw [mulLowExact, hr6, hr7, ← BitVec.ofNat_mul]
    obtain ⟨s4, ev3, h3, he3len, hs4, hreg4⟩ := t.retireReg (p := p) 3 d (t.ins3 p) (t.width p 3)
      rfl (retireMultiply d.cursor.sail d.cursor.cpu d.cursor.view d.cursor.board 6 _) 6 _
      (by unfold workingReg keptReg; decide) (by decide) he3 rfl
    have hr22 : s4.cursor.cpu.reg 22 = addr acc :=
      (hreg4 22 (by decide)).trans ((hreg3 22).trans
        ((hreg2 22 (by decide)).trans ((hreg1 22 (by decide)).trans hacc)))
    have he4 : cpuStep s4.cursor.cpu (alu 28 22 6 .ADD) =
        cpuPut (cpuAdvance s4.cursor.cpu 4) 28 (addr total) := by
      change cpuPut (cpuAdvance s4.cursor.cpu 4) 28 (s4.cursor.cpu.reg 22 + s4.cursor.cpu.reg 6) = _
      rw [hr22, hs4]
      exact congrArg (cpuPut (cpuAdvance s4.cursor.cpu 4) 28) (BitVec.ofNat_add _ _).symm
    obtain ⟨s5, ev4, h4, he4len, hs5, hreg5⟩ := t.retireReg (p := p) 4 s4 (t.ins4 p) (t.width p 4)
      rfl (retireAdd s4.cursor.sail s4.cursor.cpu s4.cursor.view s4.cursor.board 28 22 6) 28 _
      (by unfold workingReg keptReg; decide) (by decide) he4 rfl
    have hrc : (s5.cursor.cpu.reg 28).toNat < (s5.cursor.cpu.reg 22).toNat ↔ 2^64 ≤ total := by
      rw [hs5, (hreg5 22 (by decide)).trans hr22]
      simpa only [total, Nat.add_comm acc product] using carryTest hprod ha
    obtain ⟨s6, ev5, h5, he5len, hreg6⟩ := t.stepSum s5 (2^64 ≤ total) hrc
    have h18 : s6.cursor.cpu.reg 18 = s.cursor.cpu.reg 18 :=
      (hreg6 18).trans ((hreg5 18 (by decide)).trans ((hreg4 18 (by decide)).trans
        ((hreg3 18).trans ((hreg2 18 (by decide)).trans (hreg1 18 (by decide))))))
    have h19 : s6.cursor.cpu.reg 19 = s.cursor.cpu.reg 19 :=
      (hreg6 19).trans ((hreg5 19 (by decide)).trans ((hreg4 19 (by decide)).trans
        ((hreg3 19).trans ((hreg2 19 (by decide)).trans (hreg1 19 (by decide))))))
    let ev := ev0++ev1++ev2++ev3++ev4++ev5
    have hrun : Chunk e.canRead s.cursor.sail s.cursor.cpu s6.cursor.sail s6.cursor.cpu ev :=
      ((((h0.append h1).append h2).append h3).append h4).append h5
    have hlen : ev = termEvents e p t 6 := by
      unfold ev
      rw [he0len, he1len, he2len, he3len, he4len, he5len]
      rfl
    by_cases htot : 2^64 ≤ total
    · rw [show (if 2^64 ≤ acc+x*t.stride then overflowOffset p else bodyOffset p (t.start+26)) =
        overflowOffset p from ite_eq_left htot]
      let u := s6.reindex (ite_eq_left htot)
      exact ⟨u, ev, hrun, by rw [ite_eq_right hp, ite_eq_left htot]; exact hlen,
        h18, h19, fun h => (Nat.not_lt.mpr htot h).elim⟩
    · rw [show (if 2^64 ≤ acc+x*t.stride then overflowOffset p else bodyOffset p (t.start+26)) =
        bodyOffset p (t.start+26) from ite_eq_right htot]
      let u := s6.reindex (ite_eq_right htot)
      have he6 : cpuStep u.cursor.cpu (cMove 22 28) =
          cpuPut (cpuAdvance u.cursor.cpu 2) 22 (addr total) := by
        change cpuPut (cpuAdvance u.cursor.cpu 2) 22 (s6.cursor.cpu.reg 28) = _
        rw [(hreg6 28).trans hs5]
      obtain ⟨s7, ev6, h6, he6len, hs7, hreg7⟩ := t.retireReg (p := p) 6 u (t.ins6 p) (t.width p 6)
        rfl (retireCMove u.cursor.sail u.cursor.cpu u.cursor.view u.cursor.board 22 28) 22 _
        (by unfold workingReg keptReg; decide) (by decide) he6 rfl
      exact ⟨s7, ev++ev6, hrun.append h6,
        by rw [hlen, he6len, ite_eq_right hp, ite_eq_right htot]; rfl,
        (hreg7 18 (by decide)).trans h18, (hreg7 19 (by decide)).trans h19, fun _ => hs7⟩

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

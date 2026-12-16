import LanternProofs.RISCV64.GetAncestor.Before


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GetAncestor

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetAncestor

open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}


set_option maxHeartbeats 3200000 in
theorem begintrue (h : Layout true e a l) (v : Valid true e m a) (_he : Entry m a) :
    ∃ u s, Pre true e m a l u s := by
  obtain ⟨win,al,ld0⟩ := placed h v
  have read := imageReads h v
  let u0 := e.sail
  let s0 := e.cpu
  have b0 : ScalarBoard u0 := h.board ▸ v.board
  have ag0 : StateAgrees e.canRead u0 s0 := h.view ▸ v.view
  have fr0 := Frame.start v
  have pc0 : s0.pc = e.base + addr 0 := by have eq := v.pc;rw [h.entry] at eq;exact eq
  have sp0 : s0.reg 2#5 = e.cpu.reg 2 := rfl
  have ra0 : s0.reg 1#5 = e.cpu.reg 1 := rfl
  have save0 : Saved e s0 := fun _ _ _ => rfl
  have store0 : s0.reg 10#5 = addr a.store := v.argRegs 0 (by simp [argsList])
  have node0 : s0.reg 11#5 = addr a.node := v.argRegs 1 (by simp [argsList])
  have slot0 : s0.reg 12#5 = addr a.slot := v.argRegs 2 (by simp [argsList])
  have out0 : s0.reg 13#5 = addr a.out := v.argRegs 3 (by simp [argsList])
  obtain ⟨u2,hs0,b2,ag2⟩ := stept0 u0 s0 e.base l.hi l.lo b0 ag0 win al read ld0 pc0
  obtain ⟨s2,eq0⟩ : ∃ x, x = cpuStep s0 t0 := ⟨_,rfl⟩
  rw [← eq0] at ag2
  have ev0 : mkEvent s0 t0 = ⟨e.base + addr 0,e.cpu.reg 2,[],none⟩ := by
    unfold mkEvent
    rw [pc0,sp0]
    rfl
  have seg0 := Segment.one (e := e) (i := t0) (s := s0) rfl rfl hs0 eq0 ag2
  rw [ev0] at seg0
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s2.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + (-16#64))
  have save2 := regKept (r := 2#5) (by decide) save0 reg2
  have val2 : s2.reg 2#5 = s0.reg 2#5 + (-16#64) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 2#5) (by decide) (s0.reg 2#5 + (-16#64))
  have pc2 : s2.pc = e.base + addr 2 := by
    rw [eq0]
    exact advance pc0 2
  have sp2 : s2.reg 2#5 = low true e := by
    rw [val2,sp0,low];simp [depth,addr];bv_omega
  have mem2 : s2.mem = s0.mem := by rw [eq0];rfl
  have fr2 := fr0
  erw [← mem2] at fr2
  have ld2 := Frame.loaded h v (s := s2) fr2
  have ra2 := (reg2 1#5 (by decide) (by decide)).trans ra0
  have store2 := (reg2 10#5 (by decide) (by decide)).trans store0
  have node2 := (reg2 11#5 (by decide) (by decide)).trans node0
  have slot2 := (reg2 12#5 (by decide) (by decide)).trans slot0
  have out2 := (reg2 13#5 (by decide) (by decide)).trans out0
  obtain ⟨u4,hs2,b4,ag4⟩ := stept2 u2 s2 e.base l.hi l.lo b2 ag2 win al read ld2 pc2
    (by rw [sp2]; exact (cell v 0 (by decide) (by decide)).1)
    (by rw [sp2]; exact (cell v 0 (by decide) (by decide)).2.1)
  obtain ⟨s4,eq2⟩ : ∃ x, x = cpuStep s2 t2 := ⟨_,rfl⟩
  rw [← eq2] at ag4
  have ev2 : mkEvent s2 t2 = ⟨e.base + addr 2,low true e,[⟨true,low true e + addr 0,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc2,sp2]
    change Event.mk _ _ [⟨true,s2.reg 2#5 + 0#64,8⟩] none = _
    rw [sp2]
  have seg2 := Segment.one (e := e) (i := t2) (s := s2) rfl rfl hs2 eq2 ag4
  rw [ev2] at seg2
  have reg4 : ∀ x, s4.reg x = s2.reg x := by intro x;rw [eq2];rfl
  have save4 : Saved e s4 := fun x hx ne => (reg4 _).trans (save2 x hx ne)
  have sp4 := (reg4 2#5).trans sp2
  have pc4 : s4.pc = e.base + addr 4 := by
    rw [eq2]
    exact advance pc2 2
  have mem4 : s4.mem = store64Mem s2.mem (s2.reg 2#5 + addr 0) (s2.reg 1#5) := by
    rw [eq2];rfl
  rw [sp2,ra2] at mem4
  have fr4 := fr2.write v 0 (by decide) (e.cpu.reg 1) (by simp [depth])
  erw [← mem4] at fr4
  have ld4 := Frame.loaded h v (s := s4) fr4
  have store4 := (reg4 10#5).trans store2
  have node4 := (reg4 11#5).trans node2
  have slot4 := (reg4 12#5).trans slot2
  have out4 := (reg4 13#5).trans out2
  obtain ⟨u8,hs4,b8,ag8⟩ := auipctrue u4 s4 e.base l.hi l.lo b4 ag4 win al read ld4 pc4
  obtain ⟨s8,eq4⟩ : ∃ x, x = cpuStep s4 (iAuipc l.hi) := ⟨_,rfl⟩
  rw [← eq4] at ag8
  have ev4 : mkEvent s4 (iAuipc l.hi) = ⟨e.base + addr 4,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc4,sp4]
    rfl
  have seg4 := Segment.one (e := e) (i := (iAuipc l.hi)) (s := s4) rfl rfl hs4 eq4 ag8
  rw [ev4] at seg4
  have reg8 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s8.reg x = s4.reg x := by
    intro x nz ne
    rw [eq4]
    exact cpuPut_reg_ne (cpuAdvance s4 4) nz ne (s4.pc + (l.hi +++ 0#12).signExtend 64)
  have save8 := regKept (r := 1#5) (by decide) save4 reg8
  have val8 : s8.reg 1#5 = s4.pc + (l.hi +++ 0#12).signExtend 64 := by
    rw [eq4]
    exact cpuPut_reg_eq (cpuAdvance s4 4) (r := 1#5) (by decide) (s4.pc + (l.hi +++ 0#12).signExtend 64)
  have sp8 := (reg8 2#5 (by decide) (by decide)).trans sp4
  have pc8 : s8.pc = e.base + addr 8 := by
    rw [eq4]
    exact advance pc4 4
  have mem8 : s8.mem = s4.mem := by rw [eq4];rfl
  have fr8 := fr4
  erw [← mem8] at fr8
  have ld8 := Frame.loaded h v (s := s8) fr8
  have store8 := (reg8 10#5 (by decide) (by decide)).trans store4
  have node8 := (reg8 11#5 (by decide) (by decide)).trans node4
  have slot8 := (reg8 12#5 (by decide) (by decide)).trans slot4
  have out8 := (reg8 13#5 (by decide) (by decide)).trans out4
  have link : s8.reg 1#5 + l.lo.signExtend 64 = l.callee := by
    rw [val8,pc4,_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.signExtend_auipc_shift]
    exact h.reachable
  have even : (s8.reg 1#5 + l.lo.signExtend 64).toNat % 2 = 0 := by
    rw [link];have := h.leaf.aligned;omega
  obtain ⟨u12,hs8,b12,ag12⟩ := jalrtrue u8 s8 e.base l.hi l.lo b8 ag8 win al read ld8 pc8 even
  obtain ⟨s12,eq8⟩ : ∃ x, x = cpuStep s8 (iJalr l.lo) := ⟨_,rfl⟩
  rw [← eq8] at ag12
  have ev8 : mkEvent s8 (iJalr l.lo) = ⟨e.base + addr 8,low true e,[],some l.callee⟩ := by
    unfold mkEvent
    rw [pc8,sp8]
    change Event.mk _ _ [] (some (Sail.BitVec.update (s8.reg 1#5 + l.lo.signExtend 64) 0 0#1)) = _
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.sail_update_even _ even,link]
  have reg12 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s12.reg x = s8.reg x := by
    intro x nz ne
    rw [eq8]
    exact cpuPut_reg_ne s8 nz ne ((cpuAdvance s8 4).pc)
  have save12 := regKept (r := 1#5) (by decide) save8 reg12
  have val12 : s12.reg 1#5 = (cpuAdvance s8 4).pc := by
    rw [eq8]
    exact cpuPut_reg_eq s8 (r := 1#5) (by decide) ((cpuAdvance s8 4).pc)
  have sp12 := (reg12 2#5 (by decide) (by decide)).trans sp8
  have mem12 : s12.mem = s8.mem := by rw [eq8];rfl
  have fr12 := fr8
  erw [← mem12] at fr12
  have store12 := (reg12 10#5 (by decide) (by decide)).trans store8
  have node12 := (reg12 11#5 (by decide) (by decide)).trans node8
  have slot12 := (reg12 12#5 (by decide) (by decide)).trans slot8
  have out12 := (reg12 13#5 (by decide) (by decide)).trans out8
  refine ⟨u12,s12,b12,ag12,?_,sp12,save12,?_,store12,?_,?_,?_,fr12,?_⟩
  · rw [eq8]
    change Sail.BitVec.update (s8.reg 1#5 + l.lo.signExtend 64) 0 0#1 = _
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.sail_update_even _ even,link]
  · exact val12.trans (advance pc8 4)
  · rw [inner,ite_eq_left (show a.fork = .gloas by simpa using h.chosen.symm)];exact node12
  · rw [inner,ite_eq_left (show a.fork = .gloas by simpa using h.chosen.symm)];exact slot12
  · rw [inner,ite_eq_left (show a.fork = .gloas by simpa using h.chosen.symm)];exact out12
  · intro w t z f es ys leaf tail
    have call := Walk.call (i := iJalr l.lo) (s := s8) rfl hs8 eq8 ag12 leaf tail
    rw [ev8] at call
    exact seg0 (seg2 (seg4 (call)))

set_option maxHeartbeats 3200000 in
theorem beginfalse (h : Layout false e a l) (v : Valid false e m a) (he : Entry m a) :
    ∃ u s, Pre false e m a l u s := by
  obtain ⟨win,al,ld0⟩ := placed h v
  have read := imageReads h v
  let u0 := e.sail
  let s0 := e.cpu
  have b0 : ScalarBoard u0 := h.board ▸ v.board
  have ag0 : StateAgrees e.canRead u0 s0 := h.view ▸ v.view
  have fr0 := Frame.start v
  have pc0 : s0.pc = e.base + addr 0 := by have eq := v.pc;rw [h.entry] at eq;exact eq
  have sp0 : s0.reg 2#5 = e.cpu.reg 2 := rfl
  have ra0 : s0.reg 1#5 = e.cpu.reg 1 := rfl
  have save0 : Saved e s0 := fun _ _ _ => rfl
  have store0 : s0.reg 10#5 = addr a.store := v.argRegs 0 (by simp [argsList])
  have node0 : s0.reg 11#5 = addr a.node := v.argRegs 1 (by simp [argsList])
  have slot0 : s0.reg 12#5 = addr a.slot := v.argRegs 2 (by simp [argsList])
  have out0 : s0.reg 13#5 = addr a.out := v.argRegs 3 (by simp [argsList])
  obtain ⟨u2,hs0,b2,ag2⟩ := stepf0 u0 s0 e.base l.hi l.lo b0 ag0 win al read ld0 pc0
  obtain ⟨s2,eq0⟩ : ∃ x, x = cpuStep s0 f0 := ⟨_,rfl⟩
  rw [← eq0] at ag2
  have ev0 : mkEvent s0 f0 = ⟨e.base + addr 0,e.cpu.reg 2,[],none⟩ := by
    unfold mkEvent
    rw [pc0,sp0]
    rfl
  have seg0 := Segment.one (e := e) (i := f0) (s := s0) rfl rfl hs0 eq0 ag2
  rw [ev0] at seg0
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s2.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + (-64#64))
  have save2 := regKept (r := 2#5) (by decide) save0 reg2
  have val2 : s2.reg 2#5 = s0.reg 2#5 + (-64#64) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 2#5) (by decide) (s0.reg 2#5 + (-64#64))
  have pc2 : s2.pc = e.base + addr 2 := by
    rw [eq0]
    exact advance pc0 2
  have sp2 : s2.reg 2#5 = low false e := by
    rw [val2,sp0,low];simp [depth,addr];bv_omega
  have mem2 : s2.mem = s0.mem := by rw [eq0];rfl
  have fr2 := fr0
  erw [← mem2] at fr2
  have ld2 := Frame.loaded h v (s := s2) fr2
  have ra2 := (reg2 1#5 (by decide) (by decide)).trans ra0
  have store2 := (reg2 10#5 (by decide) (by decide)).trans store0
  have node2 := (reg2 11#5 (by decide) (by decide)).trans node0
  have slot2 := (reg2 12#5 (by decide) (by decide)).trans slot0
  have out2 := (reg2 13#5 (by decide) (by decide)).trans out0
  obtain ⟨u4,hs2,b4,ag4⟩ := stepf2 u2 s2 e.base l.hi l.lo b2 ag2 win al read ld2 pc2
    (by rw [sp2]; exact (cell v 48 (by decide) (by decide)).1)
    (by rw [sp2]; exact (cell v 48 (by decide) (by decide)).2.1)
  obtain ⟨s4,eq2⟩ : ∃ x, x = cpuStep s2 f2 := ⟨_,rfl⟩
  rw [← eq2] at ag4
  have ev2 : mkEvent s2 f2 = ⟨e.base + addr 2,low false e,[⟨true,low false e + addr 48,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc2,sp2]
    change Event.mk _ _ [⟨true,s2.reg 2#5 + 48#64,8⟩] none = _
    rw [sp2]
  have seg2 := Segment.one (e := e) (i := f2) (s := s2) rfl rfl hs2 eq2 ag4
  rw [ev2] at seg2
  have reg4 : ∀ x, s4.reg x = s2.reg x := by intro x;rw [eq2];rfl
  have save4 : Saved e s4 := fun x hx ne => (reg4 _).trans (save2 x hx ne)
  have sp4 := (reg4 2#5).trans sp2
  have pc4 : s4.pc = e.base + addr 4 := by
    rw [eq2]
    exact advance pc2 2
  have mem4 : s4.mem = store64Mem s2.mem (s2.reg 2#5 + addr 48) (s2.reg 1#5) := by
    rw [eq2];rfl
  rw [sp2,ra2] at mem4
  have fr4 := fr2.write v 48 (by decide) (e.cpu.reg 1) (by simp [depth])
  erw [← mem4] at fr4
  have ld4 := Frame.loaded h v (s := s4) fr4
  have store4 := (reg4 10#5).trans store2
  have node4 := (reg4 11#5).trans node2
  have slot4 := (reg4 12#5).trans slot2
  have out4 := (reg4 13#5).trans out2
  obtain ⟨u6,hs4,b6,ag6⟩ := stepf4 u4 s4 e.base l.hi l.lo b4 ag4 win al read ld4 pc4
    (by rw [sp4]; exact (cell v 40 (by decide) (by decide)).1)
    (by rw [sp4]; exact (cell v 40 (by decide) (by decide)).2.1)
  obtain ⟨s6,eq4⟩ : ∃ x, x = cpuStep s4 f4 := ⟨_,rfl⟩
  rw [← eq4] at ag6
  have ev4 : mkEvent s4 f4 = ⟨e.base + addr 4,low false e,[⟨true,low false e + addr 40,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc4,sp4]
    change Event.mk _ _ [⟨true,s4.reg 2#5 + 40#64,8⟩] none = _
    rw [sp4]
  have seg4 := Segment.one (e := e) (i := f4) (s := s4) rfl rfl hs4 eq4 ag6
  rw [ev4] at seg4
  have reg6 : ∀ x, s6.reg x = s4.reg x := by intro x;rw [eq4];rfl
  have save6 : Saved e s6 := fun x hx ne => (reg6 _).trans (save4 x hx ne)
  have sp6 := (reg6 2#5).trans sp4
  have pc6 : s6.pc = e.base + addr 6 := by
    rw [eq4]
    exact advance pc4 2
  have mem6 : s6.mem = store64Mem s4.mem (s4.reg 2#5 + addr 40) (s4.reg 13#5) := by
    rw [eq4];rfl
  rw [sp4,out4] at mem6
  have fr6 := fr4.write v 40 (by decide) (addr a.out) (by simp [depth])
  erw [← mem6] at fr6
  have ld6 := Frame.loaded h v (s := s6) fr6
  have store6 := (reg6 10#5).trans store4
  have node6 := (reg6 11#5).trans node4
  have slot6 := (reg6 12#5).trans slot4
  have out6 := (reg6 13#5).trans out4
  have op6 := operand v he.nodeFit (minWidth a) he.nodeAligned h.node (fun _ w => Or.inr (Or.inl w))
  obtain ⟨u8,hs6,b8,ag8⟩ := stepf6 u6 s6 e.base l.hi l.lo b6 ag6 win al read ld6 pc6
    (by rw [BitVec.add_zero,node6];exact op6.1)
    (by rw [BitVec.add_zero,node6];exact op6.2.1)
    (by rw [BitVec.add_zero,node6];exact op6.2.2)
  obtain ⟨s8,eq6⟩ : ∃ x, x = cpuStep s6 f6 := ⟨_,rfl⟩
  rw [← eq6] at ag8
  have ev6 : mkEvent s6 f6 = ⟨e.base + addr 6,low false e,[⟨false,addr a.node,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc6,sp6]
    change Event.mk _ _ [⟨false,s6.reg 11#5 + 0#64,8⟩] none = _
    rw [BitVec.add_zero,node6]
  have seg6 := Segment.one (e := e) (i := f6) (s := s6) rfl rfl hs6 eq6 ag8
  rw [ev6] at seg6
  have reg8 : ∀ x, x ≠ 0#5 → x ≠ 11#5 → s8.reg x = s6.reg x := by
    intro x nz ne
    rw [eq6]
    exact cpuPut_reg_ne (cpuAdvance s6 2) nz ne (read64Mem s6.mem (s6.reg 11#5))
  have save8 := regKept (r := 11#5) (by decide) save6 reg8
  have val8 : s8.reg 11#5 = read64Mem s6.mem (s6.reg 11#5) := by
    rw [eq6]
    exact cpuPut_reg_eq (cpuAdvance s6 2) (r := 11#5) (by decide) (read64Mem s6.mem (s6.reg 11#5))
  have sp8 := (reg8 2#5 (by decide) (by decide)).trans sp6
  have pc8 : s8.pc = e.base + addr 8 := by
    rw [eq6]
    exact advance pc6 2
  have mem8 : s8.mem = s6.mem := by rw [eq6];rfl
  have fr8 := fr6
  erw [← mem8] at fr8
  have ld8 := Frame.loaded h v (s := s8) fr8
  have store8 := (reg8 10#5 (by decide) (by decide)).trans store6
  have node8 : s8.reg 11#5 = addr (u64At m a.node) := by
    rw [val8,node6]
    exact input (s := s6) v fr6 he.nodeFit (minWidth a) (fun _ w => Or.inr (Or.inl w))
  have slot8 := (reg8 12#5 (by decide) (by decide)).trans slot6
  have out8 := (reg8 13#5 (by decide) (by decide)).trans out6
  have op8 := operand v he.slotFit (by decide) he.slotAligned h.slot (fun _ w => Or.inr (Or.inr w))
  obtain ⟨u10,hs8,b10,ag10⟩ := stepf8 u8 s8 e.base l.hi l.lo b8 ag8 win al read ld8 pc8
    (by rw [BitVec.add_zero,slot8];exact op8.1)
    (by rw [BitVec.add_zero,slot8];exact op8.2.1)
    (by rw [BitVec.add_zero,slot8];exact op8.2.2)
  obtain ⟨s10,eq8⟩ : ∃ x, x = cpuStep s8 f8 := ⟨_,rfl⟩
  rw [← eq8] at ag10
  have ev8 : mkEvent s8 f8 = ⟨e.base + addr 8,low false e,[⟨false,addr a.slot,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc8,sp8]
    change Event.mk _ _ [⟨false,s8.reg 12#5 + 0#64,8⟩] none = _
    rw [BitVec.add_zero,slot8]
  have seg8 := Segment.one (e := e) (i := f8) (s := s8) rfl rfl hs8 eq8 ag10
  rw [ev8] at seg8
  have reg10 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s10.reg x = s8.reg x := by
    intro x nz ne
    rw [eq8]
    exact cpuPut_reg_ne (cpuAdvance s8 2) nz ne (read64Mem s8.mem (s8.reg 12#5))
  have save10 := regKept (r := 12#5) (by decide) save8 reg10
  have val10 : s10.reg 12#5 = read64Mem s8.mem (s8.reg 12#5) := by
    rw [eq8]
    exact cpuPut_reg_eq (cpuAdvance s8 2) (r := 12#5) (by decide) (read64Mem s8.mem (s8.reg 12#5))
  have sp10 := (reg10 2#5 (by decide) (by decide)).trans sp8
  have pc10 : s10.pc = e.base + addr 10 := by
    rw [eq8]
    exact advance pc8 2
  have mem10 : s10.mem = s8.mem := by rw [eq8];rfl
  have fr10 := fr8
  erw [← mem10] at fr10
  have ld10 := Frame.loaded h v (s := s10) fr10
  have store10 := (reg10 10#5 (by decide) (by decide)).trans store8
  have node10 := (reg10 11#5 (by decide) (by decide)).trans node8
  have slot10 : s10.reg 12#5 = addr (u64At m a.slot) := by
    rw [val10,slot8]
    exact input (s := s8) v fr8 he.slotFit (by decide) (fun _ w => Or.inr (Or.inr w))
  have out10 := (reg10 13#5 (by decide) (by decide)).trans out8
  obtain ⟨u12,hs10,b12,ag12⟩ := stepf10 u10 s10 e.base l.hi l.lo b10 ag10 win al read ld10 pc10
    (by rw [sp10]; exact (cell v 0 (by decide) (by decide)).1)
    (by rw [sp10]; exact (cell v 0 (by decide) (by decide)).2.1)
  obtain ⟨s12,eq10⟩ : ∃ x, x = cpuStep s10 f10 := ⟨_,rfl⟩
  rw [← eq10] at ag12
  have ev10 : mkEvent s10 f10 = ⟨e.base + addr 10,low false e,[⟨true,low false e + addr 0,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc10,sp10]
    change Event.mk _ _ [⟨true,s10.reg 2#5 + 0#64,8⟩] none = _
    rw [sp10]
  have seg10 := Segment.one (e := e) (i := f10) (s := s10) rfl rfl hs10 eq10 ag12
  rw [ev10] at seg10
  have reg12 : ∀ x, s12.reg x = s10.reg x := by intro x;rw [eq10];rfl
  have save12 : Saved e s12 := fun x hx ne => (reg12 _).trans (save10 x hx ne)
  have sp12 := (reg12 2#5).trans sp10
  have pc12 : s12.pc = e.base + addr 12 := by
    rw [eq10]
    exact advance pc10 2
  have mem12 : s12.mem = store64Mem s10.mem (s10.reg 2#5 + addr 0) (s10.reg 11#5) := by
    rw [eq10];rfl
  rw [sp10,node10] at mem12
  have fr12 := fr10.write v 0 (by decide) (addr (index m a)) (by simp [depth])
  erw [← mem12] at fr12
  have ld12 := Frame.loaded h v (s := s12) fr12
  have store12 := (reg12 10#5).trans store10
  have node12 := (reg12 11#5).trans node10
  have slot12 := (reg12 12#5).trans slot10
  have out12 := (reg12 13#5).trans out10
  obtain ⟨u14,hs12,b14,ag14⟩ := stepf12 u12 s12 e.base l.hi l.lo b12 ag12 win al read ld12 pc12
  obtain ⟨s14,eq12⟩ : ∃ x, x = cpuStep s12 f12 := ⟨_,rfl⟩
  rw [← eq12] at ag14
  have ev12 : mkEvent s12 f12 = ⟨e.base + addr 12,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc12,sp12]
    rfl
  have seg12 := Segment.one (e := e) (i := f12) (s := s12) rfl rfl hs12 eq12 ag14
  rw [ev12] at seg12
  have reg14 : ∀ x, x ≠ 0#5 → x ≠ 7#5 → s14.reg x = s12.reg x := by
    intro x nz ne
    rw [eq12]
    exact cpuPut_reg_ne (cpuAdvance s12 2) nz ne (2#64)
  have save14 := regKept (r := 7#5) (by decide) save12 reg14
  have val14 : s14.reg 7#5 = 2#64 := by
    rw [eq12]
    exact cpuPut_reg_eq (cpuAdvance s12 2) (r := 7#5) (by decide) (2#64)
  have sp14 := (reg14 2#5 (by decide) (by decide)).trans sp12
  have pc14 : s14.pc = e.base + addr 14 := by
    rw [eq12]
    exact advance pc12 2
  have mem14 : s14.mem = s12.mem := by rw [eq12];rfl
  have fr14 := fr12
  erw [← mem14] at fr14
  have ld14 := Frame.loaded h v (s := s14) fr14
  have store14 := (reg14 10#5 (by decide) (by decide)).trans store12
  have node14 := (reg14 11#5 (by decide) (by decide)).trans node12
  have slot14 := (reg14 12#5 (by decide) (by decide)).trans slot12
  have out14 := (reg14 13#5 (by decide) (by decide)).trans out12
  have imm14 := val14
  obtain ⟨u16,hs14,b16,ag16⟩ := stepf14 u14 s14 e.base l.hi l.lo b14 ag14 win al read ld14 pc14
    (by rw [sp14]; exact (cell v 8 (by decide) (by decide)).1)
    (by rw [sp14]; exact (cell v 8 (by decide) (by decide)).2.1)
  obtain ⟨s16,eq14⟩ : ∃ x, x = cpuStep s14 f14 := ⟨_,rfl⟩
  rw [← eq14] at ag16
  have ev14 : mkEvent s14 f14 = ⟨e.base + addr 14,low false e,[⟨true,low false e + addr 8,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc14,sp14]
    change Event.mk _ _ [⟨true,s14.reg 2#5 + 8#64,8⟩] none = _
    rw [sp14]
  have seg14 := Segment.one (e := e) (i := f14) (s := s14) rfl rfl hs14 eq14 ag16
  rw [ev14] at seg14
  have reg16 : ∀ x, s16.reg x = s14.reg x := by intro x;rw [eq14];rfl
  have save16 : Saved e s16 := fun x hx ne => (reg16 _).trans (save14 x hx ne)
  have sp16 := (reg16 2#5).trans sp14
  have pc16 : s16.pc = e.base + addr 16 := by
    rw [eq14]
    exact advance pc14 2
  have mem16 : s16.mem = store64Mem s14.mem (s14.reg 2#5 + addr 8) (s14.reg 7#5) := by
    rw [eq14];rfl
  rw [sp14,imm14] at mem16
  have fr16 := fr14.write v 8 (by decide) (2) (by simp [depth])
  erw [← mem16] at fr16
  have ld16 := Frame.loaded h v (s := s16) fr16
  have store16 := (reg16 10#5).trans store14
  have node16 := (reg16 11#5).trans node14
  have slot16 := (reg16 12#5).trans slot14
  have out16 := (reg16 13#5).trans out14
  obtain ⟨u18,hs16,b18,ag18⟩ := stepf16 u16 s16 e.base l.hi l.lo b16 ag16 win al read ld16 pc16
    (by rw [sp16]; exact (cell v 16 (by decide) (by decide)).1)
    (by rw [sp16]; exact (cell v 16 (by decide) (by decide)).2.1)
  obtain ⟨s18,eq16⟩ : ∃ x, x = cpuStep s16 f16 := ⟨_,rfl⟩
  rw [← eq16] at ag18
  have ev16 : mkEvent s16 f16 = ⟨e.base + addr 16,low false e,[⟨true,low false e + addr 16,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc16,sp16]
    change Event.mk _ _ [⟨true,s16.reg 2#5 + 16#64,8⟩] none = _
    rw [sp16]
  have seg16 := Segment.one (e := e) (i := f16) (s := s16) rfl rfl hs16 eq16 ag18
  rw [ev16] at seg16
  have reg18 : ∀ x, s18.reg x = s16.reg x := by intro x;rw [eq16];rfl
  have save18 : Saved e s18 := fun x hx ne => (reg18 _).trans (save16 x hx ne)
  have sp18 := (reg18 2#5).trans sp16
  have pc18 : s18.pc = e.base + addr 18 := by
    rw [eq16]
    exact advance pc16 2
  have mem18 : s18.mem = store64Mem s16.mem (s16.reg 2#5 + addr 16) (s16.reg 12#5) := by
    rw [eq16];rfl
  rw [sp16,slot16] at mem18
  have fr18 := fr16.write v 16 (by decide) (addr (target m a)) (by simp [depth])
  erw [← mem18] at fr18
  have ld18 := Frame.loaded h v (s := s18) fr18
  have store18 := (reg18 10#5).trans store16
  have node18 := (reg18 11#5).trans node16
  have slot18 := (reg18 12#5).trans slot16
  have out18 := (reg18 13#5).trans out16
  obtain ⟨u20,hs18,b20,ag20⟩ := stepf18 u18 s18 e.base l.hi l.lo b18 ag18 win al read ld18 pc18
  obtain ⟨s20,eq18⟩ : ∃ x, x = cpuStep s18 f18 := ⟨_,rfl⟩
  rw [← eq18] at ag20
  have ev18 : mkEvent s18 f18 = ⟨e.base + addr 18,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc18,sp18]
    rfl
  have seg18 := Segment.one (e := e) (i := f18) (s := s18) rfl rfl hs18 eq18 ag20
  rw [ev18] at seg18
  have reg20 : ∀ x, x ≠ 0#5 → x ≠ 11#5 → s20.reg x = s18.reg x := by
    intro x nz ne
    rw [eq18]
    exact cpuPut_reg_ne (cpuAdvance s18 2) nz ne (s18.reg 2#5)
  have save20 := regKept (r := 11#5) (by decide) save18 reg20
  have val20 : s20.reg 11#5 = s18.reg 2#5 := by
    rw [eq18]
    exact cpuPut_reg_eq (cpuAdvance s18 2) (r := 11#5) (by decide) (s18.reg 2#5)
  have sp20 := (reg20 2#5 (by decide) (by decide)).trans sp18
  have pc20 : s20.pc = e.base + addr 20 := by
    rw [eq18]
    exact advance pc18 2
  have mem20 : s20.mem = s18.mem := by rw [eq18];rfl
  have fr20 := fr18
  erw [← mem20] at fr20
  have ld20 := Frame.loaded h v (s := s20) fr20
  have store20 := (reg20 10#5 (by decide) (by decide)).trans store18
  have node20 : s20.reg 11#5 = addr (loc (low false e) 0) := by
    rw [val20,sp18,address] <;> simp [addr]
  have slot20 := (reg20 12#5 (by decide) (by decide)).trans slot18
  have out20 := (reg20 13#5 (by decide) (by decide)).trans out18
  obtain ⟨u22,hs20,b22,ag22⟩ := stepf20 u20 s20 e.base l.hi l.lo b20 ag20 win al read ld20 pc20
  obtain ⟨s22,eq20⟩ : ∃ x, x = cpuStep s20 f20 := ⟨_,rfl⟩
  rw [← eq20] at ag22
  have ev20 : mkEvent s20 f20 = ⟨e.base + addr 20,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc20,sp20]
    rfl
  have seg20 := Segment.one (e := e) (i := f20) (s := s20) rfl rfl hs20 eq20 ag22
  rw [ev20] at seg20
  have reg22 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s22.reg x = s20.reg x := by
    intro x nz ne
    rw [eq20]
    exact cpuPut_reg_ne (cpuAdvance s20 2) nz ne (s20.reg 2#5 + 16#64)
  have save22 := regKept (r := 12#5) (by decide) save20 reg22
  have val22 : s22.reg 12#5 = s20.reg 2#5 + 16#64 := by
    rw [eq20]
    exact cpuPut_reg_eq (cpuAdvance s20 2) (r := 12#5) (by decide) (s20.reg 2#5 + 16#64)
  have sp22 := (reg22 2#5 (by decide) (by decide)).trans sp20
  have pc22 : s22.pc = e.base + addr 22 := by
    rw [eq20]
    exact advance pc20 2
  have mem22 : s22.mem = s20.mem := by rw [eq20];rfl
  have fr22 := fr20
  erw [← mem22] at fr22
  have ld22 := Frame.loaded h v (s := s22) fr22
  have store22 := (reg22 10#5 (by decide) (by decide)).trans store20
  have node22 := (reg22 11#5 (by decide) (by decide)).trans node20
  have slot22 : s22.reg 12#5 = addr (loc (low false e) 16) := by
    rw [val22,sp20,address] <;> simp [addr]
  have out22 := (reg22 13#5 (by decide) (by decide)).trans out20
  obtain ⟨u24,hs22,b24,ag24⟩ := stepf22 u22 s22 e.base l.hi l.lo b22 ag22 win al read ld22 pc22
  obtain ⟨s24,eq22⟩ : ∃ x, x = cpuStep s22 f22 := ⟨_,rfl⟩
  rw [← eq22] at ag24
  have ev22 : mkEvent s22 f22 = ⟨e.base + addr 22,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc22,sp22]
    rfl
  have seg22 := Segment.one (e := e) (i := f22) (s := s22) rfl rfl hs22 eq22 ag24
  rw [ev22] at seg22
  have reg24 : ∀ x, x ≠ 0#5 → x ≠ 13#5 → s24.reg x = s22.reg x := by
    intro x nz ne
    rw [eq22]
    exact cpuPut_reg_ne (cpuAdvance s22 2) nz ne (s22.reg 2#5 + 24#64)
  have save24 := regKept (r := 13#5) (by decide) save22 reg24
  have val24 : s24.reg 13#5 = s22.reg 2#5 + 24#64 := by
    rw [eq22]
    exact cpuPut_reg_eq (cpuAdvance s22 2) (r := 13#5) (by decide) (s22.reg 2#5 + 24#64)
  have sp24 := (reg24 2#5 (by decide) (by decide)).trans sp22
  have pc24 : s24.pc = e.base + addr 24 := by
    rw [eq22]
    exact advance pc22 2
  have mem24 : s24.mem = s22.mem := by rw [eq22];rfl
  have fr24 := fr22
  erw [← mem24] at fr24
  have ld24 := Frame.loaded h v (s := s24) fr24
  have store24 := (reg24 10#5 (by decide) (by decide)).trans store22
  have node24 := (reg24 11#5 (by decide) (by decide)).trans node22
  have slot24 := (reg24 12#5 (by decide) (by decide)).trans slot22
  have out24 : s24.reg 13#5 = addr (loc (low false e) 24) := by
    rw [val24,sp22,address] <;> simp [addr]
  obtain ⟨u28,hs24,b28,ag28⟩ := auipcfalse u24 s24 e.base l.hi l.lo b24 ag24 win al read ld24 pc24
  obtain ⟨s28,eq24⟩ : ∃ x, x = cpuStep s24 (iAuipc l.hi) := ⟨_,rfl⟩
  rw [← eq24] at ag28
  have ev24 : mkEvent s24 (iAuipc l.hi) = ⟨e.base + addr 24,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc24,sp24]
    rfl
  have seg24 := Segment.one (e := e) (i := (iAuipc l.hi)) (s := s24) rfl rfl hs24 eq24 ag28
  rw [ev24] at seg24
  have reg28 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s28.reg x = s24.reg x := by
    intro x nz ne
    rw [eq24]
    exact cpuPut_reg_ne (cpuAdvance s24 4) nz ne (s24.pc + (l.hi +++ 0#12).signExtend 64)
  have save28 := regKept (r := 1#5) (by decide) save24 reg28
  have val28 : s28.reg 1#5 = s24.pc + (l.hi +++ 0#12).signExtend 64 := by
    rw [eq24]
    exact cpuPut_reg_eq (cpuAdvance s24 4) (r := 1#5) (by decide) (s24.pc + (l.hi +++ 0#12).signExtend 64)
  have sp28 := (reg28 2#5 (by decide) (by decide)).trans sp24
  have pc28 : s28.pc = e.base + addr 28 := by
    rw [eq24]
    exact advance pc24 4
  have mem28 : s28.mem = s24.mem := by rw [eq24];rfl
  have fr28 := fr24
  erw [← mem28] at fr28
  have ld28 := Frame.loaded h v (s := s28) fr28
  have store28 := (reg28 10#5 (by decide) (by decide)).trans store24
  have node28 := (reg28 11#5 (by decide) (by decide)).trans node24
  have slot28 := (reg28 12#5 (by decide) (by decide)).trans slot24
  have out28 := (reg28 13#5 (by decide) (by decide)).trans out24
  have link : s28.reg 1#5 + l.lo.signExtend 64 = l.callee := by
    rw [val28,pc24,_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.signExtend_auipc_shift]
    exact h.reachable
  have even : (s28.reg 1#5 + l.lo.signExtend 64).toNat % 2 = 0 := by
    rw [link];have := h.leaf.aligned;omega
  obtain ⟨u32,hs28,b32,ag32⟩ := jalrfalse u28 s28 e.base l.hi l.lo b28 ag28 win al read ld28 pc28 even
  obtain ⟨s32,eq28⟩ : ∃ x, x = cpuStep s28 (iJalr l.lo) := ⟨_,rfl⟩
  rw [← eq28] at ag32
  have ev28 : mkEvent s28 (iJalr l.lo) = ⟨e.base + addr 28,low false e,[],some l.callee⟩ := by
    unfold mkEvent
    rw [pc28,sp28]
    change Event.mk _ _ [] (some (Sail.BitVec.update (s28.reg 1#5 + l.lo.signExtend 64) 0 0#1)) = _
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.sail_update_even _ even,link]
  have reg32 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s32.reg x = s28.reg x := by
    intro x nz ne
    rw [eq28]
    exact cpuPut_reg_ne s28 nz ne ((cpuAdvance s28 4).pc)
  have save32 := regKept (r := 1#5) (by decide) save28 reg32
  have val32 : s32.reg 1#5 = (cpuAdvance s28 4).pc := by
    rw [eq28]
    exact cpuPut_reg_eq s28 (r := 1#5) (by decide) ((cpuAdvance s28 4).pc)
  have sp32 := (reg32 2#5 (by decide) (by decide)).trans sp28
  have mem32 : s32.mem = s28.mem := by rw [eq28];rfl
  have fr32 := fr28
  erw [← mem32] at fr32
  have store32 := (reg32 10#5 (by decide) (by decide)).trans store28
  have node32 := (reg32 11#5 (by decide) (by decide)).trans node28
  have slot32 := (reg32 12#5 (by decide) (by decide)).trans slot28
  have out32 := (reg32 13#5 (by decide) (by decide)).trans out28
  refine ⟨u32,s32,b32,ag32,?_,sp32,save32,?_,store32,?_,?_,?_,fr32,?_⟩
  · rw [eq28]
    change Sail.BitVec.update (s28.reg 1#5 + l.lo.signExtend 64) 0 0#1 = _
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.sail_update_even _ even,link]
  · exact val32.trans (advance pc28 4)
  · rw [inner,ite_eq_right (show a.fork ≠ .gloas by simpa using h.chosen.symm)];exact node32
  · rw [inner,ite_eq_right (show a.fork ≠ .gloas by simpa using h.chosen.symm)];exact slot32
  · rw [inner,ite_eq_right (show a.fork ≠ .gloas by simpa using h.chosen.symm)];exact out32
  · intro w t z f es ys leaf tail
    have call := Walk.call (i := iJalr l.lo) (s := s28) rfl hs28 eq28 ag32 leaf tail
    rw [ev28] at call
    exact seg0 (seg2 (seg4 (seg6 (seg8 (seg10 (seg12 (seg14 (seg16 (seg18 (seg20 (seg22 (seg24 (call)))))))))))))

end Lantern.Proofs.RISCV64.GetAncestor

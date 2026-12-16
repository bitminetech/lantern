import LanternProofs.RISCV64.CheckpointBlock.Before


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.CheckpointBlock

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

open Lantern.Reference.CheckpointBlock

open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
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
theorem overtrue (h : Layout true e a l) (v : Valid true e m a) (he : Entry m a)
    (test : high m a ≠ 0) :
    ∃ u s, Bad true e m a u s := by
  have ep : a.preset = .minimal := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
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
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + (-32#64))
  have save2 := regKept (r := 2#5) (by decide) save0 reg2
  have val2 : s2.reg 2#5 = s0.reg 2#5 + (-32#64) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 2#5) (by decide) (s0.reg 2#5 + (-32#64))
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
    (by rw [sp2]; exact (cell v 16 (by decide) (by decide)).1)
    (by rw [sp2]; exact (cell v 16 (by decide) (by decide)).2.1)
  obtain ⟨s4,eq2⟩ : ∃ x, x = cpuStep s2 t2 := ⟨_,rfl⟩
  rw [← eq2] at ag4
  have ev2 : mkEvent s2 t2 = ⟨e.base + addr 2,low true e,[⟨true,low true e + addr 16,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc2,sp2]
    change Event.mk _ _ [⟨true,s2.reg 2#5 + 16#64,8⟩] none = _
    rw [sp2]
  have seg2 := Segment.one (e := e) (i := t2) (s := s2) rfl rfl hs2 eq2 ag4
  rw [ev2] at seg2
  have reg4 : ∀ x, s4.reg x = s2.reg x := by intro x;rw [eq2];rfl
  have save4 : Saved e s4 := fun x hx ne => (reg4 _).trans (save2 x hx ne)
  have sp4 := (reg4 2#5).trans sp2
  have pc4 : s4.pc = e.base + addr 4 := by
    rw [eq2]
    exact advance pc2 2
  have mem4 : s4.mem = store64Mem s2.mem (s2.reg 2#5 + addr 16) (s2.reg 1#5) := by
    rw [eq2];rfl
  rw [sp2,ra2] at mem4
  have fr4 := fr2.write v 16 (by decide) (e.cpu.reg 1) (by simp [depth])
  erw [← mem4] at fr4
  have ld4 := Frame.loaded h v (s := s4) fr4
  have store4 := (reg4 10#5).trans store2
  have node4 := (reg4 11#5).trans node2
  have slot4 := (reg4 12#5).trans slot2
  have out4 := (reg4 13#5).trans out2
  have op4 := operand v he.slotFit (by decide) he.slotAligned h.slot (fun _ w => Or.inr (Or.inr w))
  obtain ⟨u6,hs4,b6,ag6⟩ := stept4 u4 s4 e.base l.hi l.lo b4 ag4 win al read ld4 pc4
    (by rw [BitVec.add_zero,slot4];exact op4.1)
    (by rw [BitVec.add_zero,slot4];exact op4.2.1)
    (by rw [BitVec.add_zero,slot4];exact op4.2.2)
  obtain ⟨s6,eq4⟩ : ∃ x, x = cpuStep s4 t4 := ⟨_,rfl⟩
  rw [← eq4] at ag6
  have ev4 : mkEvent s4 t4 = ⟨e.base + addr 4,low true e,[⟨false,addr a.slot,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc4,sp4]
    change Event.mk _ _ [⟨false,s4.reg 12#5 + 0#64,8⟩] none = _
    rw [BitVec.add_zero,slot4]
  have seg4 := Segment.one (e := e) (i := t4) (s := s4) rfl rfl hs4 eq4 ag6
  rw [ev4] at seg4
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s6.reg x = s4.reg x := by
    intro x nz ne
    rw [eq4]
    exact cpuPut_reg_ne (cpuAdvance s4 2) nz ne (read64Mem s4.mem (s4.reg 12#5))
  have save6 := regKept (r := 12#5) (by decide) save4 reg6
  have val6 : s6.reg 12#5 = read64Mem s4.mem (s4.reg 12#5) := by
    rw [eq4]
    exact cpuPut_reg_eq (cpuAdvance s4 2) (r := 12#5) (by decide) (read64Mem s4.mem (s4.reg 12#5))
  have sp6 := (reg6 2#5 (by decide) (by decide)).trans sp4
  have pc6 : s6.pc = e.base + addr 6 := by
    rw [eq4]
    exact advance pc4 2
  have mem6 : s6.mem = s4.mem := by rw [eq4];rfl
  have fr6 := fr4
  erw [← mem6] at fr6
  have ld6 := Frame.loaded h v (s := s6) fr6
  have store6 := (reg6 10#5 (by decide) (by decide)).trans store4
  have node6 := (reg6 11#5 (by decide) (by decide)).trans node4
  have slot6 : s6.reg 12#5 = addr (u64At m a.slot) := by
    rw [val6,slot4]
    exact input (s := s4) v fr4 he.slotFit (by decide) (fun _ w => Or.inr (Or.inr w))
  have out6 := (reg6 13#5 (by decide) (by decide)).trans out4
  obtain ⟨u10,hs6,b10,ag10⟩ := stept6 u6 s6 e.base l.hi l.lo b6 ag6 win al read ld6 pc6
  obtain ⟨s10,eq6⟩ : ∃ x, x = cpuStep s6 t6 := ⟨_,rfl⟩
  rw [← eq6] at ag10
  have ev6 : mkEvent s6 t6 = ⟨e.base + addr 6,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc6,sp6]
    rfl
  have seg6 := Segment.one (e := e) (i := t6) (s := s6) rfl rfl hs6 eq6 ag10
  rw [ev6] at seg6
  have reg10 : ∀ x, x ≠ 0#5 → x ≠ 14#5 → s10.reg x = s6.reg x := by
    intro x nz ne
    rw [eq6]
    exact cpuPut_reg_ne (cpuAdvance s6 4) nz ne (s6.reg 12#5 >>> (61 : Nat))
  have save10 := keep14 save6 reg10
  have val10 : s10.reg 14#5 = s6.reg 12#5 >>> (61 : Nat) := by
    rw [eq6]
    exact cpuPut_reg_eq (cpuAdvance s6 4) (r := 14#5) (by decide) (s6.reg 12#5 >>> (61 : Nat))
  have sp10 := (reg10 2#5 (by decide) (by decide)).trans sp6
  have pc10 : s10.pc = e.base + addr 10 := by
    rw [eq6]
    exact advance pc6 4
  have mem10 : s10.mem = s6.mem := by rw [eq6];rfl
  have fr10 := fr6
  erw [← mem10] at fr10
  have ld10 := Frame.loaded h v (s := s10) fr10
  have store10 := (reg10 10#5 (by decide) (by decide)).trans store6
  have node10 := (reg10 11#5 (by decide) (by decide)).trans node6
  have slot10 := (reg10 12#5 (by decide) (by decide)).trans slot6
  have out10 := (reg10 13#5 (by decide) (by decide)).trans out6
  obtain ⟨u32,hs10,b32,ag32⟩ := stept10 u10 s10 e.base l.hi l.lo b10 ag10 win al read ld10 pc10
  obtain ⟨s32,eq10⟩ : ∃ x, x = cpuStep s10 t10 := ⟨_,rfl⟩
  rw [← eq10] at ag32
  have ev10 : mkEvent s10 t10 = ⟨e.base + addr 10,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc10,sp10]
    rfl
  have seg10 := Segment.one (e := e) (i := t10) (s := s10) rfl rfl hs10 eq10 ag32
  rw [ev10] at seg10
  have reg32 : ∀ x, s32.reg x = s10.reg x := by intro x;rw [eq10];rfl
  have save32 : Saved e s32 := fun x hx ne => (reg32 _).trans (save10 x hx ne)
  have sp32 := (reg32 2#5).trans sp10
  have pc32 : s32.pc = e.base + addr 32 := by
    rw [eq10]
    change (if s10.reg 14#5 ≠ 0 then s10.pc + 22 else (cpuAdvance s10 2).pc) = _
    have z : s10.reg 14#5 = addr (high m a) := by
      rw [val10,slot6,← highWord,ep];rfl
    rw [z,ite_eq_left (highNe test)]
    exact advance pc10 22
  have mem32 : s32.mem = s10.mem := by rw [eq10];rfl
  have fr32 := fr10
  erw [← mem32] at fr32
  have ld32 := Frame.loaded h v (s := s32) fr32
  have store32 := (reg32 10#5).trans store10
  have node32 := (reg32 11#5).trans node10
  have slot32 := (reg32 12#5).trans slot10
  have out32 := (reg32 13#5).trans out10
  obtain ⟨u34,hs32,b34,ag34⟩ := stept32 u32 s32 e.base l.hi l.lo b32 ag32 win al read ld32 pc32
  obtain ⟨s34,eq32⟩ : ∃ x, x = cpuStep s32 t32 := ⟨_,rfl⟩
  rw [← eq32] at ag34
  have ev32 : mkEvent s32 t32 = ⟨e.base + addr 32,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc32,sp32]
    rfl
  have seg32 := Segment.one (e := e) (i := t32) (s := s32) rfl rfl hs32 eq32 ag34
  rw [ev32] at seg32
  have reg34 : ∀ x, x ≠ 0#5 → x ≠ 10#5 → s34.reg x = s32.reg x := by
    intro x nz ne
    rw [eq32]
    exact cpuPut_reg_ne (cpuAdvance s32 2) nz ne (4#64)
  have save34 := regKept (r := 10#5) (by decide) save32 reg34
  have val34 : s34.reg 10#5 = 4#64 := by
    rw [eq32]
    exact cpuPut_reg_eq (cpuAdvance s32 2) (r := 10#5) (by decide) (4#64)
  have sp34 := (reg34 2#5 (by decide) (by decide)).trans sp32
  have pc34 : s34.pc = e.base + addr 34 := by
    rw [eq32]
    exact advance pc32 2
  have mem34 : s34.mem = s32.mem := by rw [eq32];rfl
  have fr34 := fr32
  erw [← mem34] at fr34
  have ld34 := Frame.loaded h v (s := s34) fr34
  have store34 := val34
  have node34 := (reg34 11#5 (by decide) (by decide)).trans node32
  have slot34 := (reg34 12#5 (by decide) (by decide)).trans slot32
  have out34 := (reg34 13#5 (by decide) (by decide)).trans out32
  refine ⟨u34,s34,b34,ag34,pc34,sp34,save34,val34,fr34,?_⟩
  intro z f ys tail
  exact seg0 (seg2 (seg4 (seg6 (seg10 (seg32 (tail))))))

set_option maxHeartbeats 3200000 in
theorem overfalse (h : Layout false e a l) (v : Valid false e m a) (he : Entry m a)
    (test : high m a ≠ 0) :
    ∃ u s, Bad false e m a u s := by
  have ep : a.preset = .mainnet := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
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
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + (-32#64))
  have save2 := regKept (r := 2#5) (by decide) save0 reg2
  have val2 : s2.reg 2#5 = s0.reg 2#5 + (-32#64) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 2#5) (by decide) (s0.reg 2#5 + (-32#64))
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
    (by rw [sp2]; exact (cell v 16 (by decide) (by decide)).1)
    (by rw [sp2]; exact (cell v 16 (by decide) (by decide)).2.1)
  obtain ⟨s4,eq2⟩ : ∃ x, x = cpuStep s2 f2 := ⟨_,rfl⟩
  rw [← eq2] at ag4
  have ev2 : mkEvent s2 f2 = ⟨e.base + addr 2,low false e,[⟨true,low false e + addr 16,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc2,sp2]
    change Event.mk _ _ [⟨true,s2.reg 2#5 + 16#64,8⟩] none = _
    rw [sp2]
  have seg2 := Segment.one (e := e) (i := f2) (s := s2) rfl rfl hs2 eq2 ag4
  rw [ev2] at seg2
  have reg4 : ∀ x, s4.reg x = s2.reg x := by intro x;rw [eq2];rfl
  have save4 : Saved e s4 := fun x hx ne => (reg4 _).trans (save2 x hx ne)
  have sp4 := (reg4 2#5).trans sp2
  have pc4 : s4.pc = e.base + addr 4 := by
    rw [eq2]
    exact advance pc2 2
  have mem4 : s4.mem = store64Mem s2.mem (s2.reg 2#5 + addr 16) (s2.reg 1#5) := by
    rw [eq2];rfl
  rw [sp2,ra2] at mem4
  have fr4 := fr2.write v 16 (by decide) (e.cpu.reg 1) (by simp [depth])
  erw [← mem4] at fr4
  have ld4 := Frame.loaded h v (s := s4) fr4
  have store4 := (reg4 10#5).trans store2
  have node4 := (reg4 11#5).trans node2
  have slot4 := (reg4 12#5).trans slot2
  have out4 := (reg4 13#5).trans out2
  have op4 := operand v he.slotFit (by decide) he.slotAligned h.slot (fun _ w => Or.inr (Or.inr w))
  obtain ⟨u6,hs4,b6,ag6⟩ := stepf4 u4 s4 e.base l.hi l.lo b4 ag4 win al read ld4 pc4
    (by rw [BitVec.add_zero,slot4];exact op4.1)
    (by rw [BitVec.add_zero,slot4];exact op4.2.1)
    (by rw [BitVec.add_zero,slot4];exact op4.2.2)
  obtain ⟨s6,eq4⟩ : ∃ x, x = cpuStep s4 f4 := ⟨_,rfl⟩
  rw [← eq4] at ag6
  have ev4 : mkEvent s4 f4 = ⟨e.base + addr 4,low false e,[⟨false,addr a.slot,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc4,sp4]
    change Event.mk _ _ [⟨false,s4.reg 12#5 + 0#64,8⟩] none = _
    rw [BitVec.add_zero,slot4]
  have seg4 := Segment.one (e := e) (i := f4) (s := s4) rfl rfl hs4 eq4 ag6
  rw [ev4] at seg4
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s6.reg x = s4.reg x := by
    intro x nz ne
    rw [eq4]
    exact cpuPut_reg_ne (cpuAdvance s4 2) nz ne (read64Mem s4.mem (s4.reg 12#5))
  have save6 := regKept (r := 12#5) (by decide) save4 reg6
  have val6 : s6.reg 12#5 = read64Mem s4.mem (s4.reg 12#5) := by
    rw [eq4]
    exact cpuPut_reg_eq (cpuAdvance s4 2) (r := 12#5) (by decide) (read64Mem s4.mem (s4.reg 12#5))
  have sp6 := (reg6 2#5 (by decide) (by decide)).trans sp4
  have pc6 : s6.pc = e.base + addr 6 := by
    rw [eq4]
    exact advance pc4 2
  have mem6 : s6.mem = s4.mem := by rw [eq4];rfl
  have fr6 := fr4
  erw [← mem6] at fr6
  have ld6 := Frame.loaded h v (s := s6) fr6
  have store6 := (reg6 10#5 (by decide) (by decide)).trans store4
  have node6 := (reg6 11#5 (by decide) (by decide)).trans node4
  have slot6 : s6.reg 12#5 = addr (u64At m a.slot) := by
    rw [val6,slot4]
    exact input (s := s4) v fr4 he.slotFit (by decide) (fun _ w => Or.inr (Or.inr w))
  have out6 := (reg6 13#5 (by decide) (by decide)).trans out4
  obtain ⟨u10,hs6,b10,ag10⟩ := stepf6 u6 s6 e.base l.hi l.lo b6 ag6 win al read ld6 pc6
  obtain ⟨s10,eq6⟩ : ∃ x, x = cpuStep s6 f6 := ⟨_,rfl⟩
  rw [← eq6] at ag10
  have ev6 : mkEvent s6 f6 = ⟨e.base + addr 6,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc6,sp6]
    rfl
  have seg6 := Segment.one (e := e) (i := f6) (s := s6) rfl rfl hs6 eq6 ag10
  rw [ev6] at seg6
  have reg10 : ∀ x, x ≠ 0#5 → x ≠ 14#5 → s10.reg x = s6.reg x := by
    intro x nz ne
    rw [eq6]
    exact cpuPut_reg_ne (cpuAdvance s6 4) nz ne (s6.reg 12#5 >>> (59 : Nat))
  have save10 := keep14 save6 reg10
  have val10 : s10.reg 14#5 = s6.reg 12#5 >>> (59 : Nat) := by
    rw [eq6]
    exact cpuPut_reg_eq (cpuAdvance s6 4) (r := 14#5) (by decide) (s6.reg 12#5 >>> (59 : Nat))
  have sp10 := (reg10 2#5 (by decide) (by decide)).trans sp6
  have pc10 : s10.pc = e.base + addr 10 := by
    rw [eq6]
    exact advance pc6 4
  have mem10 : s10.mem = s6.mem := by rw [eq6];rfl
  have fr10 := fr6
  erw [← mem10] at fr10
  have ld10 := Frame.loaded h v (s := s10) fr10
  have store10 := (reg10 10#5 (by decide) (by decide)).trans store6
  have node10 := (reg10 11#5 (by decide) (by decide)).trans node6
  have slot10 := (reg10 12#5 (by decide) (by decide)).trans slot6
  have out10 := (reg10 13#5 (by decide) (by decide)).trans out6
  obtain ⟨u32,hs10,b32,ag32⟩ := stepf10 u10 s10 e.base l.hi l.lo b10 ag10 win al read ld10 pc10
  obtain ⟨s32,eq10⟩ : ∃ x, x = cpuStep s10 f10 := ⟨_,rfl⟩
  rw [← eq10] at ag32
  have ev10 : mkEvent s10 f10 = ⟨e.base + addr 10,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc10,sp10]
    rfl
  have seg10 := Segment.one (e := e) (i := f10) (s := s10) rfl rfl hs10 eq10 ag32
  rw [ev10] at seg10
  have reg32 : ∀ x, s32.reg x = s10.reg x := by intro x;rw [eq10];rfl
  have save32 : Saved e s32 := fun x hx ne => (reg32 _).trans (save10 x hx ne)
  have sp32 := (reg32 2#5).trans sp10
  have pc32 : s32.pc = e.base + addr 32 := by
    rw [eq10]
    change (if s10.reg 14#5 ≠ 0 then s10.pc + 22 else (cpuAdvance s10 2).pc) = _
    have z : s10.reg 14#5 = addr (high m a) := by
      rw [val10,slot6,← highWord,ep];rfl
    rw [z,ite_eq_left (highNe test)]
    exact advance pc10 22
  have mem32 : s32.mem = s10.mem := by rw [eq10];rfl
  have fr32 := fr10
  erw [← mem32] at fr32
  have ld32 := Frame.loaded h v (s := s32) fr32
  have store32 := (reg32 10#5).trans store10
  have node32 := (reg32 11#5).trans node10
  have slot32 := (reg32 12#5).trans slot10
  have out32 := (reg32 13#5).trans out10
  obtain ⟨u34,hs32,b34,ag34⟩ := stepf32 u32 s32 e.base l.hi l.lo b32 ag32 win al read ld32 pc32
  obtain ⟨s34,eq32⟩ : ∃ x, x = cpuStep s32 f32 := ⟨_,rfl⟩
  rw [← eq32] at ag34
  have ev32 : mkEvent s32 f32 = ⟨e.base + addr 32,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc32,sp32]
    rfl
  have seg32 := Segment.one (e := e) (i := f32) (s := s32) rfl rfl hs32 eq32 ag34
  rw [ev32] at seg32
  have reg34 : ∀ x, x ≠ 0#5 → x ≠ 10#5 → s34.reg x = s32.reg x := by
    intro x nz ne
    rw [eq32]
    exact cpuPut_reg_ne (cpuAdvance s32 2) nz ne (4#64)
  have save34 := regKept (r := 10#5) (by decide) save32 reg34
  have val34 : s34.reg 10#5 = 4#64 := by
    rw [eq32]
    exact cpuPut_reg_eq (cpuAdvance s32 2) (r := 10#5) (by decide) (4#64)
  have sp34 := (reg34 2#5 (by decide) (by decide)).trans sp32
  have pc34 : s34.pc = e.base + addr 34 := by
    rw [eq32]
    exact advance pc32 2
  have mem34 : s34.mem = s32.mem := by rw [eq32];rfl
  have fr34 := fr32
  erw [← mem34] at fr34
  have ld34 := Frame.loaded h v (s := s34) fr34
  have store34 := val34
  have node34 := (reg34 11#5 (by decide) (by decide)).trans node32
  have slot34 := (reg34 12#5 (by decide) (by decide)).trans slot32
  have out34 := (reg34 13#5 (by decide) (by decide)).trans out32
  refine ⟨u34,s34,b34,ag34,pc34,sp34,save34,val34,fr34,?_⟩
  intro z f ys tail
  exact seg0 (seg2 (seg4 (seg6 (seg10 (seg32 (tail))))))

set_option maxHeartbeats 3200000 in
theorem begintrue (h : Layout true e a l) (v : Valid true e m a) (he : Entry m a)
    (test : high m a = 0) :
    ∃ u s, Pre true e m a l u s := by
  have ep : a.preset = .minimal := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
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
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + (-32#64))
  have save2 := regKept (r := 2#5) (by decide) save0 reg2
  have val2 : s2.reg 2#5 = s0.reg 2#5 + (-32#64) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 2#5) (by decide) (s0.reg 2#5 + (-32#64))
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
    (by rw [sp2]; exact (cell v 16 (by decide) (by decide)).1)
    (by rw [sp2]; exact (cell v 16 (by decide) (by decide)).2.1)
  obtain ⟨s4,eq2⟩ : ∃ x, x = cpuStep s2 t2 := ⟨_,rfl⟩
  rw [← eq2] at ag4
  have ev2 : mkEvent s2 t2 = ⟨e.base + addr 2,low true e,[⟨true,low true e + addr 16,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc2,sp2]
    change Event.mk _ _ [⟨true,s2.reg 2#5 + 16#64,8⟩] none = _
    rw [sp2]
  have seg2 := Segment.one (e := e) (i := t2) (s := s2) rfl rfl hs2 eq2 ag4
  rw [ev2] at seg2
  have reg4 : ∀ x, s4.reg x = s2.reg x := by intro x;rw [eq2];rfl
  have save4 : Saved e s4 := fun x hx ne => (reg4 _).trans (save2 x hx ne)
  have sp4 := (reg4 2#5).trans sp2
  have pc4 : s4.pc = e.base + addr 4 := by
    rw [eq2]
    exact advance pc2 2
  have mem4 : s4.mem = store64Mem s2.mem (s2.reg 2#5 + addr 16) (s2.reg 1#5) := by
    rw [eq2];rfl
  rw [sp2,ra2] at mem4
  have fr4 := fr2.write v 16 (by decide) (e.cpu.reg 1) (by simp [depth])
  erw [← mem4] at fr4
  have ld4 := Frame.loaded h v (s := s4) fr4
  have store4 := (reg4 10#5).trans store2
  have node4 := (reg4 11#5).trans node2
  have slot4 := (reg4 12#5).trans slot2
  have out4 := (reg4 13#5).trans out2
  have op4 := operand v he.slotFit (by decide) he.slotAligned h.slot (fun _ w => Or.inr (Or.inr w))
  obtain ⟨u6,hs4,b6,ag6⟩ := stept4 u4 s4 e.base l.hi l.lo b4 ag4 win al read ld4 pc4
    (by rw [BitVec.add_zero,slot4];exact op4.1)
    (by rw [BitVec.add_zero,slot4];exact op4.2.1)
    (by rw [BitVec.add_zero,slot4];exact op4.2.2)
  obtain ⟨s6,eq4⟩ : ∃ x, x = cpuStep s4 t4 := ⟨_,rfl⟩
  rw [← eq4] at ag6
  have ev4 : mkEvent s4 t4 = ⟨e.base + addr 4,low true e,[⟨false,addr a.slot,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc4,sp4]
    change Event.mk _ _ [⟨false,s4.reg 12#5 + 0#64,8⟩] none = _
    rw [BitVec.add_zero,slot4]
  have seg4 := Segment.one (e := e) (i := t4) (s := s4) rfl rfl hs4 eq4 ag6
  rw [ev4] at seg4
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s6.reg x = s4.reg x := by
    intro x nz ne
    rw [eq4]
    exact cpuPut_reg_ne (cpuAdvance s4 2) nz ne (read64Mem s4.mem (s4.reg 12#5))
  have save6 := regKept (r := 12#5) (by decide) save4 reg6
  have val6 : s6.reg 12#5 = read64Mem s4.mem (s4.reg 12#5) := by
    rw [eq4]
    exact cpuPut_reg_eq (cpuAdvance s4 2) (r := 12#5) (by decide) (read64Mem s4.mem (s4.reg 12#5))
  have sp6 := (reg6 2#5 (by decide) (by decide)).trans sp4
  have pc6 : s6.pc = e.base + addr 6 := by
    rw [eq4]
    exact advance pc4 2
  have mem6 : s6.mem = s4.mem := by rw [eq4];rfl
  have fr6 := fr4
  erw [← mem6] at fr6
  have ld6 := Frame.loaded h v (s := s6) fr6
  have store6 := (reg6 10#5 (by decide) (by decide)).trans store4
  have node6 := (reg6 11#5 (by decide) (by decide)).trans node4
  have slot6 : s6.reg 12#5 = addr (u64At m a.slot) := by
    rw [val6,slot4]
    exact input (s := s4) v fr4 he.slotFit (by decide) (fun _ w => Or.inr (Or.inr w))
  have out6 := (reg6 13#5 (by decide) (by decide)).trans out4
  obtain ⟨u10,hs6,b10,ag10⟩ := stept6 u6 s6 e.base l.hi l.lo b6 ag6 win al read ld6 pc6
  obtain ⟨s10,eq6⟩ : ∃ x, x = cpuStep s6 t6 := ⟨_,rfl⟩
  rw [← eq6] at ag10
  have ev6 : mkEvent s6 t6 = ⟨e.base + addr 6,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc6,sp6]
    rfl
  have seg6 := Segment.one (e := e) (i := t6) (s := s6) rfl rfl hs6 eq6 ag10
  rw [ev6] at seg6
  have reg10 : ∀ x, x ≠ 0#5 → x ≠ 14#5 → s10.reg x = s6.reg x := by
    intro x nz ne
    rw [eq6]
    exact cpuPut_reg_ne (cpuAdvance s6 4) nz ne (s6.reg 12#5 >>> (61 : Nat))
  have save10 := keep14 save6 reg10
  have val10 : s10.reg 14#5 = s6.reg 12#5 >>> (61 : Nat) := by
    rw [eq6]
    exact cpuPut_reg_eq (cpuAdvance s6 4) (r := 14#5) (by decide) (s6.reg 12#5 >>> (61 : Nat))
  have sp10 := (reg10 2#5 (by decide) (by decide)).trans sp6
  have pc10 : s10.pc = e.base + addr 10 := by
    rw [eq6]
    exact advance pc6 4
  have mem10 : s10.mem = s6.mem := by rw [eq6];rfl
  have fr10 := fr6
  erw [← mem10] at fr10
  have ld10 := Frame.loaded h v (s := s10) fr10
  have store10 := (reg10 10#5 (by decide) (by decide)).trans store6
  have node10 := (reg10 11#5 (by decide) (by decide)).trans node6
  have slot10 := (reg10 12#5 (by decide) (by decide)).trans slot6
  have out10 := (reg10 13#5 (by decide) (by decide)).trans out6
  obtain ⟨u12,hs10,b12,ag12⟩ := stept10 u10 s10 e.base l.hi l.lo b10 ag10 win al read ld10 pc10
  obtain ⟨s12,eq10⟩ : ∃ x, x = cpuStep s10 t10 := ⟨_,rfl⟩
  rw [← eq10] at ag12
  have ev10 : mkEvent s10 t10 = ⟨e.base + addr 10,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc10,sp10]
    rfl
  have seg10 := Segment.one (e := e) (i := t10) (s := s10) rfl rfl hs10 eq10 ag12
  rw [ev10] at seg10
  have reg12 : ∀ x, s12.reg x = s10.reg x := by intro x;rw [eq10];rfl
  have save12 : Saved e s12 := fun x hx ne => (reg12 _).trans (save10 x hx ne)
  have sp12 := (reg12 2#5).trans sp10
  have pc12 : s12.pc = e.base + addr 12 := by
    rw [eq10]
    change (if s10.reg 14#5 ≠ 0 then s10.pc + 22 else (cpuAdvance s10 2).pc) = _
    have z : s10.reg 14#5 = addr (high m a) := by
      rw [val10,slot6,← highWord,ep];rfl
    rw [z,test,ite_eq_right (by decide)]
    exact advance pc10 2
  have mem12 : s12.mem = s10.mem := by rw [eq10];rfl
  have fr12 := fr10
  erw [← mem12] at fr12
  have ld12 := Frame.loaded h v (s := s12) fr12
  have store12 := (reg12 10#5).trans store10
  have node12 := (reg12 11#5).trans node10
  have slot12 := (reg12 12#5).trans slot10
  have out12 := (reg12 13#5).trans out10
  obtain ⟨u14,hs12,b14,ag14⟩ := stept12 u12 s12 e.base l.hi l.lo b12 ag12 win al read ld12 pc12
  obtain ⟨s14,eq12⟩ : ∃ x, x = cpuStep s12 t12 := ⟨_,rfl⟩
  rw [← eq12] at ag14
  have ev12 : mkEvent s12 t12 = ⟨e.base + addr 12,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc12,sp12]
    rfl
  have seg12 := Segment.one (e := e) (i := t12) (s := s12) rfl rfl hs12 eq12 ag14
  rw [ev12] at seg12
  have reg14 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s14.reg x = s12.reg x := by
    intro x nz ne
    rw [eq12]
    exact cpuPut_reg_ne (cpuAdvance s12 2) nz ne (s12.reg 12#5 <<< (3 : Nat))
  have save14 := regKept (r := 12#5) (by decide) save12 reg14
  have val14 : s14.reg 12#5 = s12.reg 12#5 <<< (3 : Nat) := by
    rw [eq12]
    exact cpuPut_reg_eq (cpuAdvance s12 2) (r := 12#5) (by decide) (s12.reg 12#5 <<< (3 : Nat))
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
  have slot14 : s14.reg 12#5 = addr (scaled m a) := by rw [val14,slot12,← scaleWord,ep];rfl
  have out14 := (reg14 13#5 (by decide) (by decide)).trans out12
  obtain ⟨u16,hs14,b16,ag16⟩ := stept14 u14 s14 e.base l.hi l.lo b14 ag14 win al read ld14 pc14
    (by rw [sp14]; exact (cell v 0 (by decide) (by decide)).1)
    (by rw [sp14]; exact (cell v 0 (by decide) (by decide)).2.1)
  obtain ⟨s16,eq14⟩ : ∃ x, x = cpuStep s14 t14 := ⟨_,rfl⟩
  rw [← eq14] at ag16
  have ev14 : mkEvent s14 t14 = ⟨e.base + addr 14,low true e,[⟨true,low true e + addr 0,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc14,sp14]
    change Event.mk _ _ [⟨true,s14.reg 2#5 + 0#64,8⟩] none = _
    rw [sp14]
  have seg14 := Segment.one (e := e) (i := t14) (s := s14) rfl rfl hs14 eq14 ag16
  rw [ev14] at seg14
  have reg16 : ∀ x, s16.reg x = s14.reg x := by intro x;rw [eq14];rfl
  have save16 : Saved e s16 := fun x hx ne => (reg16 _).trans (save14 x hx ne)
  have sp16 := (reg16 2#5).trans sp14
  have pc16 : s16.pc = e.base + addr 16 := by
    rw [eq14]
    exact advance pc14 2
  have mem16 : s16.mem = store64Mem s14.mem (s14.reg 2#5 + addr 0) (s14.reg 12#5) := by
    rw [eq14];rfl
  rw [sp14,slot14] at mem16
  have fr16 := fr14.write v 0 (by decide) (addr (scaled m a)) (by simp [depth])
  erw [← mem16] at fr16
  have ld16 := Frame.loaded h v (s := s16) fr16
  have store16 := (reg16 10#5).trans store14
  have node16 := (reg16 11#5).trans node14
  have slot16 := (reg16 12#5).trans slot14
  have out16 := (reg16 13#5).trans out14
  obtain ⟨u18,hs16,b18,ag18⟩ := stept16 u16 s16 e.base l.hi l.lo b16 ag16 win al read ld16 pc16
  obtain ⟨s18,eq16⟩ : ∃ x, x = cpuStep s16 t16 := ⟨_,rfl⟩
  rw [← eq16] at ag18
  have ev16 : mkEvent s16 t16 = ⟨e.base + addr 16,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc16,sp16]
    rfl
  have seg16 := Segment.one (e := e) (i := t16) (s := s16) rfl rfl hs16 eq16 ag18
  rw [ev16] at seg16
  have reg18 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s18.reg x = s16.reg x := by
    intro x nz ne
    rw [eq16]
    exact cpuPut_reg_ne (cpuAdvance s16 2) nz ne (s16.reg 2#5)
  have save18 := regKept (r := 12#5) (by decide) save16 reg18
  have val18 : s18.reg 12#5 = s16.reg 2#5 := by
    rw [eq16]
    exact cpuPut_reg_eq (cpuAdvance s16 2) (r := 12#5) (by decide) (s16.reg 2#5)
  have sp18 := (reg18 2#5 (by decide) (by decide)).trans sp16
  have pc18 : s18.pc = e.base + addr 18 := by
    rw [eq16]
    exact advance pc16 2
  have mem18 : s18.mem = s16.mem := by rw [eq16];rfl
  have fr18 := fr16
  erw [← mem18] at fr18
  have ld18 := Frame.loaded h v (s := s18) fr18
  have store18 := (reg18 10#5 (by decide) (by decide)).trans store16
  have node18 := (reg18 11#5 (by decide) (by decide)).trans node16
  have slot18 : s18.reg 12#5 = addr (tmp true e) := by
    rw [val18,sp16,tmp,address];simp [addr]
  have out18 := (reg18 13#5 (by decide) (by decide)).trans out16
  obtain ⟨u22,hs18,b22,ag22⟩ := auipctrue u18 s18 e.base l.hi l.lo b18 ag18 win al read ld18 pc18
  obtain ⟨s22,eq18⟩ : ∃ x, x = cpuStep s18 (iAuipc l.hi) := ⟨_,rfl⟩
  rw [← eq18] at ag22
  have ev18 : mkEvent s18 (iAuipc l.hi) = ⟨e.base + addr 18,low true e,[],none⟩ := by
    unfold mkEvent
    rw [pc18,sp18]
    rfl
  have seg18 := Segment.one (e := e) (i := (iAuipc l.hi)) (s := s18) rfl rfl hs18 eq18 ag22
  rw [ev18] at seg18
  have reg22 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s22.reg x = s18.reg x := by
    intro x nz ne
    rw [eq18]
    exact cpuPut_reg_ne (cpuAdvance s18 4) nz ne (s18.pc + (l.hi +++ 0#12).signExtend 64)
  have save22 := regKept (r := 1#5) (by decide) save18 reg22
  have val22 : s22.reg 1#5 = s18.pc + (l.hi +++ 0#12).signExtend 64 := by
    rw [eq18]
    exact cpuPut_reg_eq (cpuAdvance s18 4) (r := 1#5) (by decide) (s18.pc + (l.hi +++ 0#12).signExtend 64)
  have sp22 := (reg22 2#5 (by decide) (by decide)).trans sp18
  have pc22 : s22.pc = e.base + addr 22 := by
    rw [eq18]
    exact advance pc18 4
  have mem22 : s22.mem = s18.mem := by rw [eq18];rfl
  have fr22 := fr18
  erw [← mem22] at fr22
  have ld22 := Frame.loaded h v (s := s22) fr22
  have store22 := (reg22 10#5 (by decide) (by decide)).trans store18
  have node22 := (reg22 11#5 (by decide) (by decide)).trans node18
  have slot22 := (reg22 12#5 (by decide) (by decide)).trans slot18
  have out22 := (reg22 13#5 (by decide) (by decide)).trans out18
  have link : s22.reg 1#5 + l.lo.signExtend 64 = l.callee := by
    rw [val22,pc18,_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.signExtend_auipc_shift]
    exact h.reachable
  have even : (s22.reg 1#5 + l.lo.signExtend 64).toNat % 2 = 0 := by
    rw [link];have := h.leaf.aligned;omega
  obtain ⟨u26,hs22,b26,ag26⟩ := jalrtrue u22 s22 e.base l.hi l.lo b22 ag22 win al read ld22 pc22 even
  obtain ⟨s26,eq22⟩ : ∃ x, x = cpuStep s22 (iJalr l.lo) := ⟨_,rfl⟩
  rw [← eq22] at ag26
  have ev22 : mkEvent s22 (iJalr l.lo) = ⟨e.base + addr 22,low true e,[],some l.callee⟩ := by
    unfold mkEvent
    rw [pc22,sp22]
    change Event.mk _ _ [] (some (Sail.BitVec.update (s22.reg 1#5 + l.lo.signExtend 64) 0 0#1)) = _
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.sail_update_even _ even,link]
  have reg26 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s26.reg x = s22.reg x := by
    intro x nz ne
    rw [eq22]
    exact cpuPut_reg_ne s22 nz ne ((cpuAdvance s22 4).pc)
  have save26 := regKept (r := 1#5) (by decide) save22 reg26
  have val26 : s26.reg 1#5 = (cpuAdvance s22 4).pc := by
    rw [eq22]
    exact cpuPut_reg_eq s22 (r := 1#5) (by decide) ((cpuAdvance s22 4).pc)
  have sp26 := (reg26 2#5 (by decide) (by decide)).trans sp22
  have mem26 : s26.mem = s22.mem := by rw [eq22];rfl
  have fr26 := fr22
  erw [← mem26] at fr26
  have store26 := (reg26 10#5 (by decide) (by decide)).trans store22
  have node26 := (reg26 11#5 (by decide) (by decide)).trans node22
  have slot26 := (reg26 12#5 (by decide) (by decide)).trans slot22
  have out26 := (reg26 13#5 (by decide) (by decide)).trans out22
  refine ⟨u26,s26,b26,ag26,?_,sp26,save26,?_,store26,node26,slot26,out26,fr26,?_⟩
  · rw [eq22]
    change Sail.BitVec.update (s22.reg 1#5 + l.lo.signExtend 64) 0 0#1 = _
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.sail_update_even _ even,link]
  · exact val26.trans (advance pc22 4)
  · intro w t z f es ys leaf tail
    have call := Walk.call (i := iJalr l.lo) (s := s22) rfl hs22 eq22 ag26 leaf tail
    rw [ev22] at call
    exact seg0 (seg2 (seg4 (seg6 (seg10 (seg12 (seg14 (seg16 (seg18 (call)))))))))

set_option maxHeartbeats 3200000 in
theorem beginfalse (h : Layout false e a l) (v : Valid false e m a) (he : Entry m a)
    (test : high m a = 0) :
    ∃ u s, Pre false e m a l u s := by
  have ep : a.preset = .mainnet := by
    have eq := h.chosen
    cases pe : a.preset <;> simp [pe] at eq ⊢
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
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + (-32#64))
  have save2 := regKept (r := 2#5) (by decide) save0 reg2
  have val2 : s2.reg 2#5 = s0.reg 2#5 + (-32#64) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 2#5) (by decide) (s0.reg 2#5 + (-32#64))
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
    (by rw [sp2]; exact (cell v 16 (by decide) (by decide)).1)
    (by rw [sp2]; exact (cell v 16 (by decide) (by decide)).2.1)
  obtain ⟨s4,eq2⟩ : ∃ x, x = cpuStep s2 f2 := ⟨_,rfl⟩
  rw [← eq2] at ag4
  have ev2 : mkEvent s2 f2 = ⟨e.base + addr 2,low false e,[⟨true,low false e + addr 16,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc2,sp2]
    change Event.mk _ _ [⟨true,s2.reg 2#5 + 16#64,8⟩] none = _
    rw [sp2]
  have seg2 := Segment.one (e := e) (i := f2) (s := s2) rfl rfl hs2 eq2 ag4
  rw [ev2] at seg2
  have reg4 : ∀ x, s4.reg x = s2.reg x := by intro x;rw [eq2];rfl
  have save4 : Saved e s4 := fun x hx ne => (reg4 _).trans (save2 x hx ne)
  have sp4 := (reg4 2#5).trans sp2
  have pc4 : s4.pc = e.base + addr 4 := by
    rw [eq2]
    exact advance pc2 2
  have mem4 : s4.mem = store64Mem s2.mem (s2.reg 2#5 + addr 16) (s2.reg 1#5) := by
    rw [eq2];rfl
  rw [sp2,ra2] at mem4
  have fr4 := fr2.write v 16 (by decide) (e.cpu.reg 1) (by simp [depth])
  erw [← mem4] at fr4
  have ld4 := Frame.loaded h v (s := s4) fr4
  have store4 := (reg4 10#5).trans store2
  have node4 := (reg4 11#5).trans node2
  have slot4 := (reg4 12#5).trans slot2
  have out4 := (reg4 13#5).trans out2
  have op4 := operand v he.slotFit (by decide) he.slotAligned h.slot (fun _ w => Or.inr (Or.inr w))
  obtain ⟨u6,hs4,b6,ag6⟩ := stepf4 u4 s4 e.base l.hi l.lo b4 ag4 win al read ld4 pc4
    (by rw [BitVec.add_zero,slot4];exact op4.1)
    (by rw [BitVec.add_zero,slot4];exact op4.2.1)
    (by rw [BitVec.add_zero,slot4];exact op4.2.2)
  obtain ⟨s6,eq4⟩ : ∃ x, x = cpuStep s4 f4 := ⟨_,rfl⟩
  rw [← eq4] at ag6
  have ev4 : mkEvent s4 f4 = ⟨e.base + addr 4,low false e,[⟨false,addr a.slot,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc4,sp4]
    change Event.mk _ _ [⟨false,s4.reg 12#5 + 0#64,8⟩] none = _
    rw [BitVec.add_zero,slot4]
  have seg4 := Segment.one (e := e) (i := f4) (s := s4) rfl rfl hs4 eq4 ag6
  rw [ev4] at seg4
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s6.reg x = s4.reg x := by
    intro x nz ne
    rw [eq4]
    exact cpuPut_reg_ne (cpuAdvance s4 2) nz ne (read64Mem s4.mem (s4.reg 12#5))
  have save6 := regKept (r := 12#5) (by decide) save4 reg6
  have val6 : s6.reg 12#5 = read64Mem s4.mem (s4.reg 12#5) := by
    rw [eq4]
    exact cpuPut_reg_eq (cpuAdvance s4 2) (r := 12#5) (by decide) (read64Mem s4.mem (s4.reg 12#5))
  have sp6 := (reg6 2#5 (by decide) (by decide)).trans sp4
  have pc6 : s6.pc = e.base + addr 6 := by
    rw [eq4]
    exact advance pc4 2
  have mem6 : s6.mem = s4.mem := by rw [eq4];rfl
  have fr6 := fr4
  erw [← mem6] at fr6
  have ld6 := Frame.loaded h v (s := s6) fr6
  have store6 := (reg6 10#5 (by decide) (by decide)).trans store4
  have node6 := (reg6 11#5 (by decide) (by decide)).trans node4
  have slot6 : s6.reg 12#5 = addr (u64At m a.slot) := by
    rw [val6,slot4]
    exact input (s := s4) v fr4 he.slotFit (by decide) (fun _ w => Or.inr (Or.inr w))
  have out6 := (reg6 13#5 (by decide) (by decide)).trans out4
  obtain ⟨u10,hs6,b10,ag10⟩ := stepf6 u6 s6 e.base l.hi l.lo b6 ag6 win al read ld6 pc6
  obtain ⟨s10,eq6⟩ : ∃ x, x = cpuStep s6 f6 := ⟨_,rfl⟩
  rw [← eq6] at ag10
  have ev6 : mkEvent s6 f6 = ⟨e.base + addr 6,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc6,sp6]
    rfl
  have seg6 := Segment.one (e := e) (i := f6) (s := s6) rfl rfl hs6 eq6 ag10
  rw [ev6] at seg6
  have reg10 : ∀ x, x ≠ 0#5 → x ≠ 14#5 → s10.reg x = s6.reg x := by
    intro x nz ne
    rw [eq6]
    exact cpuPut_reg_ne (cpuAdvance s6 4) nz ne (s6.reg 12#5 >>> (59 : Nat))
  have save10 := keep14 save6 reg10
  have val10 : s10.reg 14#5 = s6.reg 12#5 >>> (59 : Nat) := by
    rw [eq6]
    exact cpuPut_reg_eq (cpuAdvance s6 4) (r := 14#5) (by decide) (s6.reg 12#5 >>> (59 : Nat))
  have sp10 := (reg10 2#5 (by decide) (by decide)).trans sp6
  have pc10 : s10.pc = e.base + addr 10 := by
    rw [eq6]
    exact advance pc6 4
  have mem10 : s10.mem = s6.mem := by rw [eq6];rfl
  have fr10 := fr6
  erw [← mem10] at fr10
  have ld10 := Frame.loaded h v (s := s10) fr10
  have store10 := (reg10 10#5 (by decide) (by decide)).trans store6
  have node10 := (reg10 11#5 (by decide) (by decide)).trans node6
  have slot10 := (reg10 12#5 (by decide) (by decide)).trans slot6
  have out10 := (reg10 13#5 (by decide) (by decide)).trans out6
  obtain ⟨u12,hs10,b12,ag12⟩ := stepf10 u10 s10 e.base l.hi l.lo b10 ag10 win al read ld10 pc10
  obtain ⟨s12,eq10⟩ : ∃ x, x = cpuStep s10 f10 := ⟨_,rfl⟩
  rw [← eq10] at ag12
  have ev10 : mkEvent s10 f10 = ⟨e.base + addr 10,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc10,sp10]
    rfl
  have seg10 := Segment.one (e := e) (i := f10) (s := s10) rfl rfl hs10 eq10 ag12
  rw [ev10] at seg10
  have reg12 : ∀ x, s12.reg x = s10.reg x := by intro x;rw [eq10];rfl
  have save12 : Saved e s12 := fun x hx ne => (reg12 _).trans (save10 x hx ne)
  have sp12 := (reg12 2#5).trans sp10
  have pc12 : s12.pc = e.base + addr 12 := by
    rw [eq10]
    change (if s10.reg 14#5 ≠ 0 then s10.pc + 22 else (cpuAdvance s10 2).pc) = _
    have z : s10.reg 14#5 = addr (high m a) := by
      rw [val10,slot6,← highWord,ep];rfl
    rw [z,test,ite_eq_right (by decide)]
    exact advance pc10 2
  have mem12 : s12.mem = s10.mem := by rw [eq10];rfl
  have fr12 := fr10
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
  have reg14 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s14.reg x = s12.reg x := by
    intro x nz ne
    rw [eq12]
    exact cpuPut_reg_ne (cpuAdvance s12 2) nz ne (s12.reg 12#5 <<< (5 : Nat))
  have save14 := regKept (r := 12#5) (by decide) save12 reg14
  have val14 : s14.reg 12#5 = s12.reg 12#5 <<< (5 : Nat) := by
    rw [eq12]
    exact cpuPut_reg_eq (cpuAdvance s12 2) (r := 12#5) (by decide) (s12.reg 12#5 <<< (5 : Nat))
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
  have slot14 : s14.reg 12#5 = addr (scaled m a) := by rw [val14,slot12,← scaleWord,ep];rfl
  have out14 := (reg14 13#5 (by decide) (by decide)).trans out12
  obtain ⟨u16,hs14,b16,ag16⟩ := stepf14 u14 s14 e.base l.hi l.lo b14 ag14 win al read ld14 pc14
    (by rw [sp14]; exact (cell v 0 (by decide) (by decide)).1)
    (by rw [sp14]; exact (cell v 0 (by decide) (by decide)).2.1)
  obtain ⟨s16,eq14⟩ : ∃ x, x = cpuStep s14 f14 := ⟨_,rfl⟩
  rw [← eq14] at ag16
  have ev14 : mkEvent s14 f14 = ⟨e.base + addr 14,low false e,[⟨true,low false e + addr 0,8⟩],none⟩ := by
    unfold mkEvent
    rw [pc14,sp14]
    change Event.mk _ _ [⟨true,s14.reg 2#5 + 0#64,8⟩] none = _
    rw [sp14]
  have seg14 := Segment.one (e := e) (i := f14) (s := s14) rfl rfl hs14 eq14 ag16
  rw [ev14] at seg14
  have reg16 : ∀ x, s16.reg x = s14.reg x := by intro x;rw [eq14];rfl
  have save16 : Saved e s16 := fun x hx ne => (reg16 _).trans (save14 x hx ne)
  have sp16 := (reg16 2#5).trans sp14
  have pc16 : s16.pc = e.base + addr 16 := by
    rw [eq14]
    exact advance pc14 2
  have mem16 : s16.mem = store64Mem s14.mem (s14.reg 2#5 + addr 0) (s14.reg 12#5) := by
    rw [eq14];rfl
  rw [sp14,slot14] at mem16
  have fr16 := fr14.write v 0 (by decide) (addr (scaled m a)) (by simp [depth])
  erw [← mem16] at fr16
  have ld16 := Frame.loaded h v (s := s16) fr16
  have store16 := (reg16 10#5).trans store14
  have node16 := (reg16 11#5).trans node14
  have slot16 := (reg16 12#5).trans slot14
  have out16 := (reg16 13#5).trans out14
  obtain ⟨u18,hs16,b18,ag18⟩ := stepf16 u16 s16 e.base l.hi l.lo b16 ag16 win al read ld16 pc16
  obtain ⟨s18,eq16⟩ : ∃ x, x = cpuStep s16 f16 := ⟨_,rfl⟩
  rw [← eq16] at ag18
  have ev16 : mkEvent s16 f16 = ⟨e.base + addr 16,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc16,sp16]
    rfl
  have seg16 := Segment.one (e := e) (i := f16) (s := s16) rfl rfl hs16 eq16 ag18
  rw [ev16] at seg16
  have reg18 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s18.reg x = s16.reg x := by
    intro x nz ne
    rw [eq16]
    exact cpuPut_reg_ne (cpuAdvance s16 2) nz ne (s16.reg 2#5)
  have save18 := regKept (r := 12#5) (by decide) save16 reg18
  have val18 : s18.reg 12#5 = s16.reg 2#5 := by
    rw [eq16]
    exact cpuPut_reg_eq (cpuAdvance s16 2) (r := 12#5) (by decide) (s16.reg 2#5)
  have sp18 := (reg18 2#5 (by decide) (by decide)).trans sp16
  have pc18 : s18.pc = e.base + addr 18 := by
    rw [eq16]
    exact advance pc16 2
  have mem18 : s18.mem = s16.mem := by rw [eq16];rfl
  have fr18 := fr16
  erw [← mem18] at fr18
  have ld18 := Frame.loaded h v (s := s18) fr18
  have store18 := (reg18 10#5 (by decide) (by decide)).trans store16
  have node18 := (reg18 11#5 (by decide) (by decide)).trans node16
  have slot18 : s18.reg 12#5 = addr (tmp false e) := by
    rw [val18,sp16,tmp,address];simp [addr]
  have out18 := (reg18 13#5 (by decide) (by decide)).trans out16
  obtain ⟨u22,hs18,b22,ag22⟩ := auipcfalse u18 s18 e.base l.hi l.lo b18 ag18 win al read ld18 pc18
  obtain ⟨s22,eq18⟩ : ∃ x, x = cpuStep s18 (iAuipc l.hi) := ⟨_,rfl⟩
  rw [← eq18] at ag22
  have ev18 : mkEvent s18 (iAuipc l.hi) = ⟨e.base + addr 18,low false e,[],none⟩ := by
    unfold mkEvent
    rw [pc18,sp18]
    rfl
  have seg18 := Segment.one (e := e) (i := (iAuipc l.hi)) (s := s18) rfl rfl hs18 eq18 ag22
  rw [ev18] at seg18
  have reg22 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s22.reg x = s18.reg x := by
    intro x nz ne
    rw [eq18]
    exact cpuPut_reg_ne (cpuAdvance s18 4) nz ne (s18.pc + (l.hi +++ 0#12).signExtend 64)
  have save22 := regKept (r := 1#5) (by decide) save18 reg22
  have val22 : s22.reg 1#5 = s18.pc + (l.hi +++ 0#12).signExtend 64 := by
    rw [eq18]
    exact cpuPut_reg_eq (cpuAdvance s18 4) (r := 1#5) (by decide) (s18.pc + (l.hi +++ 0#12).signExtend 64)
  have sp22 := (reg22 2#5 (by decide) (by decide)).trans sp18
  have pc22 : s22.pc = e.base + addr 22 := by
    rw [eq18]
    exact advance pc18 4
  have mem22 : s22.mem = s18.mem := by rw [eq18];rfl
  have fr22 := fr18
  erw [← mem22] at fr22
  have ld22 := Frame.loaded h v (s := s22) fr22
  have store22 := (reg22 10#5 (by decide) (by decide)).trans store18
  have node22 := (reg22 11#5 (by decide) (by decide)).trans node18
  have slot22 := (reg22 12#5 (by decide) (by decide)).trans slot18
  have out22 := (reg22 13#5 (by decide) (by decide)).trans out18
  have link : s22.reg 1#5 + l.lo.signExtend 64 = l.callee := by
    rw [val22,pc18,_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.signExtend_auipc_shift]
    exact h.reachable
  have even : (s22.reg 1#5 + l.lo.signExtend 64).toNat % 2 = 0 := by
    rw [link];have := h.leaf.aligned;omega
  obtain ⟨u26,hs22,b26,ag26⟩ := jalrfalse u22 s22 e.base l.hi l.lo b22 ag22 win al read ld22 pc22 even
  obtain ⟨s26,eq22⟩ : ∃ x, x = cpuStep s22 (iJalr l.lo) := ⟨_,rfl⟩
  rw [← eq22] at ag26
  have ev22 : mkEvent s22 (iJalr l.lo) = ⟨e.base + addr 22,low false e,[],some l.callee⟩ := by
    unfold mkEvent
    rw [pc22,sp22]
    change Event.mk _ _ [] (some (Sail.BitVec.update (s22.reg 1#5 + l.lo.signExtend 64) 0 0#1)) = _
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.sail_update_even _ even,link]
  have reg26 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s26.reg x = s22.reg x := by
    intro x nz ne
    rw [eq22]
    exact cpuPut_reg_ne s22 nz ne ((cpuAdvance s22 4).pc)
  have save26 := regKept (r := 1#5) (by decide) save22 reg26
  have val26 : s26.reg 1#5 = (cpuAdvance s22 4).pc := by
    rw [eq22]
    exact cpuPut_reg_eq s22 (r := 1#5) (by decide) ((cpuAdvance s22 4).pc)
  have sp26 := (reg26 2#5 (by decide) (by decide)).trans sp22
  have mem26 : s26.mem = s22.mem := by rw [eq22];rfl
  have fr26 := fr22
  erw [← mem26] at fr26
  have store26 := (reg26 10#5 (by decide) (by decide)).trans store22
  have node26 := (reg26 11#5 (by decide) (by decide)).trans node22
  have slot26 := (reg26 12#5 (by decide) (by decide)).trans slot22
  have out26 := (reg26 13#5 (by decide) (by decide)).trans out22
  refine ⟨u26,s26,b26,ag26,?_,sp26,save26,?_,store26,node26,slot26,out26,fr26,?_⟩
  · rw [eq22]
    change Sail.BitVec.update (s22.reg 1#5 + l.lo.signExtend 64) 0 0#1 = _
    rw [_root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.sail_update_even _ even,link]
  · exact val26.trans (advance pc22 4)
  · intro w t z f es ys leaf tail
    have call := Walk.call (i := iJalr l.lo) (s := s22) rfl hs22 eq22 ag26 leaf tail
    rw [ev22] at call
    exact seg0 (seg2 (seg4 (seg6 (seg10 (seg12 (seg14 (seg16 (seg18 (call)))))))))

end Lantern.Proofs.RISCV64.CheckpointBlock

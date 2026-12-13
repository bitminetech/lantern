import LanternProofs.RISCV64.lantern_node_size.Write

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

structure Completed (e : Env) (es : List Event) (code : Addr) (memory : Lantern.Reference.Memory) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu es
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  status : final.cpu.reg 10 = code
  memoryEq : final.cpu.mem = memory

private theorem preservedAvoids :
    ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
      let x := BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val]
      x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 28 ∧ x ≠ 10 := by decide

theorem complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {o : Nat} (c : Cursor e.canRead e.base o) (es : List Event) (p : Prefix e c es)
    (hret : o = 536 ∨ o = 540) {code : Addr} {memory : Lantern.Reference.Memory}
    (hs : c.s.reg 10 = code) (hm : c.s.mem = memory) :
    Nonempty (Completed e (es ++ [atOffset e a o]) code memory) := by
  have hwide : isRVC (half o) = true := by rcases hret with rfl | rfl <;> decide
  have hdec : Dec16 c.m o returnInst := by
    rcases hret with rfl | rfl
    · exact decode536 _ c.board
    · exact decode540 _ c.board
  have hal : (c.s.reg 1).toNat % 2 = 0 := p.regs.ra.symm ▸ ha.2.raEven
  obtain ⟨mf, hr, _, ag, hsys⟩ := retireReturn c.m c.s c.agree c.board hal
  have hstep := step16 c.agree c.board c.placed o (by omega) (by omega) c.pc (by omega)
    returnInst hwide hdec hr
  let final : Final := ⟨mf, cpuStep c.s returnInst⟩
  have hev : (⟨c.s.pc, c.s.reg 2, accesses c.s returnInst, none⟩ : Event) = atOffset e a o := by
    rw [c.pc, p.regs.sp]
    rcases hret with rfl | rfl <;> rfl
  refine ⟨⟨final, ?_, ?_, hs, hm⟩⟩
  · rw [← hev]
    exact p.walk (.last rfl hstep rfl ag)
  · refine ⟨⟨?_, ?_⟩, p.sys.trans hsys⟩
    · change c.s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
      rw [evenMask _ hal]
      exact p.regs.ra
    · intro r hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨h5, h6, h7, h28, h10⟩ := preservedAvoids ⟨k, hk⟩
      exact p.regs _ h5 h6 h7 h28 h10

theorem failAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {es : List Event} (q : Point e 538 es) :
    Nonempty (Completed e (es ++ [atOffset e a 538, atOffset e a 540]) 4 e.cpu.mem) := by
  let c := q.cursor
  have p := q.walked
  have hm := q.memory
  obtain ⟨t⟩ := transition16 c (cLi 10 4) (o' := 540) (by decide) (by decide) (by decide) (by decide)
    (decode538 _ c.board) (retireStatus c.m c.s c.agree c.board 4 (by decide))
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c.placed)
  have p' := p.advance (a := a) t rfl rfl (p.regs.put 2 10 4 (by decide))
  have done := complete e m a ha t.next _ p' (Or.inr rfl) (code := 4)
    (by rw [t.cpu]; exact putSelf _ _ _ _ (by decide))
    (by rw [t.cpu, cpuStep, cpuPut_mem, cpuAdvance_mem, hm])
  simpa only [List.append_assoc, List.singleton_append] using done

theorem succeedAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) {es : List Event} (q : Point e 530 es)
    (total : Nat) (hvalue : q.cursor.s.reg 5 = addr total) :
    Nonempty (Completed e (es ++ [atOffset e a 530, atOffset e a 534, atOffset e a 536]) 0
      (store64Mem e.cpu.mem (addr a.size) (addr total))) := by
  obtain ⟨hm, hv⟩ := ha
  let c530 := q.cursor
  have p530 := q.walked
  have mem530 := q.memory
  have hfSize : Fits a.size 8 := he.2.2.2.1
  have hOut530 : c530.s.reg 11 = addr a.size := p530.regs.output.trans (hv.argRegs 1 (by simp [argsList]))
  have winSize := ramOfBytes a.size hfSize (fun q h => hm.dataRAM _ (hv.writePerm _ h).1)
  have halSize : (addr a.size).toNat % 8 = 0 := by
    rw [addr_exact (by unfold Fits at hfSize; omega)]
    exact he.2.2.1
  have hstored : Placed e.canRead e.base
      (store64Mem e.cpu.mem (addr a.size) (addr total)) := by
    have img : Placed e.canRead e.base e.cpu.mem := mem530 ▸ c530.placed
    apply keepImage img
    · rwa [addr_exact (by unfold Fits at hfSize; omega)]
    · intro q hq
      rw [addr_exact (by unfold Fits at hfSize; omega)] at hq
      simpa only [image, hm.size] using hv.dataApart q hq
  have step530 : cpuStep c530.s storeSize = { cpuAdvance c530.s 4 with
      mem := store64Mem e.cpu.mem (addr a.size) (addr total) } := by
    change { cpuAdvance c530.s 4 with
      mem := store64Mem c530.s.mem (c530.s.reg 11 + 0#64) (c530.s.reg 5) } = _
    rw [BitVec.add_zero, mem530, hOut530, hvalue]
  obtain ⟨t530⟩ := transition32 c530 storeSize (o' := 534)
    (by decide) (by decide) (by decide) (decode530 _ c530.board)
    (retireStore c530.m c530.s c530.agree c530.board (hOut530.symm ▸ winSize) (hOut530.symm ▸ halSize))
    (by rw [step530]; exact advanceAt c530.pc 4) (by rw [step530]; exact hstored)
  let c534 := t530.next
  have ev530 : accesses c530.s storeSize = (atOffset e a 530).accesses := by
    change [DataAccess.mk true (c530.s.reg 11 + 0#64) 8] = _
    rw [BitVec.add_zero, hOut530] <;> rfl
  have p534 := p530.advance t530 rfl ev530 (by rw [step530]; exact p530.regs)
  obtain ⟨t534⟩ := transition16 c534 (cLi 10 0) (o' := 536)
    (by decide) (by decide) (by decide) (by decide) (decode534 _ c534.board)
    (retireStatus c534.m c534.s c534.agree c534.board 0 (by decide))
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c534.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c534.placed)
  have p536 := p534.advance (a := a) t534 rfl rfl (p534.regs.put 2 10 0 (by decide))
  have done := complete e m a ⟨hm, hv⟩ t534.next _ p536 (Or.inl rfl) (code := 0)
    (by rw [t534.cpu]; exact putSelf _ _ _ _ (by decide))
    (by rw [t534.cpu, cpuStep, cpuPut_mem, cpuAdvance_mem, t530.cpu, step530])
  simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using done

end Lantern.Proofs.RISCV64.lantern_node_size

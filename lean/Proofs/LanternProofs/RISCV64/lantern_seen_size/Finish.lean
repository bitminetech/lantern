import LanternProofs.RISCV64.lantern_seen_size.Phases

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def beforeBits (m : Lantern.Reference.Memory) (a : Args) :=
  indexedOffsets (roomKeys m a) ++ constantOffsets

def headerOffsets : List Nat := [108, 112]
def rootPrefixOffsets : List Nat := [116, 120, 124]
def rootSumOffsets : List Nat := [128, 130, 134]
def rootFinishOffsets : List Nat := [138]
def successOffsets : List Nat := [140, 144, 146]

def checkedOffsets (m : Lantern.Reference.Memory) (a : Args) : Exit → List Nat
  | .tooManyKeys => setupOffsets
  | .bitsProduct => beforeBits m a ++ bitsOffsets.take 3
  | .bitsSum => beforeBits m a ++ bitsOffsets.take 6
  | .blocksProduct => beforeBits m a ++ bitsOffsets ++ blocksOffsets.take 3
  | .blocksSum => beforeBits m a ++ bitsOffsets ++ blocksOffsets.take 6
  | .headersSum => beforeBits m a ++ bitsOffsets ++ blocksOffsets ++ headerOffsets
  | .rootsProduct => beforeBits m a ++ bitsOffsets ++ blocksOffsets ++ headerOffsets ++ rootPrefixOffsets
  | .rootsSum => beforeBits m a ++ bitsOffsets ++ blocksOffsets ++ headerOffsets ++ rootPrefixOffsets ++ rootSumOffsets
  | .success => beforeBits m a ++ bitsOffsets ++ blocksOffsets ++ headerOffsets ++ rootPrefixOffsets ++
      rootSumOffsets ++ rootFinishOffsets

def offsets (m : Lantern.Reference.Memory) (a : Args) : List Nat :=
  let exit := outcome true m a
  checkedOffsets m a exit ++ if exit = .success then successOffsets else [148, 150]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e a (offsets m a))
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  status : final.cpu.reg 10 = if outcome true m a = .success then 0 else 4
  memory : final.cpu.mem = if outcome true m a = .success then
    store64Mem e.cpu.mem (addr a.size) (addr (exact m a))
    else e.cpu.mem

private theorem preservedAvoids :
    ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
      let x := BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val]
      x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 28 ∧ x ≠ 29 ∧ x ≠ 30 ∧ x ≠ 31 ∧ x ≠ 10 := by decide

theorem complete (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {o : Nat} (c : Cursor e.canRead e.base o) (es : List Event) (p : Prefix e c es)
    (hret : o = 146 ∨ o = 150)
    (htrace : events e a (offsets m a) = es ++ [atOffset e a o])
    (hs : c.s.reg 10 = if outcome true m a = .success then 0 else 4)
    (hm : c.s.mem = if outcome true m a = .success then
      store64Mem e.cpu.mem (addr a.size) (addr (exact m a))
      else e.cpu.mem) : Nonempty (Replay e m a) := by
  have hwide : isRVC (half o) = true := by rcases hret with rfl | rfl <;> decide
  have hdec : Dec16 c.m o returnInst := by
    rcases hret with rfl | rfl
    · exact decode146 _ c.board
    · exact decode150 _ c.board
  have hal : (c.s.reg 1).toNat % 2 = 0 := p.regs.ra.symm ▸ ha.2.raEven
  obtain ⟨mf, hr, _, ag, hsys⟩ := retireReturn c.m c.s c.agree c.board hal
  have hstep := step16 c.agree c.board c.placed o (by omega) (by omega) c.pc (by omega)
    returnInst hwide hdec hr
  let final : Final := ⟨mf, cpuStep c.s returnInst⟩
  have hev : (⟨c.s.pc, c.s.reg 2, accesses c.s returnInst, none⟩ : Event) = atOffset e a o := by
    rw [c.pc, p.regs.sp]
    rcases hret with rfl | rfl <;> rfl
  refine ⟨⟨final, ?_, ?_, hs, hm⟩⟩
  · rw [htrace, ← hev]
    exact p.walk (.last rfl hstep rfl ag)
  · refine ⟨⟨?_, ?_⟩, p.sys.trans hsys⟩
    · change c.s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
      rw [evenMask _ hal]
      exact p.regs.ra
    · intro r hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨h5, h6, h7, h28, h29, h30, h31, h10⟩ := preservedAvoids ⟨k, hk⟩
      exact p.regs _ h5 h6 h7 h28 h29 h30 h31 h10

theorem failAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {es : List Event} (q : Point e 148 es)
    (htrace : events e a (offsets m a) = es ++ [atOffset e a 148, atOffset e a 150])
    (hexit : outcome true m a ≠ .success) : Nonempty (Replay e m a) := by
  let c := q.cursor
  have p := q.walked
  have hm := q.memory
  obtain ⟨t⟩ := transition16 c (cLi 10 4) (o' := 150) (by decide) (by decide) (by decide) (by decide)
    (decode148 _ c.board) (retireStatus c.m c.s c.agree c.board 4 (by decide))
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c.placed)
  have p' := p.advance (a := a) t rfl rfl (p.regs.put 2 10 4 (by decide))
  apply complete e m a ha t.next _ p' (Or.inr rfl)
  · simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using htrace
  · rw [ite_eq_right hexit, t.cpu]
    exact putSelf _ _ _ _ (by decide)
  · rw [ite_eq_right hexit, t.cpu, cpuStep, cpuPut_mem, cpuAdvance_mem, hm]

theorem succeedAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) {es : List Event} (q : Point e 140 es)
    (htrace : events e a (offsets m a) = es ++ [atOffset e a 140, atOffset e a 144, atOffset e a 146])
    (hx : outcome true m a = .success) (hvalue : q.cursor.s.reg 30 = addr (exact m a)) :
    Nonempty (Replay e m a) := by
  obtain ⟨hm, hv⟩ := ha
  let c140 := q.cursor
  have p140 := q.walked
  have mem140 := q.memory
  have hfSize := he.2.2.2.1
  have hOut140 : c140.s.reg 11 = addr a.size := p140.regs.output.trans (hv.argRegs 1 (by simp [argsList]))
  have winSize := ramOfBytes a.size hfSize (fun q h => hm.dataRAM _ (hv.writePerm _ h).1)
  have halSize : (addr a.size).toNat % 8 = 0 := by
    rw [addr_exact (by unfold Fits at hfSize; omega)]
    exact he.2.2.1
  have hstored : Placed e.canRead e.base
      (store64Mem e.cpu.mem (addr a.size) (addr (exact m a))) := by
    have img : Placed e.canRead e.base e.cpu.mem := mem140 ▸ c140.placed
    apply keepImage img
    · rwa [addr_exact (by unfold Fits at hfSize; omega)]
    · intro q hq
      rw [addr_exact (by unfold Fits at hfSize; omega)] at hq
      simpa only [image, hm.size] using hv.dataApart q hq
  have step140 : cpuStep c140.s storeSize = { cpuAdvance c140.s 4 with
      mem := store64Mem e.cpu.mem (addr a.size) (addr (exact m a)) } := by
    change { cpuAdvance c140.s 4 with
      mem := store64Mem c140.s.mem (c140.s.reg 11 + 0#64) (c140.s.reg 30) } = _
    rw [BitVec.add_zero, mem140, hOut140, hvalue]
  obtain ⟨t140⟩ := transition32 c140 storeSize (o' := 144)
    (by decide) (by decide) (by decide) (decode140 _ c140.board)
    (retireStore c140.m c140.s c140.agree c140.board (hOut140.symm ▸ winSize) (hOut140.symm ▸ halSize))
    (by rw [step140]; exact advanceAt c140.pc 4) (by rw [step140]; exact hstored)
  let c144 := t140.next
  have ev140 : accesses c140.s storeSize = (atOffset e a 140).accesses := by
    change [DataAccess.mk true (c140.s.reg 11 + 0#64) 8] = _
    rw [BitVec.add_zero, hOut140] <;> rfl
  have p144 := p140.advance t140 rfl ev140 (by rw [step140]; exact p140.regs)
  obtain ⟨t144⟩ := transition16 c144 (cLi 10 0) (o' := 146)
    (by decide) (by decide) (by decide) (by decide) (decode144 _ c144.board)
    (retireStatus c144.m c144.s c144.agree c144.board 0 (by decide))
    (by simp only [cpuStep, cpuPut_pc]; exact advanceAt c144.pc 2)
    (by simpa only [cpuStep, cpuPut_mem, cpuAdvance_mem] using c144.placed)
  have p146 := p144.advance (a := a) t144 rfl rfl (p144.regs.put 2 10 0 (by decide))
  apply complete e m a ⟨hm, hv⟩ t144.next _ p146 (Or.inl rfl)
  · simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using htrace
  · rw [ite_eq_left hx, t144.cpu]
    exact putSelf _ _ _ _ (by decide)
  · rw [ite_eq_left hx, t144.cpu, cpuStep, cpuPut_mem, cpuAdvance_mem, t140.cpu, step140]

end Lantern.Proofs.RISCV64.lantern_seen_size

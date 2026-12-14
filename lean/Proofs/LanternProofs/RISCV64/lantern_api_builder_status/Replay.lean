import LanternProofs.RISCV64.lantern_api_builder_status.Symbolic

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_api_builder_status

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private theorem wordFits {b len off : Nat} (h : Fits b len) (past : off + 8 ≤ len) : Fits (b + off) 8 := by
  unfold Fits at *
  omega

private theorem dataPermissions {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {b len off : Nat} (hw : Fits b len) (hpart : off + 8 ≤ len)
    (allowed : ∀ p, Within b len p → e.canRead p 1 = true) :
    RAMWindow (addr (b + off)) 8 ∧ canReadSpan e.canRead (addr (b + off)) 8 = true := by
  have perm (j : Nat) (hj : j < 8) := allowed _ (addr_within_sub hw hpart hj)
  have h0 := ha.1.dataRAM _ (perm 0 (by decide))
  have h7 := ha.1.dataRAM _ (perm 7 (by decide))
  have hroom := wordFits hw hpart
  have htop : (addr (b + off) + addr 7).toNat = (addr (b + off)).toNat + 7 := by
    unfold Fits at hroom
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : b + off < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 7 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  change RAMWindow (addr (b + off) + 0#64) 1 at h0
  rw [BitVec.add_zero] at h0
  refine ⟨⟨h0.1, ?_⟩, bytePermissions perm⟩
  have upper := h7.2
  change (addr (b + off) + addr 7).toNat + 1 ≤ 0x100000000 at upper
  rw [htop] at upper
  omega

private theorem alignedWord {b len off : Nat} (fit : Fits b len) (part : off + 8 ≤ len)
    (baseAligned : b % 8 = 0) (offAligned : off % 8 = 0) : (addr (b + off)).toNat % 8 = 0 := by
  have h := wordFits fit part
  unfold Fits at h
  have hlt : b + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.add_mod, baseAligned, offAligned]

private theorem imageStore {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (v : Addr) :
    Placed e.canRead e.base (store64Mem e.cpu.mem (addr a.out) v) := by
  have old : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ ha.2.placed
  refine ⟨old.window, old.aligned, ?_, old.mapped⟩
  intro j hj
  rw [store64Mem_outside _ _ _ he.outFits _ ?_, old.loaded j hj]
  intro h
  apply ha.2.dataApart _ h
  unfold image Within
  rw [pcNat old hj, ha.1.size]
  omega

private theorem placedAt {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i : Fin 12) :
    Placed e.canRead e.base (snap e i.val).mem := by
  by_cases hi : i.val ≤ 9
  · rw [priorMemory e i.val hi]
    exact ha.1.placed ▸ ha.2.placed
  · rw [afterMemory e m a he ha i.val (by omega) (by have := i.isLt; omega)]
    exact imageStore he ha _

private theorem retireAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (i : Fin 12) (sail : SailMachine) (agree : StateAgrees e.canRead sail (snap e i.val))
    (board : ScalarBoard sail) : Retired e.canRead sail (snap e i.val) instrs[i.val]! := by
  obtain ⟨i, hi⟩ := i
  change StateAgrees e.canRead sail (snap e i) at agree
  have hb (off : Nat) (ho : off + 8 ≤ builderBytes) :
      RAMWindow (addr (a.builder + off)) 8 ∧ canReadSpan e.canRead (addr (a.builder + off)) 8 = true :=
    dataPermissions ha he.builderFits ho (fun p hp => ha.2.readPerm p (Or.inl hp))
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 9 ∨ i = 11 ∨ (3 ≤ i ∧ (i ≤ 8 ∨ i = 10)) := by omega
  rcases split with rfl | rfl | rfl | rfl | rfl | ⟨low, high⟩
  · have eq : (snap e 0).reg 10 + (88#12).signExtend 64 = addr (a.builder + withdrawableOffset) := by
      change e.cpu.reg 10 + 88#64 = _
      rw [builderArg ha]
      exact (BitVec.ofNat_add a.builder _).symm
    have align := alignedWord he.builderFits (off := 88) (by decide) he.builderAligned (by decide)
    obtain ⟨win, perm⟩ := hb 88 (by decide)
    exact retireLoad sail _ agree board 10 5 88 (eq.symm ▸ win) (eq.symm ▸ align) (eq.symm ▸ perm)
  · have eq : (snap e 1).reg 10 + (80#12).signExtend 64 = addr (a.builder + depositOffset) := by
      change e.cpu.reg 10 + 80#64 = _
      rw [builderArg ha]
      exact (BitVec.ofNat_add a.builder _).symm
    have align := alignedWord he.builderFits (off := 80) (by decide) he.builderAligned (by decide)
    obtain ⟨win, perm⟩ := hb 80 (by decide)
    exact retireLoad sail _ agree board 10 6 80 (eq.symm ▸ win) (eq.symm ▸ align) (eq.symm ▸ perm)
  · have eq : (snap e 2).reg 11 + (0#12).signExtend 64 = addr (a.epoch + 0) := by
      change e.cpu.reg 11 + 0#64 = _
      rw [BitVec.add_zero, Nat.add_zero, epochArg ha]
    have align := alignedWord he.epochFits (off := 0) (by decide) he.epochAligned (by decide)
    obtain ⟨win, perm⟩ := dataPermissions ha he.epochFits (off := 0) (by decide)
      (fun p hp => ha.2.readPerm p (Or.inr hp))
    exact retireLoad sail _ agree board 11 7 0 (eq.symm ▸ win) (eq.symm ▸ align) (eq.symm ▸ perm)
  · have eq : (snap e 9).reg 12 = addr (a.out + 0) := by
      rw [snapReg (i := 9) (by decide) 12 (by decide) (by decide) (by decide) (by decide), Nat.add_zero, outArg ha]
    have align := alignedWord he.outFits (off := 0) (by decide) he.outAligned (by decide)
    obtain ⟨win, _⟩ := dataPermissions ha he.outFits (off := 0) (by decide)
      (fun p hp => (ha.2.writePerm p hp).1)
    exact retirePublish sail _ agree board (eq.symm ▸ win) (eq.symm ▸ align)
  · have even : ((snap e 11).reg 1).toNat % 2 = 0 := by
      rw [snapRA e 11 (by decide)]
      exact ha.2.raEven
    exact retireReturn sail _ agree board even
  · exact retireALU sail _ agree board i low high

private theorem shapeReturn (i : Nat) (hi : i < 11) : isRetIns instrs[i]! = false := by
  rcases snapCases (by omega : i ≤ 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | omega

private theorem walkRemaining (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) (n count : Nat) (finish : n + count = 11)
    (sail : SailMachine) (agree : StateAgrees e.canRead sail (snap e n))
    (board : ScalarBoard sail) :
    ∃ final,
      SailWalk e.canRead sail (snap e n) final (snap e 12) ((List.range' n (count + 1)).map (atIndex e a)) ∧
      SystemRegistersAgree sail final := by
  induction count generalizing n sail with
  | zero =>
    have hn : n = 11 := by omega
    subst n
    obtain ⟨after, hret, _, ha', hs⟩ := retireAt e m a he ha ⟨11, by decide⟩ sail agree board
    have step := stepAt agree board (placedAt he ha ⟨11, by decide⟩) ⟨11, by decide⟩
      (snapPC ha (by decide)) hret
    have last := GenericSailWalk.last (instRet := isRetIns) (dataAccessesAt := accesses)
      (cpuStep := cpuStep) (show isRetIns instrs[11]! = true from rfl) step
      (show snap e 12 = cpuStep (snap e 11) instrs[11]! from rfl) ha'
    have trace := congrArg (fun event => SailWalk e.canRead sail (snap e 11) after (snap e 12) [event])
      (dataTrace ha 11 (by decide))
    exact ⟨after, trace.mp last, hs⟩
  | succ count ih =>
    let i : Fin 12 := ⟨n, by omega⟩
    obtain ⟨next, hret, hb', ha', hs⟩ := retireAt e m a he ha i sail agree board
    have step := stepAt agree board (placedAt he ha i) i (snapPC ha (by omega)) hret
    have rest : n + 1 + count = 11 := by omega
    obtain ⟨final, ht, hf⟩ := ih (n + 1) rest next ha' hb'
    have thisStep := GenericSailWalk.step (shapeReturn n (by omega)) step
      (show snap e (n + 1) = cpuStep (snap e n) instrs[n]! from rfl) ha' ht
    have trace := congrArg (fun event => SailWalk e.canRead sail (snap e n) final (snap e 12)
      (event :: (List.range' (n + 1) (count + 1)).map (atIndex e a))) (dataTrace ha n (by omega))
    refine ⟨final, ?_, hs.trans hf⟩
    rw [List.range'_succ, List.map_cons]
    exact trace.mp thisStep

structure Completed (e : Env) (m : Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e a)
  stackBeforeReturn : (snap e 11).reg 2 = e.cpu.reg 2
  linkBeforeReturn : (snap e 11).reg 1 = e.cpu.reg 1
  after : final.cpu.mem = store64Mem e.cpu.mem (addr a.out) (addr (output m a))
  status : final.cpu.reg 10 = 0
  abi : machine.returned e final

theorem execute (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Completed e m a) := by
  have agree : StateAgrees e.canRead e.sail e.cpu := ha.1.view ▸ ha.2.view
  have board : ScalarBoard e.sail := ha.1.board ▸ ha.2.board
  obtain ⟨s, path, hsys⟩ := walkRemaining e m a he ha 0 11 (by decide) e.sail agree board
  refine ⟨⟨⟨s, snap e 12⟩, ?_, snapSP e 11 (by decide), snapRA e 11 (by decide), afterMemory e m a he ha 12 (by decide) (by decide),
    callStatus e, ⟨⟨returnPC ha, keepsGPR e⟩, hsys⟩⟩⟩
  exact path

end Lantern.Proofs.RISCV64.lantern_api_builder_status

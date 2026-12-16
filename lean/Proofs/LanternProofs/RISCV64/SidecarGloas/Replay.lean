import LanternProofs.RISCV64.NodeStreamList.Replay
import LanternProofs.RISCV64.lantern_node_size.Retire
import LanternProofs.RISCV64.SidecarGloas.Branches

noncomputable section

namespace Lantern.Proofs.RISCV64.SidecarGloas

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses retireBne retireBltu retireAdd alu)


def events (e : Env) (a : Args) (path : Route) :=
  let no := [quiet e 46,quiet e 48]
  let last := readLog e 32 (a.sidecar+40) :: quiet e 36 ::
    (if path = .valid then quiet e 40 :: finishLog e a 42 else no)
  let check := readLog e 24 (a.source+208) :: quiet e 28 :: (if path = .mismatch then no else last)
  let start := readLog e 16 (a.sidecar+24) :: quiet e 20 :: (if path = .empty then no else check)
  ⟨pcAt e 0,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :: readLog e 4 (a.sidecar+8) ::
    quiet e 8 :: quiet e 12 :: (if path = .indexHigh then no else start)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := events e a (route m a)

theorem clear {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (n : Nat) (log : List Event)
    (next : ∀ u s, Ready e a 4 u s → s.reg 11 = e.cpu.reg 11 → Runs e m a u s n log) :
    Runs e m a e.sail e.cpu n (⟨pcAt e 0,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :: log) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have outOk : a.out < 2^64 := by have := he.outFit; unfold Fits at this; omega
  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have outL : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
  let s1 := { cpuAdvance s0 4 with mem := store64Mem s0.mem (addr a.out) 0 }
  have align : (s0.reg 12).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAlign
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite m0 s0 ag0 bd0 0 (outL.symm ▸ ha.2.2.2.2) align
  have step0 := step32 ag0 bd0 code 0 (by decide) (by decide) pc0
    (publish 0) (by cases a.preset <;> decide) (decode0 a.preset m0 bd0) rt0
  have ptr : s0.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep s0 (publish 0) = s1 := by
    change { cpuAdvance s0 4 with mem := store64Mem s0.mem (s0.reg 12 + (0#12).signExtend 64) (s0.reg 0) } = _
    rw [ptr];rfl
  change StateAgrees e.canRead m1 (cpuStep s0 (publish 0)) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4
  have obs0 : (⟨s0.pc, s0.reg 2, accesses s0 (publish 0), none⟩ : Event) =
      ⟨pcAt e 0,e.cpu.reg 2,[⟨true,addr a.out,8⟩],none⟩ :=
    Event.mk.injEq .. |>.mpr ⟨pc0,rfl,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  obtain ⟨f,wk,abi,sys',rest⟩ := next m1 s1 ⟨pc1,rfl,fun _ _ _ _ _ => rfl,ag1,bd1⟩ rfl
  exact ⟨f,toNext (e := e) step0 ag1 cpu0 rfl obs0 wk,abi,sys0.trans sys',rest⟩

theorem sameVal (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using this
  · intro h;rw [h]

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : contract.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬contract.writable m a q → final.cpu.mem q = m q
theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (entry : contract.entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail

  obtain ⟨hf,he⟩ := entry
  have side : sideBytes a = 48 := by simp [sideBytes,hf]
  have src : sourceBytes a = 216 := by simp [sourceBytes,hf]
  have cb : cells m a < 2^64 := by have := he.cellsBound;omega
  suffices Runs e m a m0 s0 (ref m a).toNat (footprint e m a) by
    obtain ⟨f,w,ret,sys,status,val,frame⟩ := this
    exact ⟨⟨f,w,⟨ret,sys⟩,⟨status,val⟩,frame⟩⟩
  have peer {i u s} (h : Ready e a i u s) : s.reg 10 = addr a.sidecar := by
    exact (h.saved 10 (by decide) (by decide) (by decide) (by decide)).trans (ha.2.1.argRegs 0 (by simp [argsList]))

  have mem {i u s p n} (H : Ready e a i u s) (dis : Apart a.out 8 p n) (q) (hq : Within p n q) :
      s.mem q = m q := by
    have apart : ¬Within a.out 8 q := by unfold Apart at dis;unfold Within at *;omega
    rw [H.mem,store64Mem_outside _ _ _ he.outFit _ apart,h.memory]
  rw [result_gloas he hf,footprint,events]
  refine clear ha he _ _ ?_
  intro u4 s4 H4 src4
  refine putStep he ha H4 (readAt 5 10 8) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode4 a.preset _ H4.board) rfl 5 (by decide) (addr (index m a)) [⟨false,addr (a.sidecar+8),8⟩] ?_ _ _ ?_
  · have room := ha.2.2.1
    rw [← side] at room
    simpa only [index,hf,reduceCtorEq,ite_false] using!
      loadField ha H4.agree H4.board 10 a.sidecar _ (peer H4) (mem H4 he.sideApart)
        he.sideFit he.sideAlign room (fun _ h => Or.inl h) 5 8 (by omega) (by decide)
  intro u8 s8 H8 val8 keep8

  refine putStep he ha H8 (addi 6 0 128) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode8 a.preset _ H8.board) rfl 6 (by decide) (addr 128) [] ?_ _ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireAddi u8 s8 H8.agree H8.board 6 0 128
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u12 s12 H12 val12 keep12
  refine branchGe he ha H12 5 6 34 46 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode12 a.preset _ H12.board) rfl _ _ ?_
  intro u16 s16 H16 keep16

  have bound : index m a < 2^64 := GetBlobParameters.u64At_lt _ _
  have ge : (s12.reg 6).toNat ≤ (s12.reg 5).toNat ↔ ¬index m a < 128 := by
    rw [keep12 5 (by decide),val8,val12,Nat.not_lt]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by decide : 128 < 2^64)]
  simp only [ge] at H16
  by_cases c0 : ¬index m a < 128
  · rw [ite_eq_left c0] at H16
    have way : route m a = .indexHigh := by unfold route; rw [ite_eq_right c0]
    rw [way];exact reject ha he H16
  rw [ite_eq_right c0] at H16
  have c0 := Decidable.of_not_not c0
  have miss0 : route m a ≠ .indexHigh := by unfold route; rw [ite_eq_left c0];repeat' first | split | decide
  rw [ite_eq_right miss0]
  refine putStep he ha H16 (readAt 5 10 24) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode16 a.preset _ H16.board) rfl 5 (by decide) (addr (cells m a)) [⟨false,addr (a.sidecar+24),8⟩] ?_ _ _ ?_
  · have room := ha.2.2.1
    rw [← side] at room
    simpa only [cells,hf,reduceCtorEq,ite_false] using!
      loadField ha H16.agree H16.board 10 a.sidecar _ (peer H16) (mem H16 he.sideApart)
        he.sideFit he.sideAlign room (fun _ h => Or.inl h) 5 24 (by omega) (by decide)
  intro u20 s20 H20 val20 keep20
  refine branchEq he ha H20 5 0 26 46 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode20 a.preset _ H20.board) rfl _ _ ?_
  intro u24 s24 H24 keep24

  simp only [val20,show s20.reg 0 = addr 0 from rfl,sameVal _ _ cb (by decide : 0 < 2^64)] at H24
  by_cases c1 : cells m a = 0
  · rw [ite_eq_left c1] at H24
    have way : route m a = .empty := by unfold route; rw [ite_eq_left c0, ite_eq_left c1]
    rw [way];exact reject ha he H24
  rw [ite_eq_right c1] at H24
  have miss1 : route m a ≠ .empty := by unfold route; rw [ite_eq_left c0, ite_eq_right c1];repeat' first | split | decide
  rw [ite_eq_right miss1]

  have arg24 : s24.reg 11 = addr a.source := by
    rw [keep24,keep20 _ (by decide),keep16,keep12 _ (by decide),keep8 _ (by decide),src4]
    exact h.argRegs 1 (by simp [argsList])
  refine putStep he ha H24 (readAt 6 11 208) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode24 a.preset _ H24.board) rfl 6 (by decide) (addr (commits m a)) [⟨false,addr (a.source+208),8⟩] ?_ _ _ ?_
  · have room := ha.2.2.2.1
    rw [← src] at room
    simpa only [commits,hf,reduceCtorEq,ite_false] using!
      loadField ha H24.agree H24.board 11 a.source _ arg24 (mem H24 he.sourceApart)
        he.sourceFit he.sourceAlign room (fun _ h => Or.inr h) 6 208 (by omega) (by decide)
  intro u28 s28 H28 val28 keep28
  have left28 : s28.reg 5 = addr (cells m a) := by rw [keep28 _ (by decide),keep24,val20]
  refine branchNe he ha H28 5 6 18 46 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode28 a.preset _ H28.board) rfl _ _ ?_
  intro u32 s32 H32 keep32
  simp only [left28,val28,ne_eq,sameVal _ (commits m a) cb (by have := he.commitsBound;omega)] at H32
  by_cases c2 : ¬cells m a = commits m a
  · rw [ite_eq_left c2] at H32
    have way : route m a = .mismatch := by unfold route; rw [ite_eq_left c0, ite_eq_right c1, ite_eq_right c2]
    rw [way];exact reject ha he H32
  rw [ite_eq_right c2] at H32
  have c2 := Decidable.of_not_not c2
  have miss2 : route m a ≠ .mismatch := by unfold route; rw [ite_eq_left c0, ite_eq_right c1, ite_eq_left c2];repeat' first | split | decide
  rw [ite_eq_right miss2]
  refine putStep he ha H32 (readAt 6 10 40) (by decide) (by decide) (by cases a.preset <;> decide)
    (decode32 a.preset _ H32.board) rfl 6 (by decide) (addr (proofs m a)) [⟨false,addr (a.sidecar+40),8⟩] ?_ _ _ ?_
  · have room := ha.2.2.1
    rw [← side] at room
    simpa only [proofs,hf,reduceCtorEq,ite_false] using!
      loadField ha H32.agree H32.board 10 a.sidecar _ (peer H32) (mem H32 he.sideApart)
        he.sideFit he.sideAlign room (fun _ h => Or.inl h) 6 40 (by omega) (by decide)
  intro u36 s36 H36 val36 keep36
  have left36 : s36.reg 5 = addr (cells m a) := by rw [keep36 _ (by decide),keep32,left28]
  refine branchNe he ha H36 5 6 10 46 (by decide) (by decide) (by decide)
    (by cases a.preset <;> decide) (decode36 a.preset _ H36.board) rfl _ _ ?_
  intro u40 s40 H40 keep40
  simp only [left36,val36,ne_eq,sameVal _ (proofs m a) cb (by have := he.proofsBound;omega)] at H40
  by_cases c3 : ¬cells m a = proofs m a
  · rw [ite_eq_left c3] at H40
    have way : route m a = .badProofs := by unfold route; rw [ite_eq_left c0, ite_eq_right c1, ite_eq_left c2, ite_eq_right c3]
    rw [way];exact reject ha he H40
  rw [ite_eq_right c3] at H40
  have c3 := Decidable.of_not_not c3
  have way : route m a = .valid := by unfold route; rw [ite_eq_left c0, ite_eq_right c1, ite_eq_left c2, ite_eq_left c3]
  rw [way];exact yes ha he H40

end Lantern.Proofs.RISCV64.SidecarGloas

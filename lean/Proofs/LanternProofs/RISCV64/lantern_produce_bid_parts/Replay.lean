import LanternProofs.ProduceBidPartsStores
import LanternProofs.RISCV64.lantern_produce_bid_parts.Offsets

namespace Lantern.Proofs.RISCV64.lantern_produce_bid_parts

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceBidParts Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.ProduceBidParts

def pathTrace (e : Env) (_ : Lantern.Reference.Memory) (a : Args) := offsetsTrace e a

theorem prepare (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At a.preset e n t 13 ∧
      get t 28 = addr (word0 ref a) ∧
      get t 7 = addr (word1 ref a) ∧
      get t 31 = addr (word2 ref a) ∧
      get t 30 = addr (word3 ref a) ∧
      get t 5 = addr (word4 ref a) ∧
      get t 29 = addr (word5 ref a) ∧
      get t 6 = addr (word6 ref a) ∧
      Fragment e e.sail e.cpu n t (pathTrace e ref a) := doOffsets he ha

open Lantern.Proofs.ProduceBidParts

private structure Post (a : Args) (e : Env) (m : SailMachine) (s : CPU) (i : Nat) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  sys : SystemRegistersAgree e.sail m
  placed : Placed a.preset e.canRead e.base s.mem
  keptReg : ∀ r, kept r → s.reg r = e.cpu.reg r
  pc : s.pc = pcAt e i

def written (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, get e.cpu 2, [⟨true, addr p, 8⟩], none⟩

private theorem saveWord (he : Entry ref a) (ha : admitted e ref a) {i : Fin 22}
    (pos : Post a e b s i.val) (src : Reg) (d : Nat) (imm : BitVec 12)
    (op : atIns a.preset i.val = store src imm) (eq : imm.signExtend 64 = addr d)
    (le : d + 8 ≤ 56) (al : d % 8 = 0) (value : Nat) (lt : value < 2^64)
    (val : get s src = addr value) :
    ∃ n t, Post a e n t (i.val+1) ∧ t.reg = s.reg ∧ Store s.mem t.mem (a.out+d) value ∧
      Fragment e b s n t [written e i.val (a.out+d)] := by
  have fit := outFit he le
  have pointer : s.reg 11 = addr a.out :=
    (pos.keptReg 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList,RlpHeader.argsList]))
  have loc : s.reg 11 + imm.signExtend 64 = addr (a.out+d) := by
    rw [eq,pointer];exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 11 + imm.signExtend 64) 8 := by
    rw [eq,pointer];exact ha.2.2.2.offset le
  have hal : (s.reg 11 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [loc];exact alignedWord _ _ fit he.outAligned al
  have retired : Retired e.canRead b s 4 (atIns a.preset i.val) := by
    rw [op];exact retire_store_8 b s pos.agrees pos.board 4 src 11 imm win hal
  obtain ⟨n,run,board,ag,sys⟩ := retired
  have step := stepAtState (i := i) pos.agrees pos.board pos.placed pos.pc run
  let t := {cpuAdvance s 4 with mem := store64Mem s.mem (addr (a.out+d)) (addr value)}
  have sem : cpuStep s (atIns a.preset i.val) = t := by
    rw [op]
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 11 + imm.signExtend 64) (get s src)} = _
    rw [loc,val]
  rw [sem] at ag
  have st : Store s.mem t.mem (a.out+d) value :=
    ⟨⟨lt,(u64At_store64Mem _ _ _ fit).trans (Nat.mod_eq_of_lt lt)⟩,store64Mem_outside _ _ _ fit⟩
  have placed : Placed a.preset e.canRead e.base t.mem := by
    refine ⟨pos.placed.window,pos.placed.aligned,?_,pos.placed.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      unfold image Within
      rw [pcNat pos.placed hj,ha.1.size];omega
    exact (st.outside _ (fun hw => ha.2.1.dataApart _ (inOut le _ hw) hi)).trans (pos.placed.loaded j hj)
  refine ⟨n,t,⟨board,ag,pos.sys.trans sys,placed,pos.keptReg,increment pos.pc⟩,rfl,st,?_⟩
  have ev : (⟨s.pc,s.reg 2,accesses s (atIns a.preset i.val),none⟩ : Event) = written e i.val (a.out+d) := by
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc,pos.keptReg _ (by decide),?_,rfl⟩
    rw [op];change [DataAccess.mk true (s.reg 11 + imm.signExtend 64) 8] = _
    rw [loc]
  intro f out tail walk
  rw [← ev]
  exact .step (by rw [op];rfl) step sem.symm ag walk

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathTrace e m a ++ [written e 13 (a.out+0),written e 14 (a.out+8),written e 15 (a.out+16),written e 16 (a.out+24),written e 17 (a.out+32),written e 18 (a.out+40),written e 19 (a.out+48),
    quietEvent e 20,quietEvent e 21]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : machine.returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨b13,s13,pos,ep0,ep1,ep2,ep3,ep4,ep5,ep6,pre⟩ := prepare he ha
  have p13 : Post a e b13 s13 13 :=
    ⟨pos.core.board,pos.core.agrees,pos.core.sys,pos.core.placed,pos.core.keptReg,pos.pc⟩
  obtain ⟨l0,l1,l2,l3,l4,l5,l6⟩ := bounds he
  obtain ⟨board0,st0,step0,k0,x0,w0⟩ := saveWord he ha (i := ⟨13,by decide⟩) p13 28 0 0 rfl rfl (by decide) (by decide) _ l0 ep0
  obtain ⟨board1,st1,step1,k1,x1,w1⟩ := saveWord he ha (i := ⟨14,by decide⟩) step0 7 8 8 rfl rfl (by decide) (by decide) _ l1 (by unfold get; rw [k0]; exact ep1)
  obtain ⟨board2,st2,step2,k2,x2,w2⟩ := saveWord he ha (i := ⟨15,by decide⟩) step1 31 16 16 rfl rfl (by decide) (by decide) _ l2 (by unfold get; rw [k1,k0]; exact ep2)
  obtain ⟨board3,st3,step3,k3,x3,w3⟩ := saveWord he ha (i := ⟨16,by decide⟩) step2 30 24 24 rfl rfl (by decide) (by decide) _ l3 (by unfold get; rw [k2,k1,k0]; exact ep3)
  obtain ⟨board4,st4,step4,k4,x4,w4⟩ := saveWord he ha (i := ⟨17,by decide⟩) step3 5 32 32 rfl rfl (by decide) (by decide) _ l4 (by unfold get; rw [k3,k2,k1,k0]; exact ep4)
  obtain ⟨board5,st5,step5,k5,x5,w5⟩ := saveWord he ha (i := ⟨18,by decide⟩) step4 29 40 40 rfl rfl (by decide) (by decide) _ l5 (by unfold get; rw [k4,k3,k2,k1,k0]; exact ep5)
  obtain ⟨b20,s20,p20,_,x6,w6⟩ := saveWord he ha (i := ⟨19,by decide⟩) step5 6 48 48 rfl rfl (by decide) (by decide) _ l6 (by unfold get; rw [k5,k4,k3,k2,k1,k0]; exact ep6)
  have ok := publishAll he (fun q _ => (pos.core.imageMemory q).trans (ha.2.1.memory q)) x0 x1 x2 x3 x4 x5 x6
  have storeWalk := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6)
  obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
    retireAddi b20 s20 p20.agrees p20.board 10 0 0
  let before := aluCpu s20 10 0
  have statusCPU : cpuStep s20 (atIns a.preset 20) = before := rfl
  have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
  have statusWalk := stepAtState (i := ⟨20, by decide⟩) p20.agrees p20.board p20.placed p20.pc beforeRetire
  have p21 : before.pc = pcAt e 21 := by
    change (cpuPut (cpuAdvance s20 4) 10 0).pc = _
    rw [cpuPut_pc]
    exact increment p20.pc
  have nextPlaced : Placed a.preset e.canRead e.base before.mem := by
    simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p20.placed
  have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
    have different : r ≠ 10 := by
      intro h
      subst r
      exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
    exact (getAluOther s20 r 10 0 different).trans (p20.keptReg r (Or.inr (Or.inr (Or.inl hr))))
  have link : before.reg 1 = e.cpu.reg 1 :=
    (getAluOther s20 1 10 0 (by decide)).trans (p20.keptReg 1 (by decide))
  have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
  obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
    retireReturn beforeSail before nextAgree beforeBoard aligned
  have lastWalk := stepAtState (i := ⟨21, by decide⟩) nextAgree beforeBoard nextPlaced p21 lastRetire
  let final : Final := ⟨lastSail, cpuStep before returnInst⟩

  have ev20 : (⟨s20.pc,s20.reg 2,accesses s20 (atIns a.preset 20),none⟩ : Event) =
      quietEvent e 20 := Event.mk.injEq .. |>.mpr ⟨p20.pc,p20.keptReg _ (by decide),rfl,rfl⟩
  have ev21 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
      quietEvent e 21 := Event.mk.injEq .. |>.mpr ⟨p21,kept 2 (by decide),rfl,rfl⟩
  have last : SailWalk e.canRead b20 s20 final.sail final.cpu [quietEvent e 20,quietEvent e 21] := by
    rw [← ev20,← ev21]
    exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
  have status : final.cpu.reg 10 = 0 := getAluSame s20 10 0 (by decide)
  have mem : final.cpu.mem = s20.mem := by
    change (cpuPut (cpuAdvance s20 4) 10 0).mem = _
    rw [cpuPut_mem,cpuAdvance_mem]
  refine ⟨⟨final,pre _ _ _ (storeWalk _ _ _ last),?_,by rw [status,mem];exact ok.1,mem.symm ▸ ok.2⟩⟩
  refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
      have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
        intro n hn
        simp [lp64dPreservedRegs] at hn
        omega
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p20.sys.trans (statusSys.trans lastSys)⟩
  change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
  rw [lantern_db_size.evenMask _ aligned, link]
end Lantern.Proofs.RISCV64.lantern_produce_bid_parts

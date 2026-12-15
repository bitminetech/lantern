import LanternProofs.NodeAggregateStores
import LanternProofs.RISCV64.lantern_node_aggregate.Body

namespace Lantern.Proofs.RISCV64.lantern_node_aggregate

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeAggregate Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.NodeAggregate

private structure Post (a : Args) (e : Env) (m : SailMachine) (s : CPU) (i : Nat) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  sys : SystemRegistersAgree e.sail m
  placed : Placed a.preset e.canRead e.base s.mem
  keptReg : ∀ r, kept r → s.reg r = e.cpu.reg r
  pc : s.pc = pcAt e i

def written (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, get e.cpu 2, [⟨true, addr p, 8⟩], none⟩

private theorem saveWord (he : Entry ref a) (ha : admitted e ref a) {i : Fin 31}
    (pos : Post a e b s i.val) (src : Reg) (d : Nat) (imm : BitVec 12)
    (op : atIns a.preset i.val = store src imm) (eq : imm.signExtend 64 = addr d)
    (le : d + 8 ≤ 16) (al : d % 8 = 0) (value : Nat) (lt : value < 2^64)
    (val : get s src = addr value) :
    ∃ n t, Post a e n t (i.val+1) ∧ t.reg = s.reg ∧ Store s.mem t.mem (a.out+d) value ∧
      Fragment e b s n t [written e i.val (a.out+d)] := by
  have fit := outFit he le
  have pointer : s.reg 11 = addr a.out :=
    (pos.keptReg 11 (by decide)).trans (ha.2.1.argRegs 1 (by simp [argsList]))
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

def tailTrace (e : Env) (a : Args) (ok : Bool) :=
  if ok then [written e 25 a.out,written e 26 (a.out+8),quietEvent e 27] else [quietEvent e 29]

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e m a ++ tailTrace e a (decide (Valid m a)) ++
  [quietEvent e (if Valid m a then 28 else 30)]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : machine.returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem


private theorem accept {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (pre : Fragment e e.sail e.cpu b s (prefixTrace e m a)) (same : s.mem = m)
    (he : Entry m a) (valid : Valid m a) (pos : At a.preset e b s 25) (v0 : get s 6 = addr (position m a)) (v1 : get s 5 = addr (length m a)) : Nonempty (Completed e m a) := by
    have init : Framed m a s.mem := fun q _ => congrFun same q
    have p25 : Post a e b s 25 :=
      ⟨pos.core.board,pos.core.agrees,pos.core.sys,pos.core.placed,pos.core.keptReg,pos.pc⟩
    obtain ⟨h0,h1,_⟩ := bounds he valid
    obtain ⟨b26,s26,p26,k25,x0,w25⟩ := saveWord he ha (i := ⟨25,by decide⟩) p25
      6 0 0 rfl rfl (by decide) (by decide) _ h0 v0
    obtain ⟨b27,s27,p27,_,x1,w26⟩ := saveWord he ha (i := ⟨26,by decide⟩) p26
      5 8 8 rfl rfl (by decide) (by decide) _ h1 (by unfold get;rw [k25];exact v1)
    have ok := publishAll he valid init x0 x1
    have storeWalk := fragmentAppend w25 w26
    obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
      retireAddi b27 s27 p27.agrees p27.board 10 0 0
    let before := aluCpu s27 10 0
    have statusCPU : cpuStep s27 (atIns a.preset 27) = before := rfl
    have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
    have statusWalk := stepAtState (i := ⟨27, by decide⟩) p27.agrees p27.board p27.placed p27.pc beforeRetire
    have p28 : before.pc = pcAt e 28 := by
      change (cpuPut (cpuAdvance s27 4) 10 0).pc = _
      rw [cpuPut_pc]
      exact increment p27.pc
    have nextPlaced : Placed a.preset e.canRead e.base before.mem := by
      simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p27.placed
    have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
      have different : r ≠ 10 := by
        intro h
        subst r
        exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
      exact (getAluOther s27 r 10 0 different).trans (p27.keptReg r (Or.inr (Or.inl hr)))
    have link : before.reg 1 = e.cpu.reg 1 :=
      (getAluOther s27 1 10 0 (by decide)).trans (p27.keptReg 1 (by decide))
    have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
    obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
      retireReturn beforeSail before nextAgree beforeBoard aligned
    have lastWalk := stepAtState (i := ⟨28, by decide⟩) nextAgree beforeBoard nextPlaced p28 lastRetire
    let final : Final := ⟨lastSail, cpuStep before returnInst⟩

    have ev27 : (⟨s27.pc,s27.reg 2,accesses s27 (atIns a.preset 27),none⟩ : Event) =
        quietEvent e 27 := Event.mk.injEq .. |>.mpr ⟨p27.pc,p27.keptReg _ (by decide),rfl,rfl⟩
    have ev28 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
        quietEvent e 28 := Event.mk.injEq .. |>.mpr ⟨p28,kept 2 (by decide),rfl,rfl⟩
    have last : SailWalk e.canRead b27 s27 final.sail final.cpu [quietEvent e 27,quietEvent e 28] := by
      rw [← ev27,← ev28]
      exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
    have status : final.cpu.reg 10 = 0 := getAluSame s27 10 0 (by decide)
    have mem : final.cpu.mem = s27.mem := by
      change (cpuPut (cpuAdvance s27 4) 10 0).mem = _
      rw [cpuPut_mem,cpuAdvance_mem]
    refine ⟨⟨final,by rw [events,decide_eq_true valid,ite_eq_left valid,List.append_assoc];exact pre _ _ _ (storeWalk _ _ _ last),?_,by rw [status,mem];exact ok.1,mem.symm ▸ ok.2⟩⟩
    refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
        have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
          intro n hn
          simp [lp64dPreservedRegs] at hn
          omega
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p27.sys.trans (statusSys.trans lastSys)⟩
    change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_db_size.evenMask _ aligned, link]

private theorem reject {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (pre : Fragment e e.sail e.cpu b s (prefixTrace e m a)) (same : s.mem = m)
    (invalid : ¬ Valid m a) (pos : At a.preset e b s 29) : Nonempty (Completed e m a) := by
    have init : Framed m a s.mem := fun q _ => congrFun same q
    let b29 := b
    let s29 := s
    have p29 : Post a e b29 s29 29 :=
      ⟨pos.core.board,pos.core.agrees,pos.core.sys,pos.core.placed,pos.core.keptReg,pos.pc⟩
    have ok : result m a failure s29.mem ∧ Framed m a s29.mem := ⟨rejected invalid same,init⟩
    obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
      retireAddi b29 s29 p29.agrees p29.board 10 0 4095
    let before := aluCpu s29 10 (addr failure)
    have statusCPU : cpuStep s29 (atIns a.preset 29) = before := by
      change aluCpu s29 10 (get s29 0 + (4095#12).signExtend 64) = _
      rw [wordZero,show (0 : Addr) + (4095#12).signExtend 64 = addr failure by decide]
    have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
    have statusWalk := stepAtState (i := ⟨29, by decide⟩) p29.agrees p29.board p29.placed p29.pc beforeRetire
    have p30 : before.pc = pcAt e 30 := by
      change (cpuPut (cpuAdvance s29 4) 10 (addr failure)).pc = _
      rw [cpuPut_pc]
      exact increment p29.pc
    have nextPlaced : Placed a.preset e.canRead e.base before.mem := by
      simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p29.placed
    have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
      have different : r ≠ 10 := by
        intro h
        subst r
        exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
      exact (getAluOther s29 r 10 (addr failure) different).trans (p29.keptReg r (Or.inr (Or.inl hr)))
    have link : before.reg 1 = e.cpu.reg 1 :=
      (getAluOther s29 1 10 (addr failure) (by decide)).trans (p29.keptReg 1 (by decide))
    have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
    obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
      retireReturn beforeSail before nextAgree beforeBoard aligned
    have lastWalk := stepAtState (i := ⟨30, by decide⟩) nextAgree beforeBoard nextPlaced p30 lastRetire
    let final : Final := ⟨lastSail, cpuStep before returnInst⟩

    have ev29 : (⟨s29.pc,s29.reg 2,accesses s29 (atIns a.preset 29),none⟩ : Event) =
        quietEvent e 29 := Event.mk.injEq .. |>.mpr ⟨p29.pc,p29.keptReg _ (by decide),rfl,rfl⟩
    have ev30 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
        quietEvent e 30 := Event.mk.injEq .. |>.mpr ⟨p30,kept 2 (by decide),rfl,rfl⟩
    have last : SailWalk e.canRead b29 s29 final.sail final.cpu [quietEvent e 29,quietEvent e 30] := by
      rw [← ev29,← ev30]
      exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
    have status : final.cpu.reg 10 = addr failure := getAluSame s29 10 (addr failure) (by decide)
    have mem : final.cpu.mem = s29.mem := by
      change (cpuPut (cpuAdvance s29 4) 10 (addr failure)).mem = _
      rw [cpuPut_mem,cpuAdvance_mem]
    refine ⟨⟨final,by rw [events,decide_eq_false invalid,ite_eq_right invalid,List.append_assoc];exact pre _ _ _ last,?_,by rw [status,mem,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : failure < 2^64)];exact ok.1,mem.symm ▸ ok.2⟩⟩
    refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
        have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
          intro n hn
          simp [lp64dPreservedRegs] at hn
          omega
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p29.sys.trans (statusSys.trans lastSys)⟩
    change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_db_size.evenMask _ aligned, link]
theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨b,s,pre,H⟩ := prepare he ha
  have same : s.mem = m := funext (fun q => (by
    rcases H with ⟨_,p,_,_⟩|⟨_,p⟩ <;> exact (p.core.imageMemory q).trans (ha.2.1.memory q)))
  rcases H with ⟨valid,pos,v0,v1⟩ | ⟨invalid,pos⟩
  · exact accept ha pre same he valid pos v0 v1
  · exact reject ha pre same invalid pos

end Lantern.Proofs.RISCV64.lantern_node_aggregate

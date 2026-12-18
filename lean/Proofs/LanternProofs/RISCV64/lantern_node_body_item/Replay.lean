import LanternProofs.NodeBodyItemStores
import LanternProofs.RISCV64.lantern_node_body_item.Path

namespace Lantern.Proofs.RISCV64.lantern_node_body_item

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.NodeBodyItem

private structure Post (a : Args) (e : Env) (m : SailMachine) (s : CPU) (i : Nat) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  sys : SystemRegistersAgree e.sail m
  placed : Placed a.preset e.canRead e.base s.mem
  keptReg : ∀ r, kept r → s.reg r = e.cpu.reg r
  pc : s.pc = pcAt e i

def written (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, get e.cpu 2, [⟨true, addr p, 8⟩], none⟩

private theorem saveWord (he : Entry ref a) (ha : admitted e ref a) {i : Fin 115}
    (pos : Post a e b s i.val) (src : Reg) (d : Nat) (imm : BitVec 12)
    (op : atIns a.preset i.val = store src imm) (eq : imm.signExtend 64 = addr d)
    (le : d + 8 ≤ 24) (al : d % 8 = 0) (value : Nat) (lt : value < 2^64)
    (val : get s src = addr value) :
    ∃ n t, Post a e n t (i.val+1) ∧ t.reg = s.reg ∧ Store s.mem t.mem (a.out+d) value ∧
      Fragment e b s n t [written e i.val (a.out+d)] := by
  have fit := outFit he le
  have pointer : s.reg 12 = addr a.out :=
    (pos.keptReg 12 (by decide)).trans (ha.2.1.argRegs 2 (by simp [argsList]))
  have loc : s.reg 12 + imm.signExtend 64 = addr (a.out+d) := by
    rw [eq,pointer];exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 12 + imm.signExtend 64) 8 := by
    rw [eq,pointer];exact ha.2.2.2.1.offset le
  have hal : (s.reg 12 + imm.signExtend 64).toNat % 8 = 0 := by
    rw [loc];exact alignedWord _ _ fit he.outAligned al
  have retired : Retired e.canRead b s 4 (atIns a.preset i.val) := by
    rw [op];exact retire_store_8 b s pos.agrees pos.board 4 src 12 imm win hal
  obtain ⟨n,run,board,ag,sys⟩ := retired
  have step := stepAtState (i := i) pos.agrees pos.board pos.placed pos.pc run
  let t := {cpuAdvance s 4 with mem := store64Mem s.mem (addr (a.out+d)) (addr value)}
  have sem : cpuStep s (atIns a.preset i.val) = t := by
    rw [op]
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12 + imm.signExtend 64) (get s src)} = _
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
    rw [op];change [DataAccess.mk true (s.reg 12 + imm.signExtend 64) 8] = _
    rw [loc]
  intro f out tail walk
  rw [← ev]
  exact .step (by rw [op];rfl) step sem.symm ag walk

def tailTrace (e : Env) (a : Args) (ok : Bool) :=
  if ok then [written e 108 a.out,written e 109 (a.out+8),written e 110 (a.out+16),quietEvent e 111] else [quietEvent e 113]

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e m a ++ tailTrace e a (decide (Valid m a)) ++
  [quietEvent e (if Valid m a then 112 else 114)]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : machine.returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem


private theorem accept {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (pre : Fragment e e.sail e.cpu b s (prefixTrace e m a)) (same : s.mem = m)
    (he : Entry m a) (valid : Valid m a) (pos : At a.preset e b s 108)
    (vc : get s 30 = addr (total m a)) (v0 : get s 6 = addr (position m a)) (v1 : get s 5 = addr (length m a)) : Nonempty (Completed e m a) := by
    have init : Framed m a s.mem := fun q _ => congrFun same q
    have p108 : Post a e b s 108 :=
      ⟨pos.core.board,pos.core.agrees,pos.core.sys,pos.core.placed,pos.core.keptReg,pos.pc⟩
    obtain ⟨hc,h0,h1,_⟩ := bounds he valid
    obtain ⟨b109,s109,p109,k108,xc,w108⟩ := saveWord he ha (i := ⟨108,by decide⟩) p108
      30 0 0 rfl rfl (by decide) (by decide) _ hc vc
    obtain ⟨b110,s110,p110,k109,x0,w109⟩ := saveWord he ha (i := ⟨109,by decide⟩) p109
      6 8 8 rfl rfl (by decide) (by decide) _ h0 (by unfold get;rw [k108];exact v0)
    obtain ⟨b111,s111,p111,_,x1,w110⟩ := saveWord he ha (i := ⟨110,by decide⟩) p110
      5 16 16 rfl rfl (by decide) (by decide) _ h1 (by unfold get;rw [k109,k108];exact v1)
    have ok := publishAll he valid init xc x0 x1
    have storeWalk := fragmentAppend w108 (fragmentAppend w109 w110)
    obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
      retireAddi b111 s111 p111.agrees p111.board 10 0 0
    let before := aluCpu s111 10 0
    have statusCPU : cpuStep s111 (atIns a.preset 111) = before := rfl
    have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
    have statusWalk := stepAtState (i := ⟨111, by decide⟩) p111.agrees p111.board p111.placed p111.pc beforeRetire
    have p112 : before.pc = pcAt e 112 := by
      change (cpuPut (cpuAdvance s111 4) 10 0).pc = _
      rw [cpuPut_pc]
      exact increment p111.pc
    have nextPlaced : Placed a.preset e.canRead e.base before.mem := by
      simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p111.placed
    have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
      have different : r ≠ 10 := by
        intro h
        subst r
        exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
      exact (getAluOther s111 r 10 0 different).trans (p111.keptReg r (Or.inr (Or.inl hr)))
    have link : before.reg 1 = e.cpu.reg 1 :=
      (getAluOther s111 1 10 0 (by decide)).trans (p111.keptReg 1 (by decide))
    have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
    obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
      retireReturn beforeSail before nextAgree beforeBoard aligned
    have lastWalk := stepAtState (i := ⟨112, by decide⟩) nextAgree beforeBoard nextPlaced p112 lastRetire
    let final : Final := ⟨lastSail, cpuStep before returnInst⟩

    have ev111 : (⟨s111.pc,s111.reg 2,accesses s111 (atIns a.preset 111),none⟩ : Event) =
        quietEvent e 111 := Event.mk.injEq .. |>.mpr ⟨p111.pc,p111.keptReg _ (by decide),rfl,rfl⟩
    have ev112 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
        quietEvent e 112 := Event.mk.injEq .. |>.mpr ⟨p112,kept 2 (by decide),rfl,rfl⟩
    have last : SailWalk e.canRead b111 s111 final.sail final.cpu [quietEvent e 111,quietEvent e 112] := by
      rw [← ev111,← ev112]
      exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
    have status : final.cpu.reg 10 = 0 := getAluSame s111 10 0 (by decide)
    have mem : final.cpu.mem = s111.mem := by
      change (cpuPut (cpuAdvance s111 4) 10 0).mem = _
      rw [cpuPut_mem,cpuAdvance_mem]
    refine ⟨⟨final,by rw [events,decide_eq_true valid,ite_eq_left valid,List.append_assoc];exact pre _ _ _ (storeWalk _ _ _ last),?_,by rw [status,mem];exact ok.1,mem.symm ▸ ok.2⟩⟩
    refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
        have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
          intro n hn
          simp [lp64dPreservedRegs] at hn
          omega
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p111.sys.trans (statusSys.trans lastSys)⟩
    change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_db_size.evenMask _ aligned, link]

private theorem reject {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (pre : Fragment e e.sail e.cpu b s (prefixTrace e m a)) (same : s.mem = m)
    (invalid : ¬ Valid m a) (pos : At a.preset e b s 113) : Nonempty (Completed e m a) := by
    have init : Framed m a s.mem := fun q _ => congrFun same q
    let b113 := b
    let s113 := s
    have p113 : Post a e b113 s113 113 :=
      ⟨pos.core.board,pos.core.agrees,pos.core.sys,pos.core.placed,pos.core.keptReg,pos.pc⟩
    have ok : result m a failure s113.mem ∧ Framed m a s113.mem := ⟨rejected invalid same,init⟩
    obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
      retireAddi b113 s113 p113.agrees p113.board 10 0 4095
    let before := aluCpu s113 10 (addr failure)
    have statusCPU : cpuStep s113 (atIns a.preset 113) = before := by
      change aluCpu s113 10 (get s113 0 + (4095#12).signExtend 64) = _
      rw [wordZero,show (0 : Addr) + (4095#12).signExtend 64 = addr failure by decide]
    have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
    have statusWalk := stepAtState (i := ⟨113, by decide⟩) p113.agrees p113.board p113.placed p113.pc beforeRetire
    have p114 : before.pc = pcAt e 114 := by
      change (cpuPut (cpuAdvance s113 4) 10 (addr failure)).pc = _
      rw [cpuPut_pc]
      exact increment p113.pc
    have nextPlaced : Placed a.preset e.canRead e.base before.mem := by
      simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p113.placed
    have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
      have different : r ≠ 10 := by
        intro h
        subst r
        exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
      exact (getAluOther s113 r 10 (addr failure) different).trans (p113.keptReg r (Or.inr (Or.inl hr)))
    have link : before.reg 1 = e.cpu.reg 1 :=
      (getAluOther s113 1 10 (addr failure) (by decide)).trans (p113.keptReg 1 (by decide))
    have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
    obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
      retireReturn beforeSail before nextAgree beforeBoard aligned
    have lastWalk := stepAtState (i := ⟨114, by decide⟩) nextAgree beforeBoard nextPlaced p114 lastRetire
    let final : Final := ⟨lastSail, cpuStep before returnInst⟩

    have ev113 : (⟨s113.pc,s113.reg 2,accesses s113 (atIns a.preset 113),none⟩ : Event) =
        quietEvent e 113 := Event.mk.injEq .. |>.mpr ⟨p113.pc,p113.keptReg _ (by decide),rfl,rfl⟩
    have ev114 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
        quietEvent e 114 := Event.mk.injEq .. |>.mpr ⟨p114,kept 2 (by decide),rfl,rfl⟩
    have last : SailWalk e.canRead b113 s113 final.sail final.cpu [quietEvent e 113,quietEvent e 114] := by
      rw [← ev113,← ev114]
      exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
    have status : final.cpu.reg 10 = addr failure := getAluSame s113 10 (addr failure) (by decide)
    have mem : final.cpu.mem = s113.mem := by
      change (cpuPut (cpuAdvance s113 4) 10 (addr failure)).mem = _
      rw [cpuPut_mem,cpuAdvance_mem]
    refine ⟨⟨final,by rw [events,decide_eq_false invalid,ite_eq_right invalid,List.append_assoc];exact pre _ _ _ last,?_,by rw [status,mem,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : failure < 2^64)];exact ok.1,mem.symm ▸ ok.2⟩⟩
    refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
        have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
          intro n hn
          simp [lp64dPreservedRegs] at hn
          omega
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p113.sys.trans (statusSys.trans lastSys)⟩
    change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_db_size.evenMask _ aligned, link]
theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨b,s,pre,H⟩ := prepare he ha
  have same : s.mem = m := funext (fun q => (by
    rcases H with ⟨_,p,_,_⟩|⟨_,p⟩ <;> exact (p.core.imageMemory q).trans (ha.2.1.memory q)))
  rcases H with ⟨valid,pos,vc,v0,v1⟩ | ⟨invalid,pos⟩
  · exact accept ha pre same he valid pos vc v0 v1
  · exact reject ha pre same invalid pos

end Lantern.Proofs.RISCV64.lantern_node_body_item

import LanternProofs.NodeProtocolStores
import LanternProofs.RISCV64.lantern_node_protocol.Encode

namespace Lantern.Proofs.RISCV64.lantern_node_protocol

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.NodeProtocol

def pathTrace (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  selectTrace e a ++ earlyTrace e ++ methodTrace e ++ encodeTrace e

theorem prepare (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At a.preset e n t 44 ∧ get t 28 = addr (resultWord ref a) ∧
      get t 7 = addr (resultSize ref a) ∧ Fragment e e.sail e.cpu n t (pathTrace e ref a) := by
  obtain ⟨_,_,p,i,f,b,w⟩ := doSelect he ha
  obtain ⟨_,_,q,j,c,d,u⟩ := doEarly p i f b
  obtain ⟨_,_,r,k,o,l,z⟩ := doMethod q j c d
  obtain ⟨_,_,s,keyOut,lenOut,y⟩ := doEncode r k o l
  exact ⟨_,_,s,keyOut,lenOut,fragmentAppend (fragmentAppend (fragmentAppend w u) z) y⟩


open Lantern.Proofs.NodeProtocol

private structure Post (a : Args) (e : Env) (m : SailMachine) (s : CPU) (i : Nat) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  sys : SystemRegistersAgree e.sail m
  placed : Placed a.preset e.canRead e.base s.mem
  keptReg : ∀ r, kept r → s.reg r = e.cpu.reg r
  pc : s.pc = pcAt e i

def written (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, get e.cpu 2, [⟨true, addr p, 8⟩], none⟩

private theorem saveWord (he : Entry ref a) (ha : admitted e ref a) {i : Fin 48}
    (pos : Post a e b s i.val) (src : Reg) (d : Nat) (imm : BitVec 12)
    (op : atIns a.preset i.val = store src imm) (eq : imm.signExtend 64 = addr d)
    (le : d + 8 ≤ 16) (al : d % 8 = 0) (value : Nat) (lt : value < 2^64)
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
  pathTrace e m a ++ [written e 44 a.out,written e 45 (a.out+8),
    quietEvent e 46,quietEvent e 47]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : machine.returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨b44,s44,pos,ep,sy,pre⟩ := prepare he ha
  have p44 : Post a e b44 s44 44 :=
    ⟨pos.core.board,pos.core.agrees,pos.core.sys,pos.core.placed,pos.core.keptReg,pos.pc⟩
  obtain ⟨l,g⟩ := bounds he
  obtain ⟨b45,s45,p45,k45,x,w44⟩ := saveWord he ha (i := ⟨44,by decide⟩) p44
    28 0 0 rfl rfl (by decide) (by decide) _ l ep
  obtain ⟨b46,s46,p46,_,y,w45⟩ := saveWord he ha (i := ⟨45,by decide⟩) p45
    7 8 8 rfl rfl (by decide) (by decide) _ g (by unfold get;rw [k45];exact sy)
  have ok := publishAll he (fun q _ => (pos.core.imageMemory q).trans (ha.2.1.memory q)) x y
  have storeWalk := fragmentAppend w44 w45
  obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
    retireAddi b46 s46 p46.agrees p46.board 10 0 0
  let before := aluCpu s46 10 0
  have statusCPU : cpuStep s46 (atIns a.preset 46) = before := rfl
  have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
  have statusWalk := stepAtState (i := ⟨46, by decide⟩) p46.agrees p46.board p46.placed p46.pc beforeRetire
  have p47 : before.pc = pcAt e 47 := by
    change (cpuPut (cpuAdvance s46 4) 10 0).pc = _
    rw [cpuPut_pc]
    exact increment p46.pc
  have nextPlaced : Placed a.preset e.canRead e.base before.mem := by
    simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p46.placed
  have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
    have different : r ≠ 10 := by
      intro h
      subst r
      exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
    exact (getAluOther s46 r 10 0 different).trans (p46.keptReg r (Or.inr (Or.inr (Or.inl hr))))
  have link : before.reg 1 = e.cpu.reg 1 :=
    (getAluOther s46 1 10 0 (by decide)).trans (p46.keptReg 1 (by decide))
  have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
  obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
    retireReturn beforeSail before nextAgree beforeBoard aligned
  have lastWalk := stepAtState (i := ⟨47, by decide⟩) nextAgree beforeBoard nextPlaced p47 lastRetire
  let final : Final := ⟨lastSail, cpuStep before returnInst⟩

  have ev46 : (⟨s46.pc,s46.reg 2,accesses s46 (atIns a.preset 46),none⟩ : Event) =
      quietEvent e 46 := Event.mk.injEq .. |>.mpr ⟨p46.pc,p46.keptReg _ (by decide),rfl,rfl⟩
  have ev47 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
      quietEvent e 47 := Event.mk.injEq .. |>.mpr ⟨p47,kept 2 (by decide),rfl,rfl⟩
  have last : SailWalk e.canRead b46 s46 final.sail final.cpu [quietEvent e 46,quietEvent e 47] := by
    rw [← ev46,← ev47]
    exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
  have status : final.cpu.reg 10 = 0 := getAluSame s46 10 0 (by decide)
  have mem : final.cpu.mem = s46.mem := by
    change (cpuPut (cpuAdvance s46 4) 10 0).mem = _
    rw [cpuPut_mem,cpuAdvance_mem]
  refine ⟨⟨final,pre _ _ _ (storeWalk _ _ _ last),?_,by rw [status,mem];exact ok.1,mem.symm ▸ ok.2⟩⟩
  refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
      have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
        intro n hn
        simp [lp64dPreservedRegs] at hn
        omega
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p46.sys.trans (statusSys.trans lastSys)⟩
  change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
  rw [lantern_db_size.evenMask _ aligned, link]
end Lantern.Proofs.RISCV64.lantern_node_protocol

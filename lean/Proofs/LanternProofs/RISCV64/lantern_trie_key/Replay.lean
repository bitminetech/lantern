import LanternProofs.TrieKeyStores
import LanternProofs.RISCV64.lantern_trie_key.Encode

namespace Lantern.Proofs.RISCV64.lantern_trie_key

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

def pathTrace (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  rotateTrace e a ++ prefixTrace e ++ widthTrace e ++ encodeTrace e

theorem prepare (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At a.preset e n t 50 ∧ get t 28 = addr (key ref a) ∧
      get t 7 = addr (nibbles ref a) ∧ get t 6 = addr (index ref a) ∧
      Fragment e e.sail e.cpu n t (pathTrace e ref a) := by
  obtain ⟨_,_,p,i,w⟩ := doRotate he ha
  obtain ⟨_,_,q,j,b,n,u⟩ := doPrefix p i
  obtain ⟨_,_,r,k,c,o,z⟩ := doWidth q j b n
  obtain ⟨_,_,s,keyOut,lenOut,idxOut,y⟩ := doEncode he r k c o
  exact ⟨_,_,s,keyOut,lenOut,idxOut,fragmentAppend (fragmentAppend (fragmentAppend w u) z) y⟩


open Lantern.Proofs.TrieKey

private structure Post (a : Args) (e : Env) (m : SailMachine) (s : CPU) (i : Nat) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  sys : SystemRegistersAgree e.sail m
  placed : Placed a.preset e.canRead e.base s.mem
  keptReg : ∀ r, kept r → s.reg r = e.cpu.reg r
  pc : s.pc = pcAt e i

def written (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, get e.cpu 2, [⟨true, addr p, 8⟩], none⟩

private theorem saveWord (he : Entry ref a) (ha : admitted e ref a) {i : Fin 55}
    (pos : Post a e b s i.val) (src : Reg) (d : Nat) (imm : BitVec 12)
    (op : atIns a.preset i.val = store src imm) (eq : imm.signExtend 64 = addr d)
    (le : d + 8 ≤ 24) (al : d % 8 = 0) (value : Nat) (lt : value < 2^64)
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
  pathTrace e m a ++ [written e 50 a.out,written e 51 (a.out+8),written e 52 (a.out+16),
    quietEvent e 53,quietEvent e 54]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : machine.returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨b50,s50,pos,ep,sy,fin,pre⟩ := prepare he ha
  have p50 : Post a e b50 s50 50 :=
    ⟨pos.core.board,pos.core.agrees,pos.core.sys,pos.core.placed,pos.core.keptReg,pos.pc⟩
  obtain ⟨l,g,h⟩ := keyBounds he
  obtain ⟨b51,s51,p51,k51,x,w50⟩ := saveWord he ha (i := ⟨50,by decide⟩) p50
    28 0 0 rfl rfl (by decide) (by decide) _ l ep
  obtain ⟨b52,s52,p52,k52,y,w51⟩ := saveWord he ha (i := ⟨51,by decide⟩) p51
    7 8 8 rfl rfl (by decide) (by decide) _ g (by unfold get;rw [k51];exact sy)
  obtain ⟨b53,s53,p53,k53,z,w52⟩ := saveWord he ha (i := ⟨52,by decide⟩) p52
    6 16 16 rfl rfl (by decide) (by decide) _ h (by unfold get;rw [k52,k51];exact fin)
  have ok := publishAll he (fun q _ => (pos.core.imageMemory q).trans (ha.2.1.memory q)) x y z
  have storeWalk := fragmentAppend w50 (fragmentAppend w51 w52)
  obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
    retireAddi b53 s53 p53.agrees p53.board 10 0 0
  let before := aluCpu s53 10 0
  have statusCPU : cpuStep s53 (atIns a.preset 53) = before := rfl
  have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
  have statusWalk := stepAtState (i := ⟨53, by decide⟩) p53.agrees p53.board p53.placed p53.pc beforeRetire
  have p54 : before.pc = pcAt e 54 := by
    change (cpuPut (cpuAdvance s53 4) 10 0).pc = _
    rw [cpuPut_pc]
    exact increment p53.pc
  have nextPlaced : Placed a.preset e.canRead e.base before.mem := by
    simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p53.placed
  have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
    have different : r ≠ 10 := by
      intro h
      subst r
      exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
    exact (getAluOther s53 r 10 0 different).trans (p53.keptReg r (Or.inr (Or.inr (Or.inl hr))))
  have link : before.reg 1 = e.cpu.reg 1 :=
    (getAluOther s53 1 10 0 (by decide)).trans (p53.keptReg 1 (by decide))
  have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
  obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
    retireReturn beforeSail before nextAgree beforeBoard aligned
  have lastWalk := stepAtState (i := ⟨54, by decide⟩) nextAgree beforeBoard nextPlaced p54 lastRetire
  let final : Final := ⟨lastSail, cpuStep before returnInst⟩

  have ev53 : (⟨s53.pc,s53.reg 2,accesses s53 (atIns a.preset 53),none⟩ : Event) =
      quietEvent e 53 := Event.mk.injEq .. |>.mpr ⟨p53.pc,p53.keptReg _ (by decide),rfl,rfl⟩
  have ev54 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
      quietEvent e 54 := Event.mk.injEq .. |>.mpr ⟨p54,kept 2 (by decide),rfl,rfl⟩
  have last : SailWalk e.canRead b53 s53 final.sail final.cpu [quietEvent e 53,quietEvent e 54] := by
    rw [← ev53,← ev54]
    exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
  have status : final.cpu.reg 10 = 0 := getAluSame s53 10 0 (by decide)
  have mem : final.cpu.mem = s53.mem := by
    change (cpuPut (cpuAdvance s53 4) 10 0).mem = _
    rw [cpuPut_mem,cpuAdvance_mem]
  refine ⟨⟨final,pre _ _ _ (storeWalk _ _ _ last),?_,by rw [status,mem];exact ok.1,mem.symm ▸ ok.2⟩⟩
  refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
      have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
        intro n hn
        simp [lp64dPreservedRegs] at hn
        omega
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p53.sys.trans (statusSys.trans lastSys)⟩
  change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
  rw [lantern_db_size.evenMask _ aligned, link]
end Lantern.Proofs.RISCV64.lantern_trie_key

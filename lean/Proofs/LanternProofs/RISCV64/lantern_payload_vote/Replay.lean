import LanternProofs.PayloadVoteStores
import LanternProofs.RISCV64.lantern_payload_vote.Verdict

namespace Lantern.Proofs.RISCV64.lantern_payload_vote

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.PayloadVote

def pathTrace (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  read0Trace e a ++ (group0Trace e a ++ (count0Trace e a ++ (read1Trace e a ++ (group1Trace e a ++ (count1Trace e a ++ (read2Trace e a ++ (group2Trace e a ++ (count2Trace e a ++ (read3Trace e a ++ (group3Trace e a ++ (count3Trace e a ++ (read4Trace e a ++ (group4Trace e a ++ (count4Trace e a ++ (read5Trace e a ++ (group5Trace e a ++ (count5Trace e a ++ (read6Trace e a ++ (group6Trace e a ++ (count6Trace e a ++ (read7Trace e a ++ (group7Trace e a ++ (count7Trace e a ++ (sumTrace e a ++ (verdictTrace e a)))))))))))))))))))))))))

theorem prepare (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At a.preset e n t 258 ∧ get t 6 = addr (Lantern.Reference.PayloadVote.ref ref a) ∧
      Fragment e e.sail e.cpu n t (pathTrace e ref a) := by
  obtain ⟨_,_,p0,v0,w0⟩ := doRead0 he ha
  obtain ⟨_,_,p1,v1,w1⟩ := doGroup0 he ha p0 v0
  obtain ⟨_,_,p2,v2,w2⟩ := doCount0 he ha p1 v1
  obtain ⟨_,_,p3,v3,acc3,w3⟩ := doRead1 he ha p2 v2
  obtain ⟨_,_,p4,v4,acc4,w4⟩ := doGroup1 he ha p3 v3 acc3
  obtain ⟨_,_,p5,v5,w5⟩ := doCount1 he ha p4 v4 acc4
  obtain ⟨_,_,p6,v6,acc6,w6⟩ := doRead2 he ha p5 v5
  obtain ⟨_,_,p7,v7,acc7,w7⟩ := doGroup2 he ha p6 v6 acc6
  obtain ⟨_,_,p8,v8,w8⟩ := doCount2 he ha p7 v7 acc7
  obtain ⟨_,_,p9,v9,acc9,w9⟩ := doRead3 he ha p8 v8
  obtain ⟨_,_,p10,v10,acc10,w10⟩ := doGroup3 he ha p9 v9 acc9
  obtain ⟨_,_,p11,v11,w11⟩ := doCount3 he ha p10 v10 acc10
  obtain ⟨_,_,p12,v12,acc12,w12⟩ := doRead4 he ha p11 v11
  obtain ⟨_,_,p13,v13,acc13,w13⟩ := doGroup4 he ha p12 v12 acc12
  obtain ⟨_,_,p14,v14,w14⟩ := doCount4 he ha p13 v13 acc13
  obtain ⟨_,_,p15,v15,acc15,w15⟩ := doRead5 he ha p14 v14
  obtain ⟨_,_,p16,v16,acc16,w16⟩ := doGroup5 he ha p15 v15 acc15
  obtain ⟨_,_,p17,v17,w17⟩ := doCount5 he ha p16 v16 acc16
  obtain ⟨_,_,p18,v18,acc18,w18⟩ := doRead6 he ha p17 v17
  obtain ⟨_,_,p19,v19,acc19,w19⟩ := doGroup6 he ha p18 v18 acc18
  obtain ⟨_,_,p20,v20,w20⟩ := doCount6 he ha p19 v19 acc19
  obtain ⟨_,_,p21,v21,acc21,w21⟩ := doRead7 he ha p20 v20
  obtain ⟨_,_,p22,v22,acc22,w22⟩ := doGroup7 he ha p21 v21 acc21
  obtain ⟨_,_,p23,v23,w23⟩ := doCount7 he ha p22 v22 acc22
  obtain ⟨_,_,p24,v24,w24⟩ := doSum he ha p23 v23
  obtain ⟨_,_,p25,v25,w25⟩ := doVerdict he ha p24 v24
  exact ⟨_,_,p25,v25,(fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5 (fragmentAppend w6 (fragmentAppend w7 (fragmentAppend w8 (fragmentAppend w9 (fragmentAppend w10 (fragmentAppend w11 (fragmentAppend w12 (fragmentAppend w13 (fragmentAppend w14 (fragmentAppend w15 (fragmentAppend w16 (fragmentAppend w17 (fragmentAppend w18 (fragmentAppend w19 (fragmentAppend w20 (fragmentAppend w21 (fragmentAppend w22 (fragmentAppend w23 (fragmentAppend w24 w25)))))))))))))))))))))))))⟩

open Lantern.Proofs.PayloadVote

private structure Post (a : Args) (e : Env) (m : SailMachine) (s : CPU) (i : Nat) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  sys : SystemRegistersAgree e.sail m
  placed : Placed a.preset e.canRead e.base s.mem
  keptReg : ∀ r, kept r → s.reg r = e.cpu.reg r
  pc : s.pc = pcAt e i

def written (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, get e.cpu 2, [⟨true, addr p, 8⟩], none⟩

private theorem saveWord (he : Entry ref a) (ha : admitted e ref a) {i : Fin 261}
    (pos : Post a e b s i.val) (src : Reg) (d : Nat) (imm : BitVec 12)
    (op : atIns a.preset i.val = store src imm) (eq : imm.signExtend 64 = addr d)
    (le : d + 8 ≤ 8) (al : d % 8 = 0) (value : Nat) (lt : value < 2^64)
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
  pathTrace e m a ++ [written e 258 a.out,
    quietEvent e 259,quietEvent e 260]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (events e m a)
  abi : machine.returned e final
  outcome : result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : Framed m a final.cpu.mem

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨b258,s258,pos,ep,pre⟩ := prepare he ha
  have p258 : Post a e b258 s258 258 :=
    ⟨pos.core.board,pos.core.agrees,pos.core.sys,pos.core.placed,pos.core.keptReg,pos.pc⟩
  have l := bounds he
  obtain ⟨b259,s259,p259,_,x,w258⟩ := saveWord he ha (i := ⟨258,by decide⟩) p258
    6 0 0 rfl rfl (by decide) (by decide) _ l ep
  have ok := publishAll he (fun q _ => (pos.core.imageMemory q).trans (ha.2.1.memory q)) x
  have storeWalk := w258
  obtain ⟨beforeSail, beforeRetire, beforeBoard, beforeAgree, statusSys⟩ :=
    retireAddi b259 s259 p259.agrees p259.board 10 0 0
  let before := aluCpu s259 10 0
  have statusCPU : cpuStep s259 (atIns a.preset 259) = before := rfl
  have nextAgree : StateAgrees e.canRead beforeSail before := statusCPU ▸ beforeAgree
  have statusWalk := stepAtState (i := ⟨259, by decide⟩) p259.agrees p259.board p259.placed p259.pc beforeRetire
  have p260 : before.pc = pcAt e 260 := by
    change (cpuPut (cpuAdvance s259 4) 10 0).pc = _
    rw [cpuPut_pc]
    exact increment p259.pc
  have nextPlaced : Placed a.preset e.canRead e.base before.mem := by
    simpa only [before, aluCpu, cpuPut_mem, cpuAdvance_mem] using p259.placed
  have kept (r : Reg) (hr : r.toNat ∈ lp64dPreservedRegs) : before.reg r = e.cpu.reg r := by
    have different : r ≠ 10 := by
      intro h
      subst r
      exact (by decide : ¬(10 : Reg).toNat ∈ lp64dPreservedRegs) hr
    exact (getAluOther s259 r 10 0 different).trans (p259.keptReg r (Or.inr (Or.inr (Or.inl hr))))
  have link : before.reg 1 = e.cpu.reg 1 :=
    (getAluOther s259 1 10 0 (by decide)).trans (p259.keptReg 1 (by decide))
  have aligned : (before.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.1.raEven
  obtain ⟨lastSail, lastRetire, _, lastAgree, lastSys⟩ :=
    retireReturn beforeSail before nextAgree beforeBoard aligned
  have lastWalk := stepAtState (i := ⟨260, by decide⟩) nextAgree beforeBoard nextPlaced p260 lastRetire
  let final : Final := ⟨lastSail, cpuStep before returnInst⟩

  have ev259 : (⟨s259.pc,s259.reg 2,accesses s259 (atIns a.preset 259),none⟩ : Event) =
      quietEvent e 259 := Event.mk.injEq .. |>.mpr ⟨p259.pc,p259.keptReg _ (by decide),rfl,rfl⟩
  have ev260 : (⟨before.pc,before.reg 2,accesses before returnInst,none⟩ : Event) =
      quietEvent e 260 := Event.mk.injEq .. |>.mpr ⟨p260,kept 2 (by decide),rfl,rfl⟩
  have last : SailWalk e.canRead b259 s259 final.sail final.cpu [quietEvent e 259,quietEvent e 260] := by
    rw [← ev259,← ev260]
    exact .step rfl statusWalk statusCPU.symm nextAgree (.last rfl lastWalk rfl lastAgree)
  have status : final.cpu.reg 10 = 0 := getAluSame s259 10 0 (by decide)
  have mem : final.cpu.mem = s259.mem := by
    change (cpuPut (cpuAdvance s259 4) 10 0).mem = _
    rw [cpuPut_mem,cpuAdvance_mem]
  refine ⟨⟨final,pre _ _ _ (storeWalk _ _ _ last),?_,by rw [status,mem];exact ok.1,mem.symm ▸ ok.2⟩⟩
  refine ⟨⟨?_, fun r hr => kept (BitVec.ofNat 5 r) (by
      have limit : ∀ n ∈ lp64dPreservedRegs, n < 32 := by
        intro n hn
        simp [lp64dPreservedRegs] at hn
        omega
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (limit r hr)] using hr)⟩, p259.sys.trans (statusSys.trans lastSys)⟩
  change before.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
  rw [lantern_db_size.evenMask _ aligned, link]
end Lantern.Proofs.RISCV64.lantern_payload_vote

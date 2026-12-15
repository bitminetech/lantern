import LanternProofs.PayloadVoteStores
import LanternProofs.ARM64.lantern_payload_vote.Verdict

namespace Lantern.Proofs.ARM64.lantern_payload_vote

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.PayloadVote
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

def pathTrace (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  read0Trace e a ++ (group0Trace e a ++ (count0Trace e a ++ (read1Trace e a ++ (group1Trace e a ++ (count1Trace e a ++ (read2Trace e a ++ (group2Trace e a ++ (count2Trace e a ++ (read3Trace e a ++ (group3Trace e a ++ (count3Trace e a ++ (read4Trace e a ++ (group4Trace e a ++ (count4Trace e a ++ (read5Trace e a ++ (group5Trace e a ++ (count5Trace e a ++ (read6Trace e a ++ (group6Trace e a ++ (count6Trace e a ++ (read7Trace e a ++ (group7Trace e a ++ (count7Trace e a ++ (sumTrace e a ++ (verdictTrace e a)))))))))))))))))))))))))

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 258 ∧ get t 10 = addr (Lantern.Reference.PayloadVote.ref m a) ∧
      Fragment e e.state t (pathTrace e m a) := by
  obtain ⟨_,p0,v0,w0⟩ := doRead0 he ha
  obtain ⟨_,p1,v1,w1⟩ := doGroup0 he ha p0 v0
  obtain ⟨_,p2,v2,w2⟩ := doCount0 he ha p1 v1
  obtain ⟨_,p3,v3,acc3,w3⟩ := doRead1 he ha p2 v2
  obtain ⟨_,p4,v4,acc4,w4⟩ := doGroup1 he ha p3 v3 acc3
  obtain ⟨_,p5,v5,w5⟩ := doCount1 he ha p4 v4 acc4
  obtain ⟨_,p6,v6,acc6,w6⟩ := doRead2 he ha p5 v5
  obtain ⟨_,p7,v7,acc7,w7⟩ := doGroup2 he ha p6 v6 acc6
  obtain ⟨_,p8,v8,w8⟩ := doCount2 he ha p7 v7 acc7
  obtain ⟨_,p9,v9,acc9,w9⟩ := doRead3 he ha p8 v8
  obtain ⟨_,p10,v10,acc10,w10⟩ := doGroup3 he ha p9 v9 acc9
  obtain ⟨_,p11,v11,w11⟩ := doCount3 he ha p10 v10 acc10
  obtain ⟨_,p12,v12,acc12,w12⟩ := doRead4 he ha p11 v11
  obtain ⟨_,p13,v13,acc13,w13⟩ := doGroup4 he ha p12 v12 acc12
  obtain ⟨_,p14,v14,w14⟩ := doCount4 he ha p13 v13 acc13
  obtain ⟨_,p15,v15,acc15,w15⟩ := doRead5 he ha p14 v14
  obtain ⟨_,p16,v16,acc16,w16⟩ := doGroup5 he ha p15 v15 acc15
  obtain ⟨_,p17,v17,w17⟩ := doCount5 he ha p16 v16 acc16
  obtain ⟨_,p18,v18,acc18,w18⟩ := doRead6 he ha p17 v17
  obtain ⟨_,p19,v19,acc19,w19⟩ := doGroup6 he ha p18 v18 acc18
  obtain ⟨_,p20,v20,w20⟩ := doCount6 he ha p19 v19 acc19
  obtain ⟨_,p21,v21,acc21,w21⟩ := doRead7 he ha p20 v20
  obtain ⟨_,p22,v22,acc22,w22⟩ := doGroup7 he ha p21 v21 acc21
  obtain ⟨_,p23,v23,w23⟩ := doCount7 he ha p22 v22 acc22
  obtain ⟨_,p24,v24,w24⟩ := doSum he ha p23 v23
  obtain ⟨_,p25,v25,w25⟩ := doVerdict he ha p24 v24
  exact ⟨_,p25,v25,(fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5 (fragmentAppend w6 (fragmentAppend w7 (fragmentAppend w8 (fragmentAppend w9 (fragmentAppend w10 (fragmentAppend w11 (fragmentAppend w12 (fragmentAppend w13 (fragmentAppend w14 (fragmentAppend w15 (fragmentAppend w16 (fragmentAppend w17 (fragmentAppend w18 (fragmentAppend w19 (fragmentAppend w20 (fragmentAppend w21 (fragmentAppend w22 (fragmentAppend w23 (fragmentAppend w24 w25)))))))))))))))))))))))))⟩

private theorem storeStep (p : Program) (s : State) (src : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s 1 + off) 8 = true) :
    p.evalInst (.str .X64 (r src) (.Offset (r 1) off)) s =
      (s.setMem (s.mem.write64 (get s 1 + off) (get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 1)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} {p : Preset} (h : Match e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 1044 := by
    rw [h.program, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.program, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 1044 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

private structure Post (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (i : Nat) : Prop where
  pc : s.pc = pcAt e i
  code : e.prog.CodeLoaded s.mem
  stack : s.sp = e.state.sp
  running : s.status = .Running
  float : floatingState s = floatingState e.state
  regs : ∀ k, kept k → get s k = get e.state k
  write : ∀ q, writable m a q → s.mem.canWrite q 1 = true

def written (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

private theorem saveWord (he : Entry m a) (ha : admitted e m a) {i : Fin 261}
    (h : Post e m a s i.val) (src d : Nat) (op : (instrs a.preset)[i.val]! = storeWord src d)
    (le : d+8 ≤ 8) (v : Nat) (lt : v < 2^64) (val : get s src = addr v) :
    ∃ t, Post e m a t (i.val+1) ∧ (∀ k, get t k = get s k) ∧
      Store s.mem.read8 t.mem.read8 (a.out+d) v ∧ Fragment e s t [written e i.val (a.out+d)] := by
  have ptr : get s 1 = addr a.out :=
    (h.regs _ (by decide)).trans (ha.2.argRegs 1 (by simp [argsList,RlpHeader.argsList]))
  have loc : get s 1 + addr d = addr (a.out+d) := by rw [ptr];exact (BitVec.ofNat_add ..).symm
  have fit := outFit he le
  have perm : s.mem.canWrite (get s 1 + addr d) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (inWord he le hj))
  let post := s.mem.write64 (addr (a.out+d)) (addr v)
  let t := (s.setMem post).advancePC
  have step : eval a.preset e.prog i.val s = t := by
    unfold eval
    rw [op,storeWord,storeStep _ _ _ _ perm,loc,val]
  have obs : event (instrs a.preset)[i.val]! s = written e i.val (a.out+d) := by
    rw [op]
    refine Event.mk.injEq .. |>.mpr ⟨h.pc,h.stack,?_,rfl⟩
    change [DataAccess.mk true (get s 1 + addr d) 8] = _
    rw [loc]
  have w := fragmentStep (i := i) ha.1 h.code h.running h.pc (by rw [op];rfl) (by rw [op];rfl) step obs
  have T : Post e m a t (i.val+1) := by
    refine ⟨advancePcAt (s := s.setMem post) h.pc,
      codeAfterStore ha.1 fit (addr v) (fun q hw => ha.2.dataApart q (inOut le q hw)) h.code,
      h.stack,h.running,h.float,h.regs,?_⟩
    intro q hw
    change post.canWrite q 1 = true
    simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write q hw
  exact ⟨t,T,fun _ => rfl,⟨⟨lt,(readLE_write64 s.mem _ (addr v) fit).trans (Nat.mod_eq_of_lt lt)⟩,
    read8_write64_outside s.mem _ fit (addr v)⟩,w⟩

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathTrace e m a ++ [written e 258 a.out,
    quietEvent e 259,quietEvent e 260]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  beforeReturn : State
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e m a)
  stackBeforeReturn : beforeReturn.sp = e.state.sp
  linkBeforeReturn : get beforeReturn 30 = ret e
  outcome : result m a (get final 0).toNat final.mem.read8
  frame : Framed m a final.mem.read8
  abi : machine.returned e final

private theorem returnProof (ha : admitted e m a) (before : State)
    (beforePC : before.pc = pcAt e 260) (beforeSP : before.sp = e.state.sp)
    (beforeRunning : before.status = .Running) (status : get before 0 = 0)
    (beforeSaved : ∀ k, 18 ≤ k → k ≤ 30 → get before k = get e.state k)
    (code : e.prog.CodeLoaded before.mem) (fp : floatingState before = floatingState e.state)
    (ok : result m a 0 before.mem.read8 ∧ Framed m a before.mem.read8)
    (past : Fragment e e.state before (pathTrace e m a ++
      [written e 258 a.out,quietEvent e 259])) :
    Nonempty (Completed e m a) := by
  have link : get before 30 = ret e := beforeSaved 30 (by decide) (by decide)
  let final := before.setPC (ret e)
  have move : eval a.preset e.prog 260 before = final := by
    change e.prog.evalInst retInst before = final
    rw [retStep, link]
  have finalEvent : e.mkEvent (instrs a.preset)[260]! before = quietEvent e 260 := by
    rw [ha.1.event]
    exact Event.mk.injEq .. |>.mpr ⟨beforePC, beforeSP, rfl, rfl⟩
  have endWalk := DWalk.last (mkEv := e.mkEvent) beforeRunning
    (fetch ha.1 code (i := ⟨260, by decide⟩) beforePC)
    (show isReturn (instrs a.preset)[260]! = true from rfl)
    (show (eval a.preset e.prog 260 before).status = .Running from move.symm ▸ beforeRunning)
  change DWalk e.prog e.mkEvent 0 before (eval a.preset e.prog 260 before) [e.mkEvent (instrs a.preset)[260]! before] at endWalk
  rw [move, finalEvent] at endWalk
  have hpath := past _ _ endWalk
  have statusF : get final 0 = 0 := (getPc before 0 (ret e)).trans status
  refine ⟨⟨before,final,by rw [events];rw [List.append_assoc] at hpath;exact hpath,beforeSP,link,by rw [statusF];exact ok.1,ok.2,
    ⟨⟨rfl,beforeSP,fun k lo hi => beforeSaved k (by omega) (by omega),
      beforeSaved 18 (by decide) (by decide)⟩,fp⟩⟩⟩

private theorem finish (ha : admitted e m a) {first : State} (P : Post e m a first 259)
    (ok : result m a 0 first.mem.read8 ∧ Framed m a first.mem.read8)
    (past : Fragment e e.state first (pathTrace e m a ++
      [written e 258 a.out])) :
    Nonempty (Completed e m a) := by
  let before := (put first 0 0).advancePC
  have beforePC : before.pc = pcAt e 260 := advancePcAt (s := put first 0 0) P.pc
  have beforeSP : before.sp = e.state.sp := P.stack
  have beforeRunning : before.status = .Running := P.running
  have status : get before 0 = 0 := (getNext (put first 0 0) 0).trans (getPutSame first 0 0 (by decide))
  have beforeSaved (k : Nat) (lo : 18 ≤ k) (hi : k ≤ 30) :
      get before k = get e.state k := by
    have different : BitVec.ofNat 5 k ≠ (0 : BitVec 5) := by
      intro same
      have hk := congrArg BitVec.toNat same
      change k % 32 = 0 at hk
      rw [Nat.mod_eq_of_lt (by omega)] at hk
      omega
    exact (getNext (put first 0 0) k).trans <| (getPutOther first k 0 0 different).trans (P.regs k (Or.inr ⟨lo, hi⟩))
  have statusPath := fragmentStep (i := ⟨259, by decide⟩) ha.1 P.code P.running P.pc
    (by rfl) (by rfl) (show eval a.preset e.prog 259 first = before from movZStep e.prog first 0 0)
    (show event (instrs a.preset)[259]! first = quietEvent e 259 from
      Event.mk.injEq .. |>.mpr ⟨P.pc, P.stack, rfl, rfl⟩)
  apply returnProof ha before beforePC beforeSP beforeRunning status beforeSaved P.code P.float ok
  have h := fragmentAppend past statusPath
  rw [List.append_assoc] at h
  exact h

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨s258,pos,ep,pre⟩ := prepare he ha
  have p258 : Post e m a s258 258 :=
    ⟨pos.pc,pos.frame.memory.symm ▸ ha.2.loaded,pos.frame.stack,pos.frame.running.trans ha.2.running,
      pos.frame.float,pos.frame.regs,by rw [pos.frame.memory];exact fun q hw => (ha.2.writePerm q hw).2⟩
  have l := bounds he
  obtain ⟨first,P,_,x,w258⟩ := saveWord he ha (i := ⟨258,by decide⟩) p258 10 0 rfl (by decide) _ l ep
  have init : Framed m a s258.mem.read8 := by rw [pos.frame.memory];exact fun q _ => ha.2.memory q
  have ok := publishAll he init x
  have storePath := w258
  apply finish ha P ok
  simpa only [List.cons_append,List.nil_append,Nat.add_zero] using fragmentAppend pre storePath
end Lantern.Proofs.ARM64.lantern_payload_vote

import LanternProofs.ProduceBidPartsStores
import LanternProofs.ARM64.lantern_produce_bid_parts.Offsets

namespace Lantern.Proofs.ARM64.lantern_produce_bid_parts

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceBidParts Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.ProduceBidParts
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

def pathTrace (e : Env) (_ : Lantern.Reference.Memory) (a : Args) := offsetsTrace e a

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 13 ∧
      get t 12 = addr (word0 m a) ∧
      get t 11 = addr (word1 m a) ∧
      get t 15 = addr (word2 m a) ∧
      get t 14 = addr (word3 m a) ∧
      get t 9 = addr (word4 m a) ∧
      get t 13 = addr (word5 m a) ∧
      get t 10 = addr (word6 m a) ∧
      Fragment e e.state t (pathTrace e m a) := doOffsets he ha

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
  have hsize : e.prog.code.length = 88 := by
    rw [h.program, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.program, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 88 := hsize ▸ hi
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

private theorem saveWord (he : Entry m a) (ha : admitted e m a) {i : Fin 22}
    (h : Post e m a s i.val) (src d : Nat) (op : (instrs a.preset)[i.val]! = storeWord src d)
    (le : d+8 ≤ 56) (v : Nat) (lt : v < 2^64) (val : get s src = addr v) :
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
  pathTrace e m a ++ [written e 13 (a.out+0),written e 14 (a.out+8),written e 15 (a.out+16),written e 16 (a.out+24),written e 17 (a.out+32),written e 18 (a.out+40),written e 19 (a.out+48),
    quietEvent e 20,quietEvent e 21]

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
    (beforePC : before.pc = pcAt e 21) (beforeSP : before.sp = e.state.sp)
    (beforeRunning : before.status = .Running) (status : get before 0 = 0)
    (beforeSaved : ∀ k, 18 ≤ k → k ≤ 30 → get before k = get e.state k)
    (code : e.prog.CodeLoaded before.mem) (fp : floatingState before = floatingState e.state)
    (ok : result m a 0 before.mem.read8 ∧ Framed m a before.mem.read8)
    (past : Fragment e e.state before (pathTrace e m a ++
      [written e 13 (a.out+0),written e 14 (a.out+8),written e 15 (a.out+16),written e 16 (a.out+24),written e 17 (a.out+32),written e 18 (a.out+40),written e 19 (a.out+48),quietEvent e 20])) :
    Nonempty (Completed e m a) := by
  have link : get before 30 = ret e := beforeSaved 30 (by decide) (by decide)
  let final := before.setPC (ret e)
  have move : eval a.preset e.prog 21 before = final := by
    change e.prog.evalInst retInst before = final
    rw [retStep, link]
  have finalEvent : e.mkEvent (instrs a.preset)[21]! before = quietEvent e 21 := by
    rw [ha.1.event]
    exact Event.mk.injEq .. |>.mpr ⟨beforePC, beforeSP, rfl, rfl⟩
  have endWalk := DWalk.last (mkEv := e.mkEvent) beforeRunning
    (fetch ha.1 code (i := ⟨21, by decide⟩) beforePC)
    (show isReturn (instrs a.preset)[21]! = true from rfl)
    (show (eval a.preset e.prog 21 before).status = .Running from move.symm ▸ beforeRunning)
  change DWalk e.prog e.mkEvent 0 before (eval a.preset e.prog 21 before) [e.mkEvent (instrs a.preset)[21]! before] at endWalk
  rw [move, finalEvent] at endWalk
  have hpath := past _ _ endWalk
  have statusF : get final 0 = 0 := (getPc before 0 (ret e)).trans status
  refine ⟨⟨before,final,by rw [events];rw [List.append_assoc] at hpath;exact hpath,beforeSP,link,by rw [statusF];exact ok.1,ok.2,
    ⟨⟨rfl,beforeSP,fun k lo hi => beforeSaved k (by omega) (by omega),
      beforeSaved 18 (by decide) (by decide)⟩,fp⟩⟩⟩

private theorem finish (ha : admitted e m a) {first : State} (P : Post e m a first 20)
    (ok : result m a 0 first.mem.read8 ∧ Framed m a first.mem.read8)
    (past : Fragment e e.state first (pathTrace e m a ++
      [written e 13 (a.out+0),written e 14 (a.out+8),written e 15 (a.out+16),written e 16 (a.out+24),written e 17 (a.out+32),written e 18 (a.out+40),written e 19 (a.out+48)])) :
    Nonempty (Completed e m a) := by
  let before := (put first 0 0).advancePC
  have beforePC : before.pc = pcAt e 21 := advancePcAt (s := put first 0 0) P.pc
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
  have statusPath := fragmentStep (i := ⟨20, by decide⟩) ha.1 P.code P.running P.pc
    (by rfl) (by rfl) (show eval a.preset e.prog 20 first = before from movZStep e.prog first 0 0)
    (show event (instrs a.preset)[20]! first = quietEvent e 20 from
      Event.mk.injEq .. |>.mpr ⟨P.pc, P.stack, rfl, rfl⟩)
  apply returnProof ha before beforePC beforeSP beforeRunning status beforeSaved P.code P.float ok
  have h := fragmentAppend past statusPath
  rw [List.append_assoc] at h
  exact h

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨s13,pos,ep0,ep1,ep2,ep3,ep4,ep5,ep6,pre⟩ := prepare he ha
  have p13 : Post e m a s13 13 :=
    ⟨pos.pc,pos.frame.memory.symm ▸ ha.2.loaded,pos.frame.stack,pos.frame.running.trans ha.2.running,
      pos.frame.float,pos.frame.regs,by rw [pos.frame.memory];exact fun q hw => (ha.2.writePerm q hw).2⟩
  obtain ⟨l0,l1,l2,l3,l4,l5,l6⟩ := bounds he
  obtain ⟨st0,step0,k0,x0,w0⟩ := saveWord he ha (i := ⟨13,by decide⟩) p13 12 0 rfl (by decide) _ l0 ep0
  obtain ⟨st1,step1,k1,x1,w1⟩ := saveWord he ha (i := ⟨14,by decide⟩) step0 11 8 rfl (by decide) _ l1 (by rw [k0]; exact ep1)
  obtain ⟨st2,step2,k2,x2,w2⟩ := saveWord he ha (i := ⟨15,by decide⟩) step1 15 16 rfl (by decide) _ l2 (by rw [k1,k0]; exact ep2)
  obtain ⟨st3,step3,k3,x3,w3⟩ := saveWord he ha (i := ⟨16,by decide⟩) step2 14 24 rfl (by decide) _ l3 (by rw [k2,k1,k0]; exact ep3)
  obtain ⟨st4,step4,k4,x4,w4⟩ := saveWord he ha (i := ⟨17,by decide⟩) step3 9 32 rfl (by decide) _ l4 (by rw [k3,k2,k1,k0]; exact ep4)
  obtain ⟨st5,step5,k5,x5,w5⟩ := saveWord he ha (i := ⟨18,by decide⟩) step4 13 40 rfl (by decide) _ l5 (by rw [k4,k3,k2,k1,k0]; exact ep5)
  obtain ⟨first,P,_,x6,w6⟩ := saveWord he ha (i := ⟨19,by decide⟩) step5 10 48 rfl (by decide) _ l6 (by rw [k5,k4,k3,k2,k1,k0]; exact ep6)
  have init : Framed m a s13.mem.read8 := by rw [pos.frame.memory];exact fun q _ => ha.2.memory q
  have ok := publishAll he init x0 x1 x2 x3 x4 x5 x6
  have storePath := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6)
  apply finish ha P ok
  simpa only [List.cons_append,List.nil_append,Nat.add_zero] using fragmentAppend pre storePath
end Lantern.Proofs.ARM64.lantern_produce_bid_parts

import LanternProofs.NodeBodyItemStores
import LanternProofs.ARM64.lantern_node_body_item.Path

namespace Lantern.Proofs.ARM64.lantern_node_body_item

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.NodeBodyItem
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

private theorem storeStep (p : Program) (s : State) (src : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s 2 + off) 8 = true) :
    p.evalInst (.str .X64 (r src) (.Offset (r 2) off)) s =
      (s.setMem (s.mem.write64 (get s 2 + off) (get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 2)) + off) 8 = true at hc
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
  have hsize : e.prog.code.length = 296 := by
    rw [h.program, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.program, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 296 := hsize ▸ hi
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

private theorem saveWord (he : Entry m a) (ha : admitted e m a) {i : Fin 74}
    (h : Post e m a s i.val) (src d : Nat) (op : (instrs a.preset)[i.val]! = storeWord src d)
    (le : d+8 ≤ 24) (v : Nat) (lt : v < 2^64) (val : get s src = addr v) :
    ∃ t, Post e m a t (i.val+1) ∧ (∀ k, get t k = get s k) ∧
      Store s.mem.read8 t.mem.read8 (a.out+d) v ∧ Fragment e s t [written e i.val (a.out+d)] := by
  have ptr : get s 2 = addr a.out :=
    (h.regs _ (by decide)).trans (ha.2.argRegs 2 (by simp [argsList]))
  have loc : get s 2 + addr d = addr (a.out+d) := by rw [ptr];exact (BitVec.ofNat_add ..).symm
  have fit := outFit he le
  have perm : s.mem.canWrite (get s 2 + addr d) 8 = true := by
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
    change [DataAccess.mk true (get s 2 + addr d) 8] = _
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

def tailTrace (e : Env) (a : Args) (ok : Bool) :=
  if ok then [written e 67 a.out,written e 68 (a.out+8),written e 69 (a.out+16),quietEvent e 70] else [quietEvent e 72]

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  prefixTrace e m a ++ tailTrace e a (decide (Valid m a)) ++
  [quietEvent e (if Valid m a then 71 else 73)]

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  beforeReturn : State
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e m a)
  stackBeforeReturn : beforeReturn.sp = e.state.sp
  linkBeforeReturn : get beforeReturn 30 = ret e
  outcome : result m a (get final 0).toNat final.mem.read8
  frame : Framed m a final.mem.read8
  abi : machine.returned e final

private theorem returnProof (ha : admitted e m a) (before : State) (i : Fin 74) (k : Nat)
    (pc : i.val = if Valid m a then 71 else 73) (lt : k < 2^64)
    (op : (instrs a.preset)[i.val]! = retInst)
    (beforePC : before.pc = pcAt e i.val) (beforeSP : before.sp = e.state.sp)
    (beforeRunning : before.status = .Running) (status : get before 0 = addr k)
    (beforeSaved : ∀ k, 18 ≤ k → k ≤ 30 → get before k = get e.state k)
    (code : e.prog.CodeLoaded before.mem) (fp : floatingState before = floatingState e.state)
    (ok : result m a k before.mem.read8 ∧ Framed m a before.mem.read8)
    (past : Fragment e e.state before (prefixTrace e m a ++ tailTrace e a (decide (Valid m a)))) :
    Nonempty (Completed e m a) := by
  have link : get before 30 = ret e := beforeSaved 30 (by decide) (by decide)
  let final := before.setPC (ret e)
  have move : eval a.preset e.prog i.val before = final := by
    unfold eval
    rw [op]
    rw [retStep, link]
  have finalEvent : e.mkEvent (instrs a.preset)[i.val]! before = quietEvent e i.val := by
    rw [ha.1.event,op]
    exact Event.mk.injEq .. |>.mpr ⟨beforePC, beforeSP, rfl, rfl⟩
  have endWalk := DWalk.last (mkEv := e.mkEvent) beforeRunning
    (fetch ha.1 code (i := i) beforePC)
    (show isReturn (instrs a.preset)[i.val]! = true by rw [op];rfl)
    (show (eval a.preset e.prog i.val before).status = .Running from move.symm ▸ beforeRunning)
  change DWalk e.prog e.mkEvent 0 before (eval a.preset e.prog i.val before) [e.mkEvent (instrs a.preset)[i.val]! before] at endWalk
  rw [move, finalEvent] at endWalk
  have hpath := past _ _ endWalk
  have statusF : get final 0 = addr k := (getPc before 0 (ret e)).trans status
  refine ⟨⟨before,final,by rw [events,← pc];exact hpath,beforeSP,link,by rw [statusF,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt];exact ok.1,ok.2,
    ⟨⟨rfl,beforeSP,fun k lo hi => beforeSaved k (by omega) (by omega),
      beforeSaved 18 (by decide) (by decide)⟩,fp⟩⟩⟩

private theorem finish (ha : admitted e m a) (valid : Valid m a) {first : State} (P : Post e m a first 70)
    (ok : result m a 0 first.mem.read8 ∧ Framed m a first.mem.read8)
    (past : Fragment e e.state first (prefixTrace e m a ++ [written e 67 a.out,written e 68 (a.out+8),written e 69 (a.out+16)])) :
    Nonempty (Completed e m a) := by
  let before := (put first 0 0).advancePC
  have beforePC : before.pc = pcAt e 71 := advancePcAt (s := put first 0 0) P.pc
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
  have statusPath := fragmentStep (i := ⟨70, by decide⟩) ha.1 P.code P.running P.pc
    (by rfl) (by rfl) (show eval a.preset e.prog 70 first = before from movZStep e.prog first 0 0)
    (show event (instrs a.preset)[70]! first = quietEvent e 70 from
      Event.mk.injEq .. |>.mpr ⟨P.pc, P.stack, rfl, rfl⟩)
  apply returnProof ha before ⟨71,by decide⟩ 0 (by rw [ite_eq_left valid]) (by decide) rfl beforePC beforeSP beforeRunning status beforeSaved P.code P.float ok
  have h := fragmentAppend past statusPath
  rw [List.append_assoc] at h
  rw [decide_eq_true valid]
  exact h



theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨s,pre,H⟩ := prepare he ha
  rcases H with ⟨valid,pos,vc,v0,v1⟩|⟨invalid,pos⟩
  · have p67 : Post e m a s 67 :=
      ⟨pos.pc,pos.frame.memory.symm ▸ ha.2.loaded,pos.frame.stack,pos.frame.running.trans ha.2.running,
        pos.frame.float,pos.frame.regs,by rw [pos.frame.memory];exact fun q hw => (ha.2.writePerm q hw).2⟩
    obtain ⟨hc,h0,h1,_⟩ := bounds he valid
    obtain ⟨s68,p68,k67,x0,w67⟩ := saveWord he ha (i := ⟨67,by decide⟩) p67 14 0
      rfl (by decide) _ hc vc
    obtain ⟨s69,p69,k68,x1,w68⟩ := saveWord he ha (i := ⟨68,by decide⟩) p68 10 8
      rfl (by decide) _ h0 (by rw [k67,v0])
    obtain ⟨s70,p70,_,x2,w69⟩ := saveWord he ha (i := ⟨69,by decide⟩) p69 9 16
      rfl (by decide) _ h1 (by rw [k68,k67,v1])
    have init : Framed m a s.mem.read8 := by rw [pos.frame.memory];exact fun q _ => ha.2.memory q
    apply finish ha valid p70 (publishAll he valid init x0 x1 x2)
    exact fragmentAppend pre (fragmentAppend w67 (fragmentAppend w68 w69))
  · let t := (put s 0 (addr failure)).advancePC
    have pt : At e t 73 := (pos.write (d := 0) (by decide) _).next
    have w := quietStep (i := ⟨72,by decide⟩) ha pos.frame pos.pc rfl rfl
      (show eval a.preset e.prog 72 s = t from badStep ..) ⟨rfl,rfl⟩
    have same : t.mem.read8 = m := by rw [pt.frame.memory];exact funext ha.2.memory
    apply returnProof ha t ⟨73,by decide⟩ failure (by rw [ite_eq_right invalid]) (by decide) rfl
      pt.pc pt.frame.stack (pt.frame.running.trans ha.2.running)
      ((getNext (put s 0 (addr failure)) 0).trans (getPutSame _ _ _ (by decide)))
      (fun j lo hi => pt.frame.regs j (Or.inr ⟨lo,hi⟩)) (pt.frame.memory.symm ▸ ha.2.loaded)
      pt.frame.float ⟨rejected invalid same,by rw [same];exact fun _ _ => rfl⟩
    rw [decide_eq_false invalid]
    exact fragmentAppend pre w

end Lantern.Proofs.ARM64.lantern_node_body_item

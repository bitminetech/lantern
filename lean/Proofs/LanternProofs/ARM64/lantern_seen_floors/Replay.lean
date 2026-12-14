import LanternProofs.SeenFloorsStores
import LanternProofs.ARM64.lantern_seen_floors.Body

namespace Lantern.Proofs.ARM64.lantern_seen_floors

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.SeenFloors
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

private theorem floorSub {x k : Nat} (lt : x < 2^64) (ge : k ≤ x) :
    addr x - addr k = addr (x-k) := by
  apply BitVec.eq_of_toNat_eq
  have h : (addr k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have g : (addr x).toNat = x := Nat.mod_eq_of_lt lt
  rw [BitVec.toNat_sub_of_le (by change (addr k).toNat ≤ (addr x).toNat;rw [h,g];exact ge),
    g,h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem hsStep (p : Program) (s : State) :
    p.evalInst (.bCond .CS 8) s =
      if s.pstate.c = true then s.setPC (s.pc + 8) else s.advancePC := by
  simp [Program.evalInst,execInstWithSvc,ConditionHolds]
  rfl

private theorem sub20 (p : Program) (s : State) :
    p.evalInst (immOp .SUBS 11 14 1) s =
      ((put s 11 (get s 14 - 1)).setPState (AddWithCarry64 (get s 14) (~~~1) true).2).advancePC := by
  change ((put s 11 (AddWithCarry64 (get s 14) (~~~1) true).1).setPState _).advancePC = _
  rw [subResult]
  rfl

def clampSync (e : Env) (x : Nat) :=
  [quietEvent e 20,quietEvent e 21] ++ (if 1 ≤ x then [] else [quietEvent e 22])

theorem floorSync (ha : admitted e m a) (pos : At e s 20) (x : Nat) (lt : x < 2^64)
    (val : get s 14 = addr x) :
    ∃ t, At e t 23 ∧ get t 11 = addr (x-1) ∧ get t 14 = get s 14 ∧
      Fragment e s t (clampSync e x) := by
  let t := ((put s 11 (get s 14 - 1)).setPState (AddWithCarry64 (get s 14) (~~~1) true).2).advancePC
  have T : At e t 21 := ((pos.write (d := 11) (by decide) _).flags _).next
  have sub := quietStep (i := ⟨20,by decide⟩) ha pos.frame pos.pc rfl rfl
    (show eval a.preset e.prog 20 s = t from sub20 ..) ⟨rfl,rfl⟩
  have cf : t.pstate.c = true ↔ 1 ≤ x := by
    change (AddWithCarry64 (get s 14) (~~~1) true).2.c = true ↔ _
    rw [subC,val,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
    rfl
  have keep : get t 14 = get s 14 :=
    getPutOther s 14 11 _ (by decide)
  unfold clampSync
  by_cases ge : 1 ≤ x
  · have w := quietStep (i := ⟨21,by decide⟩) (t := t.setPC (t.pc + 8)) ha T.frame T.pc rfl rfl
      (by rw [show eval a.preset e.prog 21 t = _ from hsStep ..,ite_eq_left (cf.mpr ge)]) ⟨rfl,rfl⟩
    rw [ite_eq_left ge]
    refine ⟨_,T.forward 8 (by decide),?_,keep,?_⟩
    · change get (put s 11 (get s 14 - 1)) 11 = _
      rw [getPutSame _ _ _ (by decide),val]
      exact floorSub lt ge
    · simpa only [List.cons_append,List.nil_append] using fragmentAppend sub w
  · have w := quietStep (i := ⟨21,by decide⟩) (t := t.advancePC) ha T.frame T.pc rfl rfl
      (by rw [show eval a.preset e.prog 21 t = _ from hsStep ..,ite_eq_right (fun h => ge (cf.mp h))]) ⟨rfl,rfl⟩
    have U : At e t.advancePC 22 := T.next
    have z := quietStep (i := ⟨22,by decide⟩) ha U.frame U.pc rfl rfl
      (show eval a.preset e.prog 22 t.advancePC = _ from movZStep _ _ 11 0) ⟨rfl,rfl⟩
    rw [show (0 : BitVec 16).zeroExtend 64 = (0 : Word) from rfl] at z
    rw [ite_eq_right ge,Nat.sub_eq_zero_of_le (by omega : x ≤ 1)]
    refine ⟨_,(U.write (d := 11) (by decide) 0).next,getPutSame _ _ _ (by decide),?_,?_⟩
    · exact (getPutOther t.advancePC 14 11 0 (by decide)).trans keep
    · simpa only [List.cons_append,List.nil_append] using fragmentAppend sub (fragmentAppend w z)

private theorem sub24 (p : Program) (s : State) :
    p.evalInst (immOp .SUBS 12 12 3) s =
      ((put s 12 (get s 12 - 3)).setPState (AddWithCarry64 (get s 12) (~~~3) true).2).advancePC := by
  change ((put s 12 (AddWithCarry64 (get s 12) (~~~3) true).1).setPState _).advancePC = _
  rw [subResult]
  rfl

def clampEpoch (e : Env) (x : Nat) :=
  [quietEvent e 24,quietEvent e 25] ++ (if 3 ≤ x then [] else [quietEvent e 26])

theorem floorEpoch (ha : admitted e m a) (pos : At e s 24) (x : Nat) (lt : x < 2^64)
    (val : get s 12 = addr x) :
    ∃ t, At e t 27 ∧ get t 12 = addr (x-3) ∧ get t 11 = get s 11 ∧
      Fragment e s t (clampEpoch e x) := by
  let t := ((put s 12 (get s 12 - 3)).setPState (AddWithCarry64 (get s 12) (~~~3) true).2).advancePC
  have T : At e t 25 := ((pos.write (d := 12) (by decide) _).flags _).next
  have sub := quietStep (i := ⟨24,by decide⟩) ha pos.frame pos.pc rfl rfl
    (show eval a.preset e.prog 24 s = t from sub24 ..) ⟨rfl,rfl⟩
  have cf : t.pstate.c = true ↔ 3 ≤ x := by
    change (AddWithCarry64 (get s 12) (~~~3) true).2.c = true ↔ _
    rw [subC,val,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
    rfl
  have keep : get t 11 = get s 11 :=
    getPutOther s 11 12 _ (by decide)
  unfold clampEpoch
  by_cases ge : 3 ≤ x
  · have w := quietStep (i := ⟨25,by decide⟩) (t := t.setPC (t.pc + 8)) ha T.frame T.pc rfl rfl
      (by rw [show eval a.preset e.prog 25 t = _ from hsStep ..,ite_eq_left (cf.mpr ge)]) ⟨rfl,rfl⟩
    rw [ite_eq_left ge]
    refine ⟨_,T.forward 8 (by decide),?_,keep,?_⟩
    · change get (put s 12 (get s 12 - 3)) 12 = _
      rw [getPutSame _ _ _ (by decide),val]
      exact floorSub lt ge
    · simpa only [List.cons_append,List.nil_append] using fragmentAppend sub w
  · have w := quietStep (i := ⟨25,by decide⟩) (t := t.advancePC) ha T.frame T.pc rfl rfl
      (by rw [show eval a.preset e.prog 25 t = _ from hsStep ..,ite_eq_right (fun h => ge (cf.mp h))]) ⟨rfl,rfl⟩
    have U : At e t.advancePC 26 := T.next
    have z := quietStep (i := ⟨26,by decide⟩) ha U.frame U.pc rfl rfl
      (show eval a.preset e.prog 26 t.advancePC = _ from movZStep _ _ 12 0) ⟨rfl,rfl⟩
    rw [show (0 : BitVec 16).zeroExtend 64 = (0 : Word) from rfl] at z
    rw [ite_eq_right ge,Nat.sub_eq_zero_of_le (by omega : x ≤ 3)]
    refine ⟨_,(U.write (d := 12) (by decide) 0).next,getPutSame _ _ _ (by decide),?_,?_⟩
    · exact (getPutOther t.advancePC 11 12 0 (by decide)).trans keep
    · simpa only [List.cons_append,List.nil_append] using fragmentAppend sub (fragmentAppend w z)


def syncTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) := clampSync e (slot m a)
def epochTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 23] ++ clampEpoch e (epoch m a)
def finalTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [readEvent e 27 (a.timeView+56),quietEvent e 28,quietEvent e 29,quietEvent e 30] ++
    if high m a = 0 then [] else [quietEvent e 31]

theorem epochPart (ha : admitted e m a) (p23 : At e s 23) (val : get s 14 = addr (slot m a)) :
    ∃ t, At e t 27 ∧ get t 12 = addr (firstEpoch m a) ∧ get t 11 = get s 11 ∧
      Fragment e s t (epochTrace e m a) := by
  let b := (put s 12 (addr (epoch m a))).advancePC
  have sem : eval a.preset e.prog 23 s = b := by
    unfold b
    rw [← epochWord,← val]
    change e.prog.evalInst (epochShift a.preset) s = _
    cases a.preset <;> rfl
  have B : At e b 24 := (p23.write (d := 12) (by decide) _).next
  have w := quietStep (i := ⟨23,by decide⟩) ha p23.frame p23.pc rfl rfl sem ⟨rfl,rfl⟩
  obtain ⟨t,T,f,k,u⟩ := floorEpoch ha B _ (epochLt m a) (getPutSame _ _ _ (by decide))
  exact ⟨t,T,f,k.trans (getPutOther s 11 12 (addr (epoch m a)) (by decide)),fragmentAppend w u⟩

private theorem branch30 (p : Program) (s : State) :
    p.evalInst (.cbz .W64 false (r 9) 8) s =
      if get s 9 = 0 then s.setPC (s.pc + 8) else s.advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq]

private theorem maxStep (p : Program) (s : State) :
    p.evalInst maximum s = (put s 10 (-1)).advancePC := by rfl

theorem finalPart (he : Entry m a) (ha : admitted e m a) (p27 : At e s 27) :
    ∃ t, At e t 32 ∧ get t 10 = addr (finalized m a) ∧
      get t 12 = get s 12 ∧ get t 11 = get s 11 ∧ Fragment e s t (finalTrace e m a) := by
  let s28 := (put s 9 (finalWord m a)).advancePC
  have p28 : At e s28 28 := (p27.write (d := 9) (by decide) _).next
  have w27 : Fragment e s s28 [readEvent e 27 (a.timeView+56)] :=
    readWordStep (i := ⟨27,by decide⟩) ha p27 rfl
      (readPerm ha (off := 0) (finalFit he) (by decide) (fun _ hw => .inr (.inr hw)))
  have val28 : get s28 9 = finalWord m a := getPutSame _ _ _ (by decide)
  let s29 := (put s28 10 (finalWord m a <<< shift a.preset)).advancePC
  have sem28 : eval a.preset e.prog 28 s28 = s29 := by
    unfold s29
    rw [← val28]
    change e.prog.evalInst (scale a.preset) s28 = _
    cases a.preset <;> rfl
  have p29 : At e s29 29 := (p28.write (d := 10) (by decide) _).next
  have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl sem28 ⟨rfl,rfl⟩
  have val29 : get s29 9 = finalWord m a := (getPutOther s28 9 10 (finalWord m a <<< shift a.preset) (by decide)).trans val28
  let s30 := (put s29 9 (high m a)).advancePC
  have sem29 : eval a.preset e.prog 29 s29 = s30 := by
    unfold s30 high
    rw [← val29]
    change e.prog.evalInst (limit a.preset) s29 = _
    cases a.preset <;> rfl
  have p30 : At e s30 30 := (p29.write (d := 9) (by decide) _).next
  have w29 := quietStep (i := ⟨29,by decide⟩) ha p29.frame p29.pc rfl rfl sem29 ⟨rfl,rfl⟩
  have pre := fragmentAppend w27 (fragmentAppend w28 w29)
  have hi : get s30 9 = high m a := getPutSame _ _ _ (by decide)
  have k (d : Nat) (d9 : BitVec.ofNat 5 d ≠ 9) (d10 : BitVec.ofNat 5 d ≠ 10) : get s30 d = get s d :=
    (getPutOther s29 d 9 _ d9).trans ((getPutOther s28 d 10 _ d10).trans (getPutOther s d 9 _ d9))
  unfold finalTrace
  rw [← finalEq]
  by_cases z : high m a = 0
  · have w30 := quietStep (i := ⟨30,by decide⟩) (t := s30.setPC (s30.pc+8)) ha p30.frame p30.pc rfl rfl
      (by rw [show eval a.preset e.prog 30 s30 = _ from branch30 ..,hi,ite_eq_left z]) ⟨rfl,rfl⟩
    rw [ite_eq_left z,ite_eq_left z]
    refine ⟨_,p30.forward 8 (by decide),?_,k _ (by decide) (by decide),k _ (by decide) (by decide),?_⟩
    · exact (getPutOther s29 10 9 (high m a) (by decide)).trans (getPutSame s28 10 (finalWord m a <<< shift a.preset) (by decide))
    · simpa only [List.cons_append,List.nil_append] using fragmentAppend pre w30
  · have w30 := quietStep (i := ⟨30,by decide⟩) (t := s30.advancePC) ha p30.frame p30.pc rfl rfl
      (by rw [show eval a.preset e.prog 30 s30 = _ from branch30 ..,hi,ite_eq_right z]) ⟨rfl,rfl⟩
    have p31 : At e s30.advancePC 31 := p30.next
    have w31 := quietStep (i := ⟨31,by decide⟩) ha p31.frame p31.pc rfl rfl
      (show eval a.preset e.prog 31 s30.advancePC = (put s30.advancePC 10 (-1)).advancePC from maxStep e.prog s30.advancePC) ⟨rfl,rfl⟩
    rw [ite_eq_right z,ite_eq_right z]
    refine ⟨_,(p31.write (d := 10) (by decide) (-1)).next,(getNext (put s30.advancePC 10 (-1)) 10).trans (getPutSame s30.advancePC 10 (-1) (by decide)),?_,?_,?_⟩
    · exact (getNext (put s30.advancePC 10 (-1)) 12).trans <|
        (getPutOther s30.advancePC 12 10 (-1) (by decide)).trans <|
        (getNext s30 12).trans (k 12 (by decide) (by decide))
    · exact (getNext (put s30.advancePC 10 (-1)) 11).trans <|
        (getPutOther s30.advancePC 11 10 (-1) (by decide)).trans <|
        (getNext s30 11).trans (k 11 (by decide) (by decide))
    · simpa only [List.cons_append,List.nil_append] using fragmentAppend pre (fragmentAppend w30 w31)

def prefixTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  bodyTrace e m a ++ syncTrace e m a ++ epochTrace e m a ++ finalTrace e m a

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 32 ∧ get t 12 = addr (firstEpoch m a) ∧ get t 11 = addr (firstSync m a) ∧
      get t 10 = addr (finalized m a) ∧ Fragment e e.state t (prefixTrace e m a) := by
  obtain ⟨s,h,v,w⟩ := executeBody e m a he ha
  obtain ⟨b,B,sy,k,u⟩ := floorSync ha h _ (slot_fits m a) v
  obtain ⟨c,C,ep,j,z⟩ := epochPart ha B (k.trans v)
  obtain ⟨d,D,f,l,r,y⟩ := finalPart he ha C
  exact ⟨d,D,l.trans ep,r.trans (j.trans sy),f,fragmentAppend (fragmentAppend (fragmentAppend w u) z) y⟩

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
  have hsize : e.prog.code.length = 148 := by
    rw [h.program, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.program, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 148 := hsize ▸ hi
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

private theorem saveWord (he : Entry m a) (ha : admitted e m a) {i : Fin 37}
    (h : Post e m a s i.val) (src d : Nat) (op : (instrs a.preset)[i.val]! = storeWord src d)
    (le : d+8 ≤ 24) (v : Nat) (lt : v < 2^64) (val : get s src = addr v) :
    ∃ t, Post e m a t (i.val+1) ∧ (∀ k, get t k = get s k) ∧
      Store s.mem.read8 t.mem.read8 (a.out+d) v ∧ Fragment e s t [written e i.val (a.out+d)] := by
  have ptr : get s 1 = addr a.out :=
    (h.regs _ (by decide)).trans (ha.2.argRegs 1 (by simp [argsList]))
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
  prefixTrace e m a ++ [written e 32 a.out,written e 33 (a.out+8),written e 34 (a.out+16),
    quietEvent e 35,quietEvent e 36]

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
    (beforePC : before.pc = pcAt e 36) (beforeSP : before.sp = e.state.sp)
    (beforeRunning : before.status = .Running) (status : get before 0 = 0)
    (beforeSaved : ∀ k, 18 ≤ k → k ≤ 30 → get before k = get e.state k)
    (code : e.prog.CodeLoaded before.mem) (fp : floatingState before = floatingState e.state)
    (ok : result m a 0 before.mem.read8 ∧ Framed m a before.mem.read8)
    (past : Fragment e e.state before (prefixTrace e m a ++
      [written e 32 a.out,written e 33 (a.out+8),written e 34 (a.out+16),quietEvent e 35])) :
    Nonempty (Completed e m a) := by
  have link : get before 30 = ret e := beforeSaved 30 (by decide) (by decide)
  let final := before.setPC (ret e)
  have move : eval a.preset e.prog 36 before = final := by
    change e.prog.evalInst retInst before = final
    rw [retStep, link]
  have finalEvent : e.mkEvent (instrs a.preset)[36]! before = quietEvent e 36 := by
    rw [ha.1.event]
    exact Event.mk.injEq .. |>.mpr ⟨beforePC, beforeSP, rfl, rfl⟩
  have endWalk := DWalk.last (mkEv := e.mkEvent) beforeRunning
    (fetch ha.1 code (i := ⟨36, by decide⟩) beforePC)
    (show isReturn (instrs a.preset)[36]! = true from rfl)
    (show (eval a.preset e.prog 36 before).status = .Running from move.symm ▸ beforeRunning)
  change DWalk e.prog e.mkEvent 0 before (eval a.preset e.prog 36 before) [e.mkEvent (instrs a.preset)[36]! before] at endWalk
  rw [move, finalEvent] at endWalk
  have hpath := past _ _ endWalk
  have statusF : get final 0 = 0 := (getPc before 0 (ret e)).trans status
  refine ⟨⟨before,final,by rw [events];rw [List.append_assoc] at hpath;exact hpath,beforeSP,link,by rw [statusF];exact ok.1,ok.2,
    ⟨⟨rfl,beforeSP,fun k lo hi => beforeSaved k (by omega) (by omega),
      beforeSaved 18 (by decide) (by decide)⟩,fp⟩⟩⟩

private theorem finish (ha : admitted e m a) {first : State} (P : Post e m a first 35)
    (ok : result m a 0 first.mem.read8 ∧ Framed m a first.mem.read8)
    (past : Fragment e e.state first (prefixTrace e m a ++
      [written e 32 a.out,written e 33 (a.out+8),written e 34 (a.out+16)])) :
    Nonempty (Completed e m a) := by
  let before := (put first 0 0).advancePC
  have beforePC : before.pc = pcAt e 36 := advancePcAt (s := put first 0 0) P.pc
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
  have statusPath := fragmentStep (i := ⟨35, by decide⟩) ha.1 P.code P.running P.pc
    (by rfl) (by rfl) (show eval a.preset e.prog 35 first = before from movZStep e.prog first 0 0)
    (show event (instrs a.preset)[35]! first = quietEvent e 35 from
      Event.mk.injEq .. |>.mpr ⟨P.pc, P.stack, rfl, rfl⟩)
  apply returnProof ha before beforePC beforeSP beforeRunning status beforeSaved P.code P.float ok
  have h := fragmentAppend past statusPath
  rw [List.append_assoc] at h
  exact h

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨s32,pos,ep,sy,fin,pre⟩ := prepare he ha
  have p32 : Post e m a s32 32 :=
    ⟨pos.pc,pos.frame.memory.symm ▸ ha.2.loaded,pos.frame.stack,pos.frame.running.trans ha.2.running,
      pos.frame.float,pos.frame.regs,by rw [pos.frame.memory];exact fun q hw => (ha.2.writePerm q hw).2⟩
  obtain ⟨l,g,h⟩ := floorBounds m a
  obtain ⟨s33,p33,k33,x,w32⟩ := saveWord he ha (i := ⟨32,by decide⟩) p32 12 0 rfl (by decide) _ l ep
  obtain ⟨s34,p34,k34,y,w33⟩ := saveWord he ha (i := ⟨33,by decide⟩) p33 11 8 rfl (by decide) _ g
    (by rw [k33,sy])
  obtain ⟨first,P,k35,z,w34⟩ := saveWord he ha (i := ⟨34,by decide⟩) p34 10 16 rfl (by decide) _ h
    (by rw [k34,k33,fin])
  have init : Framed m a s32.mem.read8 := by rw [pos.frame.memory];exact fun q _ => ha.2.memory q
  have ok := publishAll he init x y z
  have storePath := fragmentAppend w32 (fragmentAppend w33 w34)
  apply finish ha P ok
  simpa only [List.cons_append,List.nil_append,Nat.add_zero] using fragmentAppend pre storePath
end Lantern.Proofs.ARM64.lantern_seen_floors

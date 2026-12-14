import LanternProofs.SeenFloorsStores
import LanternProofs.X86_64.lantern_seen_floors.Body

namespace Lantern.Proofs.X86_64.lantern_seen_floors

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.SeenFloors
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

theorem movStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (copyReg d r) s = next (put s d (get s r)) 3 := by
  rw [step_mov_reg_reg _ _ _ h, getReg_q, show Value.writeView .q (get s d) (get s r) = get s r from rfl]

theorem subImmStep (s : Cpu) (d : GPR) (k : Word) (h : Live s) :
    step (binImm .sub d k) s = subResult s d k 4 := by
  rw [step_sub_reg_imm _ _ _ h, getReg_q]
  simp [subResult, Flags.subResult, Value.writeView]

def shifted (s : Cpu) (kind : ShiftKind) (reg : GPR) (count : Nat) (value : Val) : Cpu :=
  next { put s reg value with
    flags := Flags.shiftFlags kind .q (s.regs.get reg) value count
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4

theorem scaleStep (p : Preset) (s : Cpu) (h : Live s) :
    step (shiftOp p .rax .shl) s = shifted s .shl .rax (shift p) (s.regs.get .rax <<< shift p) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (shift p)) = shift p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (shift p)) ≠ 0 := by cases p <;> decide
  rw [shiftOp, ite_eq_right (by decide : ¬false = true), step_shift_reg_nonzero .shl .q .rax _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitStep (p : Preset) (s : Cpu) (h : Live s) :
    step (shiftOp p .rcx .shr true) s =
    shifted s .shr .rcx (64 - shift p) (s.regs.get .rcx >>> (64 - shift p)) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (64 - shift p)) = 64 - shift p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (64 - shift p)) ≠ 0 := by cases p <;> decide
  rw [shiftOp, ite_eq_left rfl, step_shift_reg_nonzero .shr .q .rcx _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

theorem limitZF (s : Cpu) (p : Preset) (word : Val) :
    (shifted s .shr .rcx (64 - shift p) word).flags.zf = (word == 0) := by
  dsimp only [shifted, Flags.shiftFlags, Flags.fromResult, Value.isZero]
  rw [trunc_q]

theorem statusMaxStep (s : Cpu) (h : Live s) :
    step statusMax s = next (put s .rax (-1)) 7 := by
  simp [statusMax, step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, trunc_q]
theorem epochStep (p : Preset) (s : Cpu) (h : Live s) :
    step (shiftOp p .rdx .shr) s = shifted s .shr .rdx (shift p) (s.regs.get .rdx >>> shift p) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 (shift p)) = shift p := by cases p <;> decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 (shift p)) ≠ 0 := by cases p <;> decide
  rw [shiftOp, ite_eq_right (by decide : ¬false = true), step_shift_reg_nonzero .shr .q .rdx _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl


theorem At.shiftedAt {i : Nat} (p : At e s i) (kind : ShiftKind) {r : GPR} (hd : ¬kept r)
    (k : Nat) (v : Val) : At e (shifted s kind r k v) (i+4) :=
  (((p.write hd v).flags (f := Flags.shiftFlags kind .q (get s r) v k
    (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
    (s.oracle.bits (s.oracle.cursor+2)) s.flags) rfl).oracle
    {s.oracle with cursor := s.oracle.cursor+3}).next 4

private theorem floorSub {x k : Nat} (lt : x < 2^64) (ge : k ≤ x) :
    addr x - addr k = addr (x-k) := by
  apply BitVec.eq_of_toNat_eq
  have h : (addr k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have g : (addr x).toNat = x := Nat.mod_eq_of_lt lt
  rw [BitVec.toNat_sub_of_le (by change (addr k).toNat ≤ (addr x).toNat;rw [h,g];exact ge),
    g,h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]


def clampSync (x : Nat) := [71,75] ++ if 1 ≤ x then [] else [77]

theorem floorSync (ha : admitted e m a) (pos : At e s 71) (x : Nat) (lt : x < 2^64)
    (val : get s .r9 = addr x) :
    ∃ t, At e t 80 ∧ get t .r9 = addr (x-1) ∧ get t .rdx = get s .rdx ∧
      Fragment a.preset e s t (clampSync x) [] := by
  let b := subResult s .r9 1 4
  have B : At e b 75 := pos.sub (by simp [kept, sysvCalleeSaved]) _ _
  have w := single (acs := []) (i := binImm .sub .r9 1) ha pos rfl (by decide)
    (subImmStep _ _ _ pos.frame.live) rfl ⟨rfl,rfl⟩
  have cf : Cc.ae.eval b.flags = decide (1 ≤ x) := by
    change (!Cc.b.eval (Flags.sub .q (get s .r9) 1 s.flags)) = _
    rw [carryFlag,val,show (addr x).toNat = x from Nat.mod_eq_of_lt lt]
    rw [show (1 : Word).toNat = 1 from rfl]
    by_cases h : 1 ≤ x
    · rw [decide_eq_false (Nat.not_lt.mpr h),decide_eq_true h];rfl
    · rw [decide_eq_true (Nat.lt_of_not_ge h),decide_eq_false h];rfl
  have br := branchTo (c := .ae) (target := 80) ha B 3 (by decide) (by decide)
  have saved : get b .rdx = get s .rdx := by
    rw [show b = subResult s .r9 1 4 from rfl, readSub,readPutOther _ _ _ _ (by decide)]
  unfold clampSync
  by_cases ge : 1 ≤ x
  · rw [ite_eq_left ge]
    have stepB : step (branch .ae 3) b = {b with rip := e.base + addr 80} := by
      rw [br,cf,decide_eq_true ge]; rfl
    have u := single (acs := []) (i := branch .ae 3) ha B rfl (by decide) stepB rfl ⟨rfl,rfl⟩
    refine ⟨_,B.jump 80,?_,saved,w.append u⟩
    change get (subResult s .r9 1 4) .r9 = _
    rw [readSub,readPutSame,val]
    exact floorSub lt ge
  · rw [ite_eq_right ge]
    have stepB : step (branch .ae 3) b = next b 2 := by rw [br,cf,decide_eq_false ge]; rfl
    have u := single (acs := []) (i := branch .ae 3) ha B rfl (by decide) stepB rfl ⟨rfl,rfl⟩
    have C : At e (next b 2) 77 := B.next 2
    have v := single (acs := []) (i := clear .r9) ha C rfl (by decide)
      (clearStep _ _ C.frame.live) rfl ⟨rfl,rfl⟩
    refine ⟨_,C.clear (d := .r9) (by simp [kept,sysvCalleeSaved]),?_,?_,(w.append u).append v⟩
    · change get (put (next b 2) .r9 0) .r9 = _
      rw [readPutSame,show x-1 = 0 by omega]; rfl
    · change get (put (next b 2) .r9 0) .rdx = _
      rw [readPutOther _ _ _ _ (by decide),readNext,saved]

def clampEpoch (x : Nat) := [84,88] ++ if 3 ≤ x then [] else [90]

theorem floorEpoch (ha : admitted e m a) (pos : At e s 84) (x : Nat) (lt : x < 2^64)
    (val : get s .rdx = addr x) :
    ∃ t, At e t 92 ∧ get t .rdx = addr (x-3) ∧ get t .r9 = get s .r9 ∧
      Fragment a.preset e s t (clampEpoch x) [] := by
  let b := subResult s .rdx 3 4
  have B : At e b 88 := pos.sub (by simp [kept, sysvCalleeSaved]) _ _
  have w := single (acs := []) (i := binImm .sub .rdx 3) ha pos rfl (by decide)
    (subImmStep _ _ _ pos.frame.live) rfl ⟨rfl,rfl⟩
  have cf : Cc.ae.eval b.flags = decide (3 ≤ x) := by
    change (!Cc.b.eval (Flags.sub .q (get s .rdx) 3 s.flags)) = _
    rw [carryFlag,val,show (addr x).toNat = x from Nat.mod_eq_of_lt lt]
    rw [show (3 : Word).toNat = 3 from rfl]
    by_cases h : 3 ≤ x
    · rw [decide_eq_false (Nat.not_lt.mpr h),decide_eq_true h];rfl
    · rw [decide_eq_true (Nat.lt_of_not_ge h),decide_eq_false h];rfl
  have br := branchTo (c := .ae) (target := 92) ha B 2 (by decide) (by decide)
  have saved : get b .r9 = get s .r9 := by
    rw [show b = subResult s .rdx 3 4 from rfl, readSub,readPutOther _ _ _ _ (by decide)]
  unfold clampEpoch
  by_cases ge : 3 ≤ x
  · rw [ite_eq_left ge]
    have stepB : step (branch .ae 2) b = {b with rip := e.base + addr 92} := by
      rw [br,cf,decide_eq_true ge]; rfl
    have u := single (acs := []) (i := branch .ae 2) ha B rfl (by decide) stepB rfl ⟨rfl,rfl⟩
    refine ⟨_,B.jump 92,?_,saved,w.append u⟩
    change get (subResult s .rdx 3 4) .rdx = _
    rw [readSub,readPutSame,val]
    exact floorSub lt ge
  · rw [ite_eq_right ge]
    have stepB : step (branch .ae 2) b = next b 2 := by rw [br,cf,decide_eq_false ge]; rfl
    have u := single (acs := []) (i := branch .ae 2) ha B rfl (by decide) stepB rfl ⟨rfl,rfl⟩
    have C : At e (next b 2) 90 := B.next 2
    have v := single (acs := []) (i := zero .rdx) ha C rfl (by decide)
      (zeroStep _ _ C.frame.live) rfl ⟨rfl,rfl⟩
    refine ⟨_,C.zero (d := .rdx) (by simp [kept,sysvCalleeSaved]),?_,?_,(w.append u).append v⟩
    · change get (put (next b 2) .rdx 0) .rdx = _
      rw [readPutSame,show x-3 = 0 by omega]; rfl
    · change get (put (next b 2) .rdx 0) .r9 = _
      rw [readPutOther _ _ _ _ (by decide),readNext,saved]
private theorem viewWord {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cpu} (fr : Frame e.cpu s) (view : get s .rdi = addr a.timeView) (off : Nat)
    (fit : Fits (a.timeView + off) 8) :
    s.mem.readSize .q (get s .rdi + addr off) = addr (u64At m (a.timeView+off)) := by
  rw [view, ← show addr (a.timeView+off) = addr a.timeView + addr off from BitVec.ofNat_add .., fr.memory]
  exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit

private theorem viewRead (s : Cpu) (r : GPR) (off bytes : Nat) :
    accessOf (load r (addr off) bytes) s = [⟨false, get s .rdi + addr off, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, fromView, Size.bytes, get]


def lastRows (m : Memory) (a : Args) : List Nat :=
  [92,96,99,103,107] ++ if high m a = 0 then [] else [109]

def finalRead (a : Args) : DataAccess := ⟨false, addr (a.timeView+56), 8⟩

theorem finalPart (he : Entry m a) (ha : admitted e m a) (pos : At e s 92) :
    ∃ t, At e t 116 ∧ get t .rax = addr (finalized m a) ∧ get t .rdx = get s .rdx ∧
      get t .r9 = get s .r9 ∧ Fragment a.preset e s t (lastRows m a) [finalRead a] := by
  have ptr : get s .rdi = addr a.timeView :=
    (pos.frame.regs _ (Or.inr (Or.inr (Or.inl rfl)))).trans (ha.2.argValues 0 (by simp [argsList]))
  have val := viewWord ha pos.frame ptr 56 (finalFit he)
  let b := next (put s .rax (finalWord m a)) 4
  have B : At e b 96 := (pos.write (d := .rax) (by simp [kept,sysvCalleeSaved]) _).next 4
  have stepA : step (load .rax (addr 56) 4) s = b := by rw [loadStep _ _ _ _ pos.frame.live,val];rfl
  have obs : accessOf (load .rax (addr 56) 4) s = [finalRead a] := by
    rw [viewRead,ptr,← show addr (a.timeView+56) = addr a.timeView + addr 56 from BitVec.ofNat_add ..]
    rfl
  have w := single (i := load .rax (addr 56) 4) ha pos rfl (by decide) stepA obs ⟨rfl,rfl⟩
  let c := next (put b .rcx (get b .rax)) 3
  have C : At e c 99 := (B.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have u := single (acs := []) (i := copyReg .rcx .rax) ha B rfl (by decide)
    (movStep _ _ _ B.frame.live) rfl ⟨rfl,rfl⟩
  have bv : get b .rax = finalWord m a := readPutSame s .rax (finalWord m a)
  have cv : get c .rax = finalWord m a := by unfold c;rw [readNext,readPutOther _ _ _ _ (by decide),bv]
  let d := shifted c .shl .rax (shift a.preset) (finalWord m a <<< shift a.preset)
  have D : At e d 103 := C.shiftedAt _ (by simp [kept,sysvCalleeSaved]) _ _
  have sc : step (shiftOp a.preset .rax .shl) c = d := by
    rw [scaleStep _ _ C.frame.live,show c.regs.get .rax = finalWord m a from cv]
  have v := single (acs := []) (i := shiftOp a.preset .rax .shl) ha C rfl (by change 99 + 4 ≤ 130; decide) sc rfl ⟨rfl,rfl⟩
  have dv : get d .rcx = finalWord m a := by
    change get (put c .rax (finalWord m a <<< shift a.preset)) .rcx = _
    rw [readPutOther _ _ _ _ (by decide)]
    unfold c
    rw [readNext,readPutSame,bv]
  let f := shifted d .shr .rcx (64 - shift a.preset) (high m a)
  have F : At e f 107 := D.shiftedAt _ (by simp [kept,sysvCalleeSaved]) _ _
  have sl : step (shiftOp a.preset .rcx .shr true) d = f := by
    rw [limitStep _ _ D.frame.live,show d.regs.get .rcx = finalWord m a from dv];rfl
  have y := single (acs := []) (i := shiftOp a.preset .rcx .shr true) ha D rfl (by change 103 + 4 ≤ 130; decide) sl rfl ⟨rfl,rfl⟩
  have start := ((w.append u).append v).append y
  have keep (r : GPR) (h1 : r ≠ .rcx) (h2 : r ≠ .rax) : get f r = get s r := by
    change get (put d .rcx (high m a)) r = _
    rw [readPutOther _ _ _ _ h1]
    change get (put c .rax (finalWord m a <<< shift a.preset)) r = _
    rw [readPutOther _ _ _ _ h2]
    unfold c b
    rw [readNext,readPutOther _ _ _ _ h1,readNext,readPutOther _ _ _ _ h2]
  have flag : Cc.e.eval f.flags = decide (high m a = 0) := by
    change f.flags.zf = _
    rw [show f.flags.zf = (high m a == 0) from limitZF d a.preset _]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq]
  have br := branchTo (c := .e) (target := 116) ha F 7 (by decide) (by decide)
  unfold lastRows
  rw [← finalEq]
  by_cases h : high m a = 0
  · rw [ite_eq_left h,ite_eq_left h]
    have taken : step (branch .e 7) f = {f with rip := e.base + addr 116} := by
      rw [br,flag,decide_eq_true h];rfl
    have jump := single (acs := []) (i := branch .e 7) ha F rfl (by decide) taken rfl ⟨rfl,rfl⟩
    refine ⟨_,F.jump 116,?_,keep _ (by decide) (by decide),keep _ (by decide) (by decide),start.append jump⟩
    change get (put d .rcx (high m a)) .rax = _
    rw [readPutOther _ _ _ _ (by decide)]
    exact readPutSame c .rax _
  · rw [ite_eq_right h,ite_eq_right h]
    have pass : step (branch .e 7) f = next f 2 := by rw [br,flag,decide_eq_false h];rfl
    have jump := single (acs := []) (i := branch .e 7) ha F rfl (by decide) pass rfl ⟨rfl,rfl⟩
    have G : At e (next f 2) 109 := F.next 2
    have mx := single (acs := []) (i := statusMax) ha G rfl (by decide)
      (statusMaxStep _ G.frame.live) rfl ⟨rfl,rfl⟩
    refine ⟨_,(G.write (d := .rax) (by simp [kept,sysvCalleeSaved]) (-1)).next 7,
      readPutSame (next f 2) .rax (-1),?_,?_,(start.append jump).append mx⟩
    all_goals rw [readNext,readPutOther _ _ _ _ (by decide),readNext,keep _ (by decide) (by decide)]

def stemRows (m : Memory) (a : Args) :=
  bodyRows m a ++ [68] ++ clampSync (slot m a) ++ [80] ++ clampEpoch (epoch m a) ++ lastRows m a

def stemAccess (m : Memory) (a : Args) := bodyAccess m a ++ [finalRead a]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 116 ∧ get t .rdx = addr (firstEpoch m a) ∧ get t .r9 = addr (firstSync m a) ∧
      get t .rax = addr (finalized m a) ∧ Fragment a.preset e e.cpu t (stemRows m a) (stemAccess m a) := by
  obtain ⟨s,S,val,w⟩ := executeBody e m a he ha
  let b := next (put s .r9 (get s .rdx)) 3
  have B : At e b 71 := (S.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
  have u := single (acs := []) (i := copyReg .r9 .rdx) ha S rfl (by decide)
    (movStep _ _ _ S.frame.live) rfl ⟨rfl,rfl⟩
  obtain ⟨c,C,sy,k,v⟩ := floorSync ha B _ (slot_fits m a) ((readPutSame s .r9 _).trans val)
  have cv : get c .rdx = addr (slot m a) := by
    rw [k];unfold b;rw [readNext,readPutOther _ _ _ _ (by decide),val]
  let d := shifted c .shr .rdx (shift a.preset) (addr (epoch m a))
  have D : At e d 84 := C.shiftedAt _ (by simp [kept,sysvCalleeSaved]) _ _
  have stepC : step (shiftOp a.preset .rdx .shr) c = d := by
    rw [epochStep _ _ C.frame.live,show c.regs.get .rdx = addr (slot m a) from cv,epochWord]
  have y := single (acs := []) (i := shiftOp a.preset .rdx .shr) ha C rfl (by change 80 + 4 ≤ 130; decide) stepC rfl ⟨rfl,rfl⟩
  obtain ⟨f,F,ep,kf,z⟩ := floorEpoch ha D _ (epochLt m a) (readPutSame c .rdx _)
  obtain ⟨t,P,fin,ee,ss,last⟩ := finalPart he ha F
  refine ⟨t,P,ee.trans ep,?_,fin,?_⟩
  · rw [ss,kf]
    exact (readPutOther c .r9 .rdx (addr (epoch m a)) (by decide)).trans sy
  · simpa only [stemRows,stemAccess,List.append_nil] using ((((w.append u).append v).append y).append z).append last


def fullPath (e : Env) (m : Memory) (a : Args) :=
  path a.preset e (stemRows m a) ++
    [(e.base+addr 116,publish),(e.base+addr 119,storeWord .r9 8),(e.base+addr 123,storeWord .rax 16),
     (e.base+addr 127,zero .rax),(e.base+addr 129,retInst)]

def writes (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨true,addr (a.out+8),8⟩,⟨true,addr (a.out+16),8⟩]
def returnRead (e : Env) : DataAccess := ⟨false, get e.cpu .rsp, 8⟩

private structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ event ∈ observe e.cpu (tr.map Prod.snd), event.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem advance {e : Env} {s t : Cpu} {tr : List (Val × Instr)}
    {acs ac : List DataAccess} {off : Nat} {i : Instr}
    {p : Preset} (hm : Match e p) (past : Prefix e s tr acs)
    (loaded : bytesLoaded (bytes p) e.base s.mem) (pc : s.rip = e.base + addr off)
    (instruction : instrAt p off = some i) (fits : off + i.len ≤ 130)
    (live : Live s) (stepped : step i s = t) (access : accessOf i s = ac)
    (sp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    Prefix e t (tr ++ [(e.base + addr off, i)]) (acs ++ ac) := by
  have single : Run e.fetch s [(e.base + addr off, i)] t := by
    rw [← pc, ← stepped]
    exact .step live (fetch hm loaded pc instruction fits) (.nil _)
  have observed : observe e.cpu ((tr ++ [(e.base + addr off, i)]).map Prod.snd) =
      observe e.cpu (tr.map Prod.snd) ++ [(s, i)] := by
    rw [List.map_append, observe_append, run_foldl_eq past.walked]
    rfl
  refine ⟨past.walked.append single, ?_, ?_⟩
  · rw [observed]
    simpa [accessList, List.flatMap_append, access] using past.accesses
  · intro event h
    rw [observed, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact past.stack _ h
    · exact sp

theorem returnSlotStack {e : Env} {p : Preset} (h : Match e p) {j : Nat} (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change (e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - 8)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

private theorem readN_congr (m m' : Mem) (p : Val) (n : Nat)
    (h : ∀ j < n, m.read (p + addr j) = m'.read (p + addr j)) :
    m.readN p n = m'.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.readN]
    have hp : m.read p = m'.read p := by simpa using h 0 (by omega)
    rw [hp, ih (p + 1)]
    intro j hj
    rw [BitVec.add_assoc, ← show addr 1 = (1 : Val) by rfl, ← BitVec.ofNat_add]
    exact h (1 + j) (by omega)

private theorem afterStore {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬writable m a p → mem.read p = m p) :
    bytesLoaded (bytes a.preset) e.base mem := by
  have hcode : bytesLoaded (bytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.text,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (bytes a.preset).size := j.isLt; have := size a.preset; omega)]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

def returnAddress (e : Env) : Val := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)

private structure Post (e : Env) (m : Memory) (a : Args) (s : Cpu) (off : Nat) : Prop where
  pc : s.rip = e.base + addr off
  live : Live s
  regs : ∀ r, kept r → get s r = get e.cpu r
  float : floatingState s = floatingState e.cpu
  direction : s.flags.df = e.cpu.flags.df
  frame : Framed m a s.mem.read

abbrev storeAt (r : GPR) (d k : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsi,disp := addr d}) (.reg r),k⟩

private theorem storeStep (s : Cpu) (r : GPR) (d k : Nat) (h : Live s) :
    step (storeAt r d k) s =
      next {s with mem := s.mem.writeSize .q (get s .rsi+addr d) (get s r)} k := by
  rw [storeAt,step_mov_mem_reg .q _ r h rfl]
  simp [Ea.addr,Ea.offset,getReg_q]

private theorem saveWord (he : Entry m a) (ha : admitted e m a)
    {i : Nat} {tr : List (Val × Instr)} {acs : List DataAccess}
    (h : Post e m a s i) (past : Prefix e s tr acs) (r : GPR) (d k : Nat)
    (op : instrAt a.preset i = some (storeAt r d k)) (fits : i+k ≤ 130)
    (le : d+8 ≤ 24) (v : Nat) (lt : v < 2^64) (val : get s r = addr v) :
    ∃ t, Post e m a t (i+k) ∧ (∀ g, get t g = get s g) ∧ Store s.mem.read t.mem.read (a.out+d) v ∧
      Prefix e t (tr ++ [(e.base+addr i,storeAt r d k)]) (acs ++ [⟨true,addr (a.out+d),8⟩]) := by
  have ptr : get s .rsi = addr a.out :=
    (h.regs _ (Or.inl rfl)).trans (ha.2.argValues 1 (by simp [argsList]))
  have loc : get s .rsi + addr d = addr (a.out+d) := by rw [ptr]; exact (BitVec.ofNat_add ..).symm
  have fit := outFit he le
  let t := next {s with mem := s.mem.writeSize .q (addr (a.out+d)) (addr v)} k
  have sem : step (storeAt r d k) s = t := by rw [storeStep _ _ _ _ h.live,loc,val]
  have obs : accessOf (storeAt r d k) s = [⟨true,addr (a.out+d),8⟩] := by
    simp only [accessOf,dataAccesses,storeAt,operandAccess,Ea.addr,Ea.offset,Option.getD_some,
      List.append_nil,List.nil_append,Bool.false_eq_true,ite_false,show (0 : Word) = 0#64 from rfl,BitVec.add_zero]
    exact congrArg (fun p => [DataAccess.mk true p 8]) loc
  have save : Store s.mem.read t.mem.read (a.out+d) v :=
    ⟨⟨lt,(readLE_write8 s.mem _ (addr v) fit).trans (Nat.mod_eq_of_lt lt)⟩,
      writeSize_q_unchanged s.mem _ _ fit⟩
  exact ⟨t,⟨nextRip h.pc k,h.live,h.regs,h.float,h.direction,save.frame le h.frame⟩,fun _ => rfl,save,
    advance ha.1 past (afterStore ha h.frame) h.pc op fits h.live sem obs (h.regs _ (Or.inr (Or.inl rfl)))⟩

private theorem closesFromQuiet (xs tail : List (Val × Instr))
    (h : ∀ row ∈ xs, isReturn row.2 = false ∧ isCall row.2 = false) :
    closes 0 (xs ++ tail) = closes 0 tail := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    have control := h head List.mem_cons_self
    rw [List.cons_append, closes, control.1, control.2]
    exact ih (fun row hr => h row (List.mem_cons_of_mem _ hr))

structure Completed (e : Env) (m : Memory) (a : Args) where
  beforeReturn : Cpu
  final : Cpu
  walked : Run e.fetch e.cpu (fullPath e m a) final
  closes : Lantern.Proofs.X86_64.Contract.closes 0 (fullPath e m a) = true
  noCall : ∀ row ∈ fullPath e m a, isCall row.2 = false
  rawAccesses : accessList (observe e.cpu ((fullPath e m a).map Prod.snd)) =
    stemAccess m a ++ writes a ++ [returnRead e]
  stackAtStep : ∀ obs ∈ observe e.cpu ((fullPath e m a).map Prod.snd), get obs.1 .rsp = get e.cpu .rsp
  stackBeforeReturn : get beforeReturn .rsp = get e.cpu .rsp
  returnSlot : beforeReturn.mem.readSize .q (get beforeReturn .rsp) = returnAddress e

  outcome : result m a (get final .rax).toNat final.mem.read
  frame : Framed m a final.mem.read
  abi : machine.returned e final

theorem execute (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Completed e m a) := by
  obtain ⟨s,pos,ep,sy,fin,pre⟩ := prepare he ha
  have period : Prefix e s (path a.preset e (stemRows m a)) (stemAccess m a) :=
    ⟨pre.walk,pre.access,pre.sp⟩
  have S : Post e m a s 116 :=
    ⟨pos.pc,pos.frame.live,pos.frame.regs,pos.frame.float,pos.frame.direction,by
      rw [pos.frame.memory];exact fun q _ => ha.2.memory q⟩
  obtain ⟨l,g,h⟩ := floorBounds m a
  obtain ⟨b,B,kb,x,u⟩ := saveWord he ha S period .rdx 0 3 rfl (by decide) (by decide) _ l ep
  obtain ⟨c,C,kc,y,v⟩ := saveWord he ha B u .r9 8 4 rfl (by decide) (by decide) _ g (by rw [kb,sy])
  obtain ⟨stored,P,_,z,storePath⟩ := saveWord he ha C v .rax 16 4 rfl (by decide) (by decide) _ h
    (by rw [kc,kb,fin])
  have ok := publishAll he S.frame x y z
  have changed := afterStore ha (mem := stored.mem) P.frame
  have sp : get stored .rsp = get e.cpu .rsp := P.regs _ (Or.inr (Or.inl rfl))
  have storePC : stored.rip = e.base + addr 127 := P.pc
  let before := xorZero stored .rax
  have statusStep : step (zero .rax) stored = before := zeroStep _ _ P.live
  have statusPath := advance ha.1 storePath changed storePC
    (show instrAt a.preset 127 = some (zero .rax) from rfl) (by decide) P.live statusStep
    (show accessOf (zero .rax) stored = [] from rfl) sp
  have statusPC : before.rip = e.base + addr 129 := nextRip storePC 2
  have beforeSP : get before .rsp = get e.cpu .rsp := sp
  have slotUnchanged : before.mem.readSize .q (get before .rsp) = returnAddress e := by

    rw [beforeSP]
    apply readN_congr
    intro j hj
    exact (P.frame _ (ha.2.stackApart _ (returnSlotStack ha.1 hj)).2.2).trans (ha.2.memory _).symm
  let final := {put before .rsp (get before .rsp + 8) with rip := returnAddress e}
  have last : step retInst before = final :=
    returnStep before (show Live before from P.live) (returnAddress e) slotUnchanged ha.2.returnCanonical
  have eventLast : accessOf retInst before = [returnRead e] := by
    change [DataAccess.mk false (get before .rsp) 8] = _
    rw [beforeSP]
    rfl
  have total := advance ha.1 statusPath changed statusPC (show instrAt a.preset 129 = some retInst from rfl)
    (by decide) (show Live before from P.live) last eventLast beforeSP

  have done : Prefix e final (fullPath e m a) (stemAccess m a ++ writes a ++ [returnRead e]) := by
    simpa only [fullPath,writes,Nat.add_zero,show 116+3 = 119 from rfl,show 119+4 = 123 from rfl,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,
      show storeAt .rdx 0 3 = publish from rfl, show storeAt .r9 8 4 = storeWord .r9 8 from rfl,
      show storeAt .rax 16 4 = storeWord .rax 16 from rfl] using total
  have zeroStatus : get final .rax = 0 := by
    change get (put before .rsp (get before .rsp+8)) .rax = 0
    rw [readPutOther _ _ _ _ (by decide)]
    exact (show get (put stored .rax 0) .rax = 0 from readPutSame stored .rax 0)

  have closed : closes 0 (fullPath e m a) = true := by
    rw [fullPath, closesFromQuiet _ _ pre.control]
    rfl
  have noCall : ∀ row ∈ fullPath e m a, isCall row.2 = false := by
    intro row mem
    rcases List.mem_append.mp mem with h | h
    · exact (pre.control _ h).2
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  refine ⟨⟨before, final, done.walked, closed, noCall, done.accesses, done.stack, beforeSP, slotUnchanged, by rw [zeroStatus];exact ok.1,ok.2,
    ⟨⟨rfl, ?_, ?_, P.direction.trans ha.2.direction⟩, P.float⟩⟩⟩
  · change get (put before .rsp (get before .rsp+8)) .rsp = _
    rw [readPutSame, beforeSP]
  · intro g hg
    have different : g ≠ .rsp := by
      intro eq
      simp [eq, sysvCalleeSaved] at hg
    have differentStatus : g ≠ .rax := by
      intro eq
      simp [eq, sysvCalleeSaved] at hg
    change get (put before .rsp (get before .rsp+8)) g = _
    rw [readPutOther _ _ _ _ different]
    change get (put stored .rax 0) g = _
    rw [readPutOther _ _ _ _ differentStatus]
    exact P.regs _ (Or.inr (Or.inr (Or.inr hg)))


end Lantern.Proofs.X86_64.lantern_seen_floors

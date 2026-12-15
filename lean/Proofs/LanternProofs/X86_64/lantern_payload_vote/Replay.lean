import LanternProofs.PayloadVoteStores
import LanternProofs.X86_64.lantern_payload_vote.Verdict

namespace Lantern.Proofs.X86_64.lantern_payload_vote

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.PayloadVote
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def stemRows (_ : Memory) (_ : Args) := read0Trace ++ (group0Trace ++ (count0Trace ++ (read1Trace ++ (group1Trace ++ (count1Trace ++ (read2Trace ++ (group2Trace ++ (count2Trace ++ (read3Trace ++ (group3Trace ++ (count3Trace ++ (read4Trace ++ (group4Trace ++ (count4Trace ++ (read5Trace ++ (group5Trace ++ (count5Trace ++ (read6Trace ++ (group6Trace ++ (count6Trace ++ (read7Trace ++ (group7Trace ++ (count7Trace ++ (sumTrace ++ (verdictTrace)))))))))))))))))))))))))
def stemAccess (_ : Memory) (a : Args) := read0Access a ++ (group0Access a ++ (count0Access a ++ (read1Access a ++ (group1Access a ++ (count1Access a ++ (read2Access a ++ (group2Access a ++ (count2Access a ++ (read3Access a ++ (group3Access a ++ (count3Access a ++ (read4Access a ++ (group4Access a ++ (count4Access a ++ (read5Access a ++ (group5Access a ++ (count5Access a ++ (read6Access a ++ (group6Access a ++ (count6Access a ++ (read7Access a ++ (group7Access a ++ (count7Access a ++ (sumAccess a ++ (verdictAccess a)))))))))))))))))))))))))

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 876 ∧ get t .rax = addr (Lantern.Reference.PayloadVote.ref m a) ∧
      Fragment a.preset e e.cpu t (stemRows m a) (stemAccess m a) := by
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
  exact ⟨_,p25,v25,(w0.append (w1.append (w2.append (w3.append (w4.append (w5.append (w6.append (w7.append (w8.append (w9.append (w10.append (w11.append (w12.append (w13.append (w14.append (w15.append (w16.append (w17.append (w18.append (w19.append (w20.append (w21.append (w22.append (w23.append (w24.append w25)))))))))))))))))))))))))⟩

def fullPath (e : Env) (m : Memory) (a : Args) :=
  path a.preset e (stemRows m a) ++
    [(e.base+addr 876,publish),
     (e.base+addr 879,zero .rax),(e.base+addr 881,retInst)]

def writes (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩]
def returnRead (e : Env) : DataAccess := ⟨false, get e.cpu .rsp, 8⟩

private structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ event ∈ observe e.cpu (tr.map Prod.snd), event.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem advance {e : Env} {s t : Cpu} {tr : List (Val × Instr)}
    {acs ac : List DataAccess} {off : Nat} {i : Instr}
    {p : Preset} (hm : Match e p) (past : Prefix e s tr acs)
    (loaded : bytesLoaded (bytes p) e.base s.mem) (pc : s.rip = e.base + addr off)
    (instruction : instrAt p off = some i) (fits : off + i.len ≤ 882)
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
    (op : instrAt a.preset i = some (storeAt r d k)) (fits : i+k ≤ 882)
    (le : d+8 ≤ 8) (v : Nat) (lt : v < 2^64) (val : get s r = addr v) :
    ∃ t, Post e m a t (i+k) ∧ (∀ g, get t g = get s g) ∧ Store s.mem.read t.mem.read (a.out+d) v ∧
      Prefix e t (tr ++ [(e.base+addr i,storeAt r d k)]) (acs ++ [⟨true,addr (a.out+d),8⟩]) := by
  have ptr : get s .rsi = addr a.out :=
    (h.regs _ (Or.inl rfl)).trans (ha.2.argValues 1 (by simp [argsList,RlpHeader.argsList]))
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
  obtain ⟨s,pos,ep,pre⟩ := prepare he ha
  have period : Prefix e s (path a.preset e (stemRows m a)) (stemAccess m a) :=
    ⟨pre.walk,pre.access,pre.sp⟩
  have S : Post e m a s 876 :=
    ⟨pos.pc,pos.frame.live,pos.frame.regs,pos.frame.float,pos.frame.direction,by
      rw [pos.frame.memory];exact fun q _ => ha.2.memory q⟩
  have l := bounds he
  obtain ⟨stored,P,_,x,storePath⟩ := saveWord he ha S period .rax 0 3 rfl (by decide) (by decide) _ l ep
  have ok := publishAll he S.frame x
  have changed := afterStore ha (mem := stored.mem) P.frame
  have sp : get stored .rsp = get e.cpu .rsp := P.regs _ (Or.inr (Or.inl rfl))
  have storePC : stored.rip = e.base + addr 879 := P.pc
  let before := xorZero stored .rax
  have statusStep : step (zero .rax) stored = before := zeroStep _ _ P.live
  have statusPath := advance ha.1 storePath changed storePC
    (show instrAt a.preset 879 = some (zero .rax) from rfl) (by decide) P.live statusStep
    (show accessOf (zero .rax) stored = [] from rfl) sp
  have statusPC : before.rip = e.base + addr 881 := nextRip storePC 2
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
  have total := advance ha.1 statusPath changed statusPC (show instrAt a.preset 881 = some retInst from rfl)
    (by decide) (show Live before from P.live) last eventLast beforeSP

  have done : Prefix e final (fullPath e m a) (stemAccess m a ++ writes a ++ [returnRead e]) := by
    simpa only [fullPath,writes,Nat.add_zero,show 876+3 = 879 from rfl,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,
      show storeAt .rax 0 3 = publish from rfl] using total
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


end Lantern.Proofs.X86_64.lantern_payload_vote

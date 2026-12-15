import LanternProofs.RlpHeaderStores
import LanternProofs.X86_64.RlpHeader.Body

namespace Lantern.Proofs.X86_64.RlpHeader

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def fullPath (forward : Bool) (e : Env) (m : Memory) (a : Args) :=
  path forward e (stemRows (len m a)) ++
    [(e.base+addr 57,publish),(e.base+addr 60,zero .rax),(e.base+addr 62,retInst)]

def returnRead (e : Env) : DataAccess := ⟨false, get e.cpu .rsp, 8⟩

private structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ event ∈ observe e.cpu (tr.map Prod.snd), event.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem advance {e : Env} {s t : Cpu} {tr : List (Val × Instr)}
    {acs ac : List DataAccess} {off : Nat} {i : Instr}
    {p : Bool} (hm : Match e p) (past : Prefix e s tr acs)
    (loaded : bytesLoaded (bytes p) e.base s.mem) (pc : s.rip = e.base + addr off)
    (instruction : instrAt p off = some i) (fits : off + i.len ≤ 63)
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

theorem returnSlotStack {e : Env} {p : Bool} (h : Match e p) {j : Nat} (hj : j < 8) :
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

private theorem saveWord (he : Entry m a) (ha : admitted forward e m a)
    {i : Nat} {tr : List (Val × Instr)} {acs : List DataAccess}
    (h : Post e m a s i) (past : Prefix e s tr acs) (r : GPR) (d k : Nat)
    (op : instrAt forward i = some (storeAt r d k)) (fits : i+k ≤ 63)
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

structure Completed (forward : Bool) (e : Env) (m : Memory) (a : Args) where
  beforeReturn : Cpu
  final : Cpu
  walked : Run e.fetch e.cpu (fullPath forward e m a) final
  closes : Lantern.Proofs.X86_64.Contract.closes 0 (fullPath forward e m a) = true
  noCall : ∀ row ∈ fullPath forward e m a, isCall row.2 = false
  rawAccesses : accessList (observe e.cpu ((fullPath forward e m a).map Prod.snd)) =
    stemAccess a ++ writes a (len m a) ++ [⟨true,addr a.out,8⟩,returnRead e]
  stackAtStep : ∀ obs ∈ observe e.cpu ((fullPath forward e m a).map Prod.snd), get obs.1 .rsp = get e.cpu .rsp
  stackBeforeReturn : get beforeReturn .rsp = get e.cpu .rsp
  returnSlot : beforeReturn.mem.readSize .q (get beforeReturn .rsp) = returnAddress e

  outcome : result forward m a (get final .rax).toNat final.mem.read
  frame : Framed m a final.mem.read
  abi : (machine forward).returned e final

theorem execute (he : Entry m a) (ha : admitted forward e m a) : Nonempty (Completed forward e m a) := by
  obtain ⟨s,pos,hc,bytes,fr,pre⟩ := prepare he ha
  have period : Prefix e s (path forward e (stemRows (len m a))) (stemAccess a ++ writes a (len m a)) :=
    ⟨pre.walk,pre.access,pre.sp⟩
  have S : Post e m a s 57 :=
    ⟨pos.pc,pos.frame.live,pos.frame.regs,pos.frame.float,pos.frame.direction,fr⟩
  obtain ⟨stored,P,_,st,storePath⟩ := saveWord he ha S period .r8 0 3 rfl (by decide) (by decide)
    _ (cursorLt forward (digitsLe m a)) hc
  have ok := Lantern.Proofs.RlpHeader.publish he bytes fr st
  have changed := afterStore ha (mem := stored.mem) P.frame
  have sp : get stored .rsp = get e.cpu .rsp := P.regs _ (Or.inr (Or.inl rfl))
  have storePC : stored.rip = e.base + addr 60 := P.pc
  let before := xorZero stored .rax
  have statusStep : step (zero .rax) stored = before := zeroStep _ _ P.live
  have statusPath := advance ha.1 storePath changed storePC
    (show instrAt forward 60 = some (zero .rax) from rfl) (by decide) P.live statusStep
    (show accessOf (zero .rax) stored = [] from rfl) sp
  have statusPC : before.rip = e.base + addr 62 := nextRip storePC 2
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
  have total := advance ha.1 statusPath changed statusPC (show instrAt forward 62 = some retInst from rfl)
    (by decide) (show Live before from P.live) last eventLast beforeSP

  have done : Prefix e final (fullPath forward e m a) (stemAccess a ++ writes a (len m a) ++ [⟨true,addr a.out,8⟩,returnRead e]) := by
    simp only [fullPath,Nat.add_zero,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] at total ⊢
    exact total
  have zeroStatus : get final .rax = 0 := by
    change get (put before .rsp (get before .rsp+8)) .rax = 0
    rw [readPutOther _ _ _ _ (by decide)]
    exact (show get (put stored .rax 0) .rax = 0 from readPutSame stored .rax 0)

  have closed : closes 0 (fullPath forward e m a) = true := by
    rw [fullPath, closesFromQuiet _ _ pre.control]
    rfl
  have noCall : ∀ row ∈ fullPath forward e m a, isCall row.2 = false := by
    intro row mem
    rw [fullPath] at mem
    rcases List.mem_append.mp mem with h | h
    · exact (pre.control _ h).2
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> rfl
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



end Lantern.Proofs.X86_64.RlpHeader

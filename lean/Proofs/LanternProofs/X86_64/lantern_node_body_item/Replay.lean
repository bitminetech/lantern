import LanternProofs.NodeBodyItemStores
import LanternProofs.X86_64.lantern_node_body_item.Path

namespace Lantern.Proofs.X86_64.lantern_node_body_item

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.NodeBodyItem
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def fullPath (e : Env) (m : Memory) (a : Args) :=
  path a.preset e (stemRows m a) ++
    if Valid m a then [(e.base+addr 267,publish),(e.base+addr 270,storeWord .r9 8),
      (e.base+addr 274,storeWord .r8 16),
      (e.base+addr 278,zero .rax),(e.base+addr 280,retInst)]
    else [(e.base+addr 281,bad),(e.base+addr 288,retInst)]

def writes (m : Memory) (a : Args) : List DataAccess :=
  if Valid m a then [⟨true,addr a.out,8⟩,⟨true,addr (a.out+8),8⟩,⟨true,addr (a.out+16),8⟩] else []

def returnRead (e : Env) : DataAccess := ⟨false, get e.cpu .rsp, 8⟩

private structure Prefix (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  walked : Run e.fetch e.cpu tr s
  accesses : accessList (observe e.cpu (tr.map Prod.snd)) = acs
  stack : ∀ event ∈ observe e.cpu (tr.map Prod.snd), event.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem advance {e : Env} {s t : Cpu} {tr : List (Val × Instr)}
    {acs ac : List DataAccess} {off : Nat} {i : Instr}
    {p : Preset} (hm : Match e p) (past : Prefix e s tr acs)
    (loaded : bytesLoaded (bytes p) e.base s.mem) (pc : s.rip = e.base + addr off)
    (instruction : instrAt p off = some i) (fits : off + i.len ≤ 289)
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
  ⟨.mov .q (.mem {base := some .rdx,disp := addr d}) (.reg r),k⟩

private theorem storeStep (s : Cpu) (r : GPR) (d k : Nat) (h : Live s) :
    step (storeAt r d k) s =
      next {s with mem := s.mem.writeSize .q (get s .rdx+addr d) (get s r)} k := by
  rw [storeAt,step_mov_mem_reg .q _ r h rfl]
  simp [Ea.addr,Ea.offset,getReg_q]

private theorem saveWord (he : Entry m a) (ha : admitted e m a)
    {i : Nat} {tr : List (Val × Instr)} {acs : List DataAccess}
    (h : Post e m a s i) (past : Prefix e s tr acs) (r : GPR) (d k : Nat)
    (op : instrAt a.preset i = some (storeAt r d k)) (fits : i+k ≤ 289)
    (le : d+8 ≤ 24) (v : Nat) (lt : v < 2^64) (val : get s r = addr v) :
    ∃ t, Post e m a t (i+k) ∧ (∀ g, get t g = get s g) ∧ Store s.mem.read t.mem.read (a.out+d) v ∧
      Prefix e t (tr ++ [(e.base+addr i,storeAt r d k)]) (acs ++ [⟨true,addr (a.out+d),8⟩]) := by
  have ptr : get s .rdx = addr a.out :=
    (h.regs _ (Or.inl rfl)).trans (ha.2.argValues 2 (by simp [argsList]))
  have loc : get s .rdx + addr d = addr (a.out+d) := by rw [ptr]; exact (BitVec.ofNat_add ..).symm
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
    stemAccess m a ++ writes m a ++ [returnRead e]
  stackAtStep : ∀ obs ∈ observe e.cpu ((fullPath e m a).map Prod.snd), get obs.1 .rsp = get e.cpu .rsp
  stackBeforeReturn : get beforeReturn .rsp = get e.cpu .rsp
  returnSlot : beforeReturn.mem.readSize .q (get beforeReturn .rsp) = returnAddress e

  outcome : result m a (get final .rax).toNat final.mem.read
  frame : Framed m a final.mem.read
  abi : machine.returned e final

private theorem accept {s : Cpu} (ha : admitted e m a)
    (pre : Fragment a.preset e e.cpu s (stemRows m a) (stemAccess m a))
    (he : Entry m a) (valid : Valid m a) (pos : At e s 267)
    (vc : get s .r11 = addr (total m a))
    (v0 : get s .r9 = addr (position m a)) (v1 : get s .r8 = addr (length m a)) : Nonempty (Completed e m a) := by
  have period : Prefix e s (path a.preset e (stemRows m a)) (stemAccess m a) :=
    ⟨pre.walk,pre.access,pre.sp⟩
  have S : Post e m a s 267 :=
    ⟨pos.pc,pos.frame.live,pos.frame.regs,pos.frame.float,pos.frame.direction,by
      rw [pos.frame.memory];exact fun q _ => ha.2.memory q⟩
  obtain ⟨hc,h0,h1,_⟩ := bounds he valid
  obtain ⟨b,B,kb,x0,v⟩ := saveWord he ha S period .r11 0 3 rfl (by decide) (by decide) _ hc vc
  obtain ⟨c,C,kc,x1,w⟩ := saveWord he ha B v .r9 8 4 rfl (by decide) (by decide) _ h0 (by rw [kb,v0])
  obtain ⟨stored,P,_,x2,storePath⟩ := saveWord he ha C w .r8 16 4 rfl (by decide) (by decide) _ h1
    (by rw [kc,kb,v1])
  have ok := publishAll he valid S.frame x0 x1 x2
  have changed := afterStore ha (mem := stored.mem) P.frame
  have sp : get stored .rsp = get e.cpu .rsp := P.regs _ (Or.inr (Or.inl rfl))
  have storePC : stored.rip = e.base + addr 278 := P.pc
  let before := xorZero stored .rax
  have statusStep : step (zero .rax) stored = before := zeroStep _ _ P.live
  have statusPath := advance ha.1 storePath changed storePC
    (show instrAt a.preset 278 = some (zero .rax) from rfl) (by decide) P.live statusStep
    (show accessOf (zero .rax) stored = [] from rfl) sp
  have statusPC : before.rip = e.base + addr 280 := nextRip storePC 2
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
  have total := advance ha.1 statusPath changed statusPC (show instrAt a.preset 280 = some retInst from rfl)
    (by decide) (show Live before from P.live) last eventLast beforeSP

  have done : Prefix e final (fullPath e m a) (stemAccess m a ++ writes m a ++ [returnRead e]) := by
    simp only [fullPath,writes,ite_eq_left valid,Nat.add_zero,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] at total ⊢
    exact total
  have zeroStatus : get final .rax = 0 := by
    change get (put before .rsp (get before .rsp+8)) .rax = 0
    rw [readPutOther _ _ _ _ (by decide)]
    exact (show get (put stored .rax 0) .rax = 0 from readPutSame stored .rax 0)

  have closed : closes 0 (fullPath e m a) = true := by
    rw [fullPath, ite_eq_left valid,closesFromQuiet _ _ pre.control]
    rfl
  have noCall : ∀ row ∈ fullPath e m a, isCall row.2 = false := by
    intro row mem
    rw [fullPath,ite_eq_left valid] at mem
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


private theorem reject {s : Cpu} (ha : admitted e m a)
    (pre : Fragment a.preset e e.cpu s (stemRows m a) (stemAccess m a))
    (invalid : ¬Valid m a) (pos : At e s 281) : Nonempty (Completed e m a) := by
  have period : Prefix e s (path a.preset e (stemRows m a)) (stemAccess m a) :=
    ⟨pre.walk,pre.access,pre.sp⟩
  have S : Post e m a s 281 :=
    ⟨pos.pc,pos.frame.live,pos.frame.regs,pos.frame.float,pos.frame.direction,by
      rw [pos.frame.memory];exact fun q _ => ha.2.memory q⟩
  let stored := s
  have P := S
  have storePath := period
  have ok : result m a failure s.mem.read ∧ Framed m a s.mem.read :=
    ⟨rejected invalid (by rw [pos.frame.memory];exact funext ha.2.memory),S.frame⟩
  have changed := afterStore ha (mem := stored.mem) P.frame
  have sp : get stored .rsp = get e.cpu .rsp := P.regs _ (Or.inr (Or.inl rfl))
  have storePC : stored.rip = e.base + addr 281 := P.pc
  let before := next (put stored .rax (addr failure)) 7
  have statusStep : step bad stored = before := moveBad _ P.live
  have statusPath := advance ha.1 storePath changed storePC
    (show instrAt a.preset 281 = some bad from rfl) (by decide) P.live statusStep
    (show accessOf bad stored = [] from rfl) sp
  have statusPC : before.rip = e.base + addr 288 := nextRip storePC 7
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
  have total := advance ha.1 statusPath changed statusPC (show instrAt a.preset 288 = some retInst from rfl)
    (by decide) (show Live before from P.live) last eventLast beforeSP

  have done : Prefix e final (fullPath e m a) (stemAccess m a ++ writes m a ++ [returnRead e]) := by
    simp only [fullPath,writes,ite_eq_right invalid,Nat.add_zero,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] at total ⊢
    exact total
  have failureStatus : get final .rax = addr failure := by
    change get (put before .rsp (get before .rsp+8)) .rax = addr failure
    rw [readPutOther _ _ _ _ (by decide)]
    exact (show get (put stored .rax (addr failure)) .rax = addr failure from readPutSame stored .rax (addr failure))

  have closed : closes 0 (fullPath e m a) = true := by
    rw [fullPath, ite_eq_right invalid,closesFromQuiet _ _ pre.control]
    rfl
  have noCall : ∀ row ∈ fullPath e m a, isCall row.2 = false := by
    intro row mem
    rw [fullPath,ite_eq_right invalid] at mem
    rcases List.mem_append.mp mem with h | h
    · exact (pre.control _ h).2
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> rfl
  refine ⟨⟨before, final, done.walked, closed, noCall, done.accesses, done.stack, beforeSP, slotUnchanged, by rw [failureStatus,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : failure < 2^64)];exact ok.1,ok.2,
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
    change get (put stored .rax (addr failure)) g = _
    rw [readPutOther _ _ _ _ differentStatus]
    exact P.regs _ (Or.inr (Or.inr (Or.inr hg)))



theorem execute (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Completed e m a) := by
  obtain ⟨s,pre,H⟩ := prepare he ha
  rcases H with ⟨valid,pos,vc,v0,v1⟩ | ⟨invalid,pos⟩
  · exact accept ha pre he valid pos vc v0 v1
  · exact reject ha pre invalid pos

end Lantern.Proofs.X86_64.lantern_node_body_item

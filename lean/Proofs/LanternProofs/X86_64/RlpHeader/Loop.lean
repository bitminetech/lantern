import LanternProofs.X86_64.RlpHeader.Execution

namespace Lantern.Proofs.X86_64.RlpHeader

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.RlpHeader
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {forward : Bool}

abbrev kept (r : GPR) : Prop := r = .rsi ∨ r = .rsp ∨ r = .rdi ∨ r ∈ sysvCalleeSaved

structure Frame (e : Env) (s : Cpu) : Prop where
  memory : e.loaded s.mem
  live : Live s
  float : floatingState s = floatingState e.cpu
  regs : ∀ r, kept r → get s r = get e.cpu r
  direction : s.flags.df = e.cpu.flags.df

@[simp] theorem readPutSame (s : Cpu) (r : GPR) (v : Word) : get (put s r v) r = v :=
  Regs.get_set_same ..
@[simp] theorem readPutOther (s : Cpu) (r d : GPR) (v : Word) (h : r ≠ d) :
    get (put s d v) r = get s r := Regs.get_set_ne _ _ _ _ (Ne.symm h)
@[simp] theorem readNext (s : Cpu) (r : GPR) (k : Nat) : get (next s k) r = get s r := rfl
@[simp] theorem readFlags (s : Cpu) (r : GPR) (f : Flags) : get {s with flags := f} r = get s r := rfl
@[simp] theorem readOracle (s : Cpu) (r : GPR) (o : Oracle) :
    get {s with oracle := o} r = get s r := rfl

theorem readAdd (s : Cpu) (r d : GPR) (v : Word) (k : Nat) :
    get (addResult s d v k) r = get (put s d (get s d + v)) r := rfl
theorem readSub (s : Cpu) (r d : GPR) (v : Word) (k : Nat) :
    get (subResult s d v k) r = get (put s d (get s d - v)) r := rfl
namespace Frame

theorem write {e : Env} {s : Cpu} (h : Frame e s) {d : GPR} (hd : ¬kept d) (v : Word) :
    Frame e (put s d v) := ⟨h.memory, h.live, h.float, fun r hr =>
      (readPutOther s r d v (fun eq => hd (eq ▸ hr))).trans (h.regs r hr), h.direction⟩

theorem movePc {e : Env} {s : Cpu} (h : Frame e s) (rip : Word) :
    Frame e {s with rip := rip} := ⟨h.memory, h.live, h.float, h.regs, h.direction⟩

theorem flags {e : Env} {s : Cpu} (h : Frame e s) {f : Flags} (hf : f.df = s.flags.df) :
    Frame e {s with flags := f} := ⟨h.memory, h.live, h.float, h.regs, hf.trans h.direction⟩

theorem oracle {e : Env} {s : Cpu} (h : Frame e s) (o : Oracle) :
    Frame e {s with oracle := o} := ⟨h.memory, h.live, h.float, h.regs, h.direction⟩

end Frame

structure At (e : Env) (s : Cpu) (off : Nat) : Prop where
  frame : Frame e s
  pc : s.rip = e.base + addr off

theorem nextRip {e : Env} {s : Cpu} {offset : Nat} (h : s.rip = e.base + addr offset) (k : Nat) :
    (next s k).rip = e.base + addr (offset + k) := by
  change s.rip + addr k = _
  rw [h, show addr (offset + k) = addr offset + addr k from BitVec.ofNat_add .., BitVec.add_assoc]

theorem fetch {e : Env} {p : Bool} (hm : Match e p) {s : Cpu}
    (loaded : bytesLoaded (bytes p) e.base s.mem) {off : Nat} {i : Instr}
    (pc : s.rip = e.base + addr off) (instruction : instrAt p off = some i)
    (fits : off + i.len ≤ 63) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ loaded pc instruction (by rw [size];exact fits) (by omega)

variable {preset : Bool}

def path (preset : Bool) (e : Env) (rows : List Nat) : List (Word × Instr) :=
  rows.map fun off => (e.base + addr off, (instrAt preset off).getD retInst)

structure Fragment (preset : Bool) (e : Env) (s t : Cpu) (rows : List Nat) (accesses : List DataAccess) : Prop where
  walk : Run e.fetch s (path preset e rows) t
  access : accessList (observe s ((path preset e rows).map Prod.snd)) = accesses
  sp : ∀ pair ∈ observe s ((path preset e rows).map Prod.snd), get pair.1 .rsp = get e.cpu .rsp
  control : ∀ row ∈ path preset e rows, isReturn row.2 = false ∧ isCall row.2 = false

theorem Fragment.append {e : Env} {s t u : Cpu} {head tail : List Nat}
    {r w : List DataAccess} (left : Fragment preset e s t head r) (right : Fragment preset e t u tail w) :
    Fragment preset e s u (head ++ tail) (r ++ w) := by
  have observed : observe s ((path preset e (head ++ tail)).map Prod.snd) =
      observe s ((path preset e head).map Prod.snd) ++ observe t ((path preset e tail).map Prod.snd) := by
    rw [show path preset e (head ++ tail) = path preset e head ++ path preset e tail by simp [path],
      List.map_append, observe_append, run_foldl_eq left.walk]
  refine ⟨by simpa only [path, List.map_append] using left.walk.append right.walk, ?_, ?_, ?_⟩
  · rw [observed]
    unfold accessList
    rw [List.flatMap_append, show (observe s ((path preset e head).map Prod.snd)).flatMap _ = r from left.access,
      show (observe t ((path preset e tail).map Prod.snd)).flatMap _ = w from right.access]
  · intro pair hp
    rw [observed, List.mem_append] at hp
    exact hp.elim (left.sp pair) (right.sp pair)
  · intro row hr
    simp only [path, List.map_append, List.mem_append] at hr
    exact hr.elim (left.control row) (right.control row)

theorem single {e : Env} {m : Memory} {a : Args} {s t : Cpu} {off : Nat} {i : Instr}
    {acs : List DataAccess} (ha : admitted forward e m a) (pos : At e s off)
    (ins : instrAt forward off = some i) (fits : off + i.len ≤ 63)
    (sem : step i s = t) (access : accessOf i s = acs)
    (control : isReturn i = false ∧ isCall i = false) : Fragment forward e s t [off] acs := by
  have loaded : bytesLoaded (bytes forward) e.base s.mem := by
    exact ha.1.loaded ▸ pos.frame.memory
  have found := fetch ha.1 loaded pos.pc ins fits
  have one : Run e.fetch s [(e.base + addr off, i)] t := by
    rw [← pos.pc, ← sem]
    exact .step pos.frame.live found (.nil _)
  have rows : path forward e [off] = [(e.base + addr off, i)] := by simp [path, ins]
  refine ⟨by rwa [rows], ?_, ?_, ?_⟩
  · simpa [rows, observe, accessList] using access
  · simp only [rows, List.map_cons, List.map_nil, observe, List.mem_singleton, forall_eq]
    exact pos.frame.regs .rsp (Or.inr (Or.inl rfl))
  · simpa [rows] using control

theorem branchTo {e : Env} {m : Memory} {a : Args} {s : Cpu} {off target : Nat}
    (ha : admitted forward e m a) (pos : At e s off) {c : Cc} (delta : Word)
    (distance : addr off + addr 2 + delta = addr target) (within : target < 63) :
    step (branch c delta) s = {s with rip := if c.eval s.flags then e.base + addr target else s.rip + 2} := by
  have loaded : bytesLoaded (bytes forward) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have loc : s.rip + addr 2 + delta = e.base + addr target := by
    rw [pos.pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (addr off), distance]
  rw [step_jcc c delta pos.frame.live (fun _ => by rw [loc]; exact bytesLoaded_canonical_at loaded _ (by rw [size];exact within))]
  rw [loc]
  rfl

namespace At

theorem next {e : Env} {s : Cpu} {off : Nat} (p : At e s off) (k : Nat) :
    At e (RlpHeader.next s k) (off + k) :=
  ⟨p.frame.movePc _, nextRip p.pc k⟩

theorem write {e : Env} {s : Cpu} {off : Nat} (p : At e s off) {d : GPR}
    (hd : ¬kept d) (v : Word) : At e (put s d v) off :=
  ⟨p.frame.write hd v, p.pc⟩

theorem flags {e : Env} {s : Cpu} {off : Nat} (p : At e s off)
    {f : Flags} (hf : f.df = s.flags.df) : At e {s with flags := f} off :=
  ⟨p.frame.flags hf, p.pc⟩

theorem oracle {e : Env} {s : Cpu} {off : Nat} (p : At e s off)
    (o : Oracle) : At e {s with oracle := o} off :=
  ⟨p.frame.oracle o, p.pc⟩

theorem jump {e : Env} {s : Cpu} {off : Nat} (p : At e s off) (target : Nat) :
    At e {s with rip := e.base + addr target} target :=
  ⟨p.frame.movePc _, rfl⟩

theorem add {e : Env} {s : Cpu} {off : Nat} (p : At e s off) {d : GPR}
    (hd : ¬kept d) (v : Word) (k : Nat) : At e (addResult s d v k) (off + k) :=
  ((p.write hd (get s d + v)).flags (f := Flags.add .q (get s d) v s.flags) rfl).next k

theorem sub {e : Env} {s : Cpu} {off : Nat} (p : At e s off) {d : GPR}
    (hd : ¬kept d) (v : Word) (k : Nat) : At e (subResult s d v k) (off + k) :=
  ((p.write hd (get s d - v)).flags (f := Flags.sub .q (get s d) v s.flags) rfl).next k

theorem zero {e : Env} {s : Cpu} {off : Nat} (p : At e s off) {d : GPR}
    (hd : ¬kept d) : At e (xorZero s d) (off + 2) :=
  (((p.write hd 0).flags (f := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags) rfl).oracle
    {s.oracle with cursor := s.oracle.cursor + 1}).next 2

theorem clear {e : Env} {s : Cpu} {off : Nat} (p : At e s off) {d : GPR}
    (hd : ¬kept d) : At e (xorClear s d) (off + 3) :=
  (((p.write hd 0).flags (f := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags) rfl).oracle
    {s.oracle with cursor := s.oracle.cursor + 1}).next 3

end At

open Lantern.Proofs.X86_64.Helpers.Mem
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

theorem headerFit {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) {d : Nat}
    (hd : d+8 ≤ 16) : Fits (a.view+d) 8 := by
  have := he.viewFits
  unfold Fits at *
  omega

theorem movStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (copyReg d r) s = next (put s d (get s r)) 3 := by
  rw [step_mov_reg_reg _ _ _ h, getReg_q, show Value.writeView .q (get s d) (get s r) = get s r from rfl]

private theorem viewWord {e : Env} {m : Memory} {a : Args} (ha : admitted forward e m a)
    {s : Cpu} (same : s.mem = e.cpu.mem) (view : get s .rdi = addr a.view) (off : Nat)
    (fit : Fits (a.view + off) 8) :
    s.mem.readSize .q (get s .rdi + addr off) = addr (u64At m (a.view+off)) := by
  rw [view, ← show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add .., same]
  exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit

private theorem viewRead (s : Cpu) (r : GPR) (off bytes : Nat) :
    accessOf (load r (addr off) bytes) s = [⟨false, get s .rdi + addr off, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, fromView, Size.bytes, get]


theorem viewPointer (ha : admitted forward e m a) {i : Nat} (p : At e s i) : get s .rdi = addr a.view :=
  (p.frame.regs _ (Or.inr (Or.inr (Or.inl rfl)))).trans (ha.2.argValues 0 (by simp [argsList]))

def readAt (a : Args) (d : Nat) : DataAccess := ⟨false,addr (a.view+d),8⟩

theorem loadField (he : Entry m a) (ha : admitted forward e m a) {i : Nat} (p : At e s i) (same : s.mem = e.cpu.mem)
    (d : Nat) (r : GPR) (k : Nat) (code : instrAt forward i = some (load r (addr d) k))
    (fits : i+k ≤ 63) (hw : d+8 ≤ 16) (dead : ¬kept r) :
    At e (next (put s r (addr (u64At m (a.view+d)))) k) (i+k) ∧
    Fragment forward e s (next (put s r (addr (u64At m (a.view+d)))) k) [i] [readAt a d] := by
  have ptr := viewPointer ha p
  refine ⟨(p.write dead _).next _,single ha p code fits ?_ ?_ ⟨rfl,rfl⟩⟩
  · rw [loadStep _ _ _ _ p.frame.live,viewWord ha same ptr d (headerFit he hw)]
  · rw [viewRead,ptr,← show addr (a.view+d) = addr a.view + addr d from BitVec.ofNat_add ..];rfl

theorem afterStore {e : Env} {a : Args} {m : Memory} (ha : admitted forward e m a)
    {mem : Mem} (unchanged : ∀ p, ¬writable m a p → mem.read p = m p) :
    bytesLoaded (bytes forward) e.base mem := by
  have hcode : bytesLoaded (bytes forward) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.text,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (bytes forward).size := j.isLt; have := size forward; omega)]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

def returnAddress (e : Env) : Val := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)


end Lantern.Proofs.X86_64.RlpHeader

import LanternProofs.X86_64.lantern_all_zero.Execution

namespace Lantern.Proofs.X86_64.lantern_all_zero

open X86 Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_all_zero
open Lantern.Reference Lantern.Reference.AllZero
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxRecDepth 2048
set_option maxHeartbeats 2800000

abbrev Trace := List (Val × Instr)

private structure Fragment (e : Env) (s : Cpu) (trace : Trace) (f : Cpu)
    (accesses : List DataAccess) : Prop where
  run : Run e.fetch s trace f
  access : accessList (observe s (trace.map Prod.snd)) = accesses
  stack : ∀ x ∈ observe s (trace.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp

private theorem Fragment.nil (e : Env) (s : Cpu) : Fragment e s [] s [] :=
  ⟨Run.nil s, rfl, by simp [observe]⟩

private theorem Fragment.cons {e : Env} {s t f : Cpu} {i : Instr}
    {trace : Trace} {here later : List DataAccess}
    (hl : Live s) (hf : e.fetch s = some i) (hs : step i s = t)
    (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (ha : accessOf i s = here) (hr : Fragment e t trace f later) :
    Fragment e s ((s.rip, i) :: trace) f (here ++ later) := by
  refine ⟨Run.step hl hf (hs ▸ hr.run), ?_, ?_⟩
  · simp only [List.map_cons, observe, hs, accessList, List.flatMap_cons, ha]
    rw [show List.flatMap (fun x => accessOf x.2 x.1) (observe t (trace.map Prod.snd)) = later from hr.access]
  · intro x hx
    simp only [List.map_cons, observe, hs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hsp
    · exact hr.stack _ hx

private theorem Fragment.append {e : Env} {s t f : Cpu}
    {xs ys : Trace} {ax ay : List DataAccess}
    (hx : Fragment e s xs t ax) (hy : Fragment e t ys f ay) :
    Fragment e s (xs ++ ys) f (ax ++ ay) := by
  refine ⟨hx.run.append hy.run, ?_, ?_⟩
  · rw [List.map_append, observe_append, run_foldl_eq hx.run]
    simp only [accessList, List.flatMap_append]
    change accessList (observe s (xs.map Prod.snd)) ++ accessList (observe t (ys.map Prod.snd)) = _
    rw [hx.access, hy.access]
  · simp only [List.map_append, observe_append, run_foldl_eq hx.run, List.mem_append]
    exact fun x h => h.elim (hx.stack x) (hy.stack x)

private theorem stepAt {e : Env} (hm : Match e) {s t f : Cpu}
    (hload : bytesLoaded bytes0 e.base s.mem) {off : Nat} {i : Instr}
    {trace : Trace} {here later : List DataAccess}
    (hpc : s.rip = e.base + addr off) (hin : instrAt off = some i)
    (hsize : off + i.len ≤ 31) (hl : Live s) (hs : step i s = t)
    (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (ha : accessOf i s = here) (hr : Fragment e t trace f later) :
    Fragment e s ((e.base + addr off, i) :: trace) f (here ++ later) := by
  simpa only [hpc] using Fragment.cons hl (fetch hm hload hpc hin hsize) hs hsp ha hr

private def Carry (s t : Cpu) : Prop :=
  t.ms = s.ms ∧ t.flags.df = s.flags.df ∧ floatingState t = floatingState s ∧
  ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → t.regs.get g = s.regs.get g

private theorem Carry.refl (s : Cpu) : Carry s s :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

private theorem Carry.trans {s t u : Cpu} (h₁ : Carry s t) (h₂ : Carry t u) : Carry s u :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    fun g h1 h2 h3 => (h₂.2.2.2 g h1 h2 h3).trans (h₁.2.2.2 g h1 h2 h3)⟩

private theorem carryClear (s : Cpu) : Carry s (next (put (logic s .d 0) .rax 0) 2) :=
  ⟨rfl, rfl, rfl, fun g hn _ _ => regs_set_ne s.regs _ g (Ne.symm hn) _⟩

private theorem Carry.rsp {s t : Cpu} (h : Carry s t) : t.regs.get .rsp = s.regs.get .rsp :=
  h.2.2.2 _ (by decide) (by decide) (by decide)

private theorem Carry.rdx {s t : Cpu} (h : Carry s t) : t.regs.get .rdx = s.regs.get .rdx :=
  h.2.2.2 _ (by decide) (by decide) (by decide)

private structure Scan (e : Env) (m : Memory) (a : Args) (k : Nat) (s : Cpu) : Prop where
  pc : s.rip = e.base + 5#64
  mem : s.mem = e.cpu.mem
  carry : Carry e.cpu s
  ptr : s.regs.get .rdi = addr (a.bytes + k)
  remaining : s.regs.get .rsi = addr (count m a - k)
  acc : s.regs.get .rax = byte (accumulated m a.bytes k)

private def startTrace (base : Val) : Trace := [(base + 0#64, iLoad), (base + 3#64, iZero)]

private def stepTrace (base : Val) : Trace :=
  [(base + 5#64, iCount), (base + 8#64, iExit), (base + 10#64, iOr),
    (base + 12#64, iInc), (base + 15#64, iDec), (base + 18#64, iBack)]

private def scanTrace (base : Val) : Nat → Trace
  | 0 => []
  | n + 1 => scanTrace base n ++ stepTrace base

private def scanAccesses (p : Nat) : Nat → List DataAccess
  | 0 => []
  | k + 1 => scanAccesses p k ++ [⟨false, addr (p + k), 1⟩]

private def endTrace (base : Val) : Trace :=
  [(base + 5#64, iCount), (base + 8#64, iExit), (base + 20#64, iTest),
    (base + 22#64, iSet), (base + 25#64, iStore), (base + 28#64, iZero), (base + 30#64, iRet)]

private theorem access_load (s : Cpu) :
    accessOf iLoad s = [⟨false, s.regs.get .rsi, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

private theorem access_or (s : Cpu) :
    accessOf iOr s = [⟨false, s.regs.get .rdi, 1⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

private theorem access_store (s : Cpu) :
    accessOf iStore s = [⟨true, s.regs.get .rdx, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

private theorem initScan (e : Env) (m : Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem) :
    ∃ s, Fragment e e.cpu (startTrace e.base) s [⟨false, addr a.length, 8⟩] ∧ Scan e m a 0 s := by
  have hpc : e.cpu.rip = e.base + addr 0 := by rw [ha.pc, hm.offset]
  have hrdi : e.cpu.regs.get .rdi = addr a.bytes := ha.argValues 0 (by change 0 < 3; decide)
  have hrsi : e.cpu.regs.get .rsi = addr a.length := ha.argValues 1 (by change 1 < 3; decide)
  have hcount : e.cpu.mem.readSize .q (e.cpu.regs.get .rsi) = addr (count m a) := by
    rw [hrsi]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.memory he.lenFits
  let s₁ := next (put e.cpu .rsi (addr (count m a))) 3
  have h₁ : step iLoad e.cpu = s₁ := by rw [load _ ha.live, hcount]
  let s₂ := next (put (logic s₁ .d 0) .rax 0) 2
  have h₂ : step iZero s₁ = s₂ := clear s₁ (show Live s₁ from ha.live)
  have p₁ : s₁.rip = e.base + addr 3 := by simp [s₁, hpc, BitVec.add_assoc] <;> rfl
  have c₁ : Carry e.cpu s₁ := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro g _ _ hn
    simp [s₁, regs_set_ne, Ne.symm hn]
  have c₂ : Carry s₁ s₂ := by
    apply carryClear
  refine ⟨s₂, ?_, ?_⟩
  · have f₂ : Fragment e s₁ [(e.base + addr 3, iZero)] s₂ [] :=
      stepAt hm (s := s₁) (off := 3) (i := iZero) hload p₁ rfl (by decide) ha.live h₂ c₁.rsp rfl (Fragment.nil e s₂)
    exact stepAt hm (s := e.cpu) (off := 0) (i := iLoad) hload hpc rfl (by decide) ha.live h₁ rfl (by rw [access_load, hrsi]) f₂
  · refine ⟨?_, rfl, c₁.trans c₂, ?_, ?_, ?_⟩
    · simp [s₂, logic, p₁, BitVec.add_assoc] <;> rfl
    · simp [s₂, s₁, logic, regs_set_ne, hrdi]
    · simp [s₂, s₁, logic, regs_set_ne, regs_set_same]
    · simp [s₂, logic, regs_set_same, accumulated]

private theorem scanOne (e : Env) (m : Memory) (a : Args)
    (hm : Match e) (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem) {k : Nat} (hk : k < count m a)
    {s : Cpu} (h : Scan e m a k s) :
    ∃ t, Fragment e s (stepTrace e.base) t [⟨false, addr (a.bytes + k), 1⟩] ∧
      Scan e m a (k + 1) t := by
  have hl : Live s := h.carry.1.trans ha.live
  have hlt : count m a - k < 2 ^ 64 := by
    have hc := u64At_lt m a.length
    change count m a < _ at hc
    omega
  have hne : addr (count m a - k) ≠ 0 := by
    intro hz
    have hz' := congrArg BitVec.toNat hz
    simp [Nat.mod_eq_of_lt hlt] at hz'
    omega
  let s₁ := next (logic s .q (s.regs.get .rsi)) 3
  have h₁ : step iCount s = s₁ := countTest s hl
  have p₁ : s₁.rip = e.base + addr 8 := by simp [s₁, logic, h.pc, BitVec.add_assoc] <;> rfl
  have z₁ : s₁.flags.zf = false := by
    change (logic s .q (s.regs.get .rsi)).flags.zf = false
    rw [countZero, h.remaining, decide_eq_false hne]
  let s₂ := next s₁ 2
  have h₂ : step iExit s₁ = s₂ := by
    rw [exit s₁ (show Live s₁ from hl) (by simp [z₁]), z₁]
    rfl
  have p₂ : s₂.rip = e.base + addr 10 := by simp [s₂, p₁, BitVec.add_assoc] <;> rfl
  have hc₂ : s₂.regs.get .rax = byte (accumulated m a.bytes k) := h.acc
  let v := byte (accumulated m a.bytes (k + 1))
  let s₃ := next (put (logic s₂ .b v) .rax v) 2
  have h₃ : step iOr s₂ = s₃ := by
    rw [accOr s₂ hl _ hc₂]
    have hbyte : s₂.mem.read (s₂.regs.get .rdi) = m (addr (a.bytes + k)) := by
      change s.mem.read (s.regs.get .rdi) = _
      rw [h.mem, h.ptr, ha.memory]
    simp only [s₃, v, accumulated, hbyte]
  have p₃ : s₃.rip = e.base + addr 12 := by simp [s₃, logic, p₂, BitVec.add_assoc] <;> rfl
  let s₄ := next { put s₃ .rdi (s₃.regs.get .rdi + 1) with flags := Flags.inc .q (s₃.regs.get .rdi) s₃.flags } 3
  have h₄ : step iInc s₃ = s₄ := inc _ hl
  have p₄ : s₄.rip = e.base + addr 15 := by simp [s₄, p₃, BitVec.add_assoc] <;> rfl
  let s₅ := next { put s₄ .rsi (s₄.regs.get .rsi - 1) with flags := Flags.dec .q (s₄.regs.get .rsi) s₄.flags } 3
  have h₅ : step iDec s₄ = s₅ := dec _ hl
  have p₅ : s₅.rip = e.base + addr 18 := by simp [s₅, p₄, BitVec.add_assoc] <;> rfl
  let s₆ := next s₅ (-13)
  have h₆ : step iBack s₅ = s₆ := by
    have hcan := bytesLoaded_canonical_at hload 5 (by rw [imageSize]; decide)
    refine back s₅ hl ?_
    rw [p₅, BitVec.add_assoc, BitVec.add_assoc]
    exact hcan
  have hp₆ : s₆.rip = e.base + 5#64 := by
    rw [show s₆.rip = s₅.rip + (-13) from rfl, p₅, BitVec.add_assoc]
    rfl
  have hrsp₃ : s₃.regs.get .rsp = e.cpu.regs.get .rsp := by
    simpa [s₃, s₂, s₁, logic, regs_set_ne] using h.carry.rsp
  have hrsp₄ : s₄.regs.get .rsp = e.cpu.regs.get .rsp := by
    simpa [s₄, regs_set_ne] using hrsp₃
  have hrsp₅ : s₅.regs.get .rsp = e.cpu.regs.get .rsp := by
    simpa [s₅, regs_set_ne] using hrsp₄
  have hloaded : bytesLoaded bytes0 e.base s.mem := h.mem ▸ hload
  have hacc₂ : accessOf iOr s₂ = [⟨false, addr (a.bytes + k), 1⟩] := by
    rw [access_or]
    exact congrArg (fun p => [DataAccess.mk false p 1]) h.ptr
  refine ⟨s₆, ?_, ?_⟩
  · have f₅ : Fragment e s₅ [(e.base + addr 18, iBack)] s₆ [] :=
      stepAt hm (s := s₅) (off := 18) (i := iBack) hloaded p₅ rfl (by decide) hl h₆ hrsp₅ rfl (Fragment.nil e s₆)
    have f₄ := stepAt hm (s := s₄) (off := 15) (i := iDec) hloaded p₄ rfl (by decide) hl h₅ hrsp₄ (show accessOf iDec s₄ = [] by rfl) f₅
    have f₃ := stepAt hm (s := s₃) (off := 12) (i := iInc) hloaded p₃ rfl (by decide) hl h₄ hrsp₃ (show accessOf iInc s₃ = [] by rfl) f₄
    have f₂ := stepAt hm (s := s₂) (off := 10) (i := iOr) hloaded p₂ rfl (by decide) hl h₃ h.carry.rsp hacc₂ f₃
    have f₁ := stepAt hm (s := s₁) (off := 8) (i := iExit) hloaded p₁ rfl (by decide) hl h₂ h.carry.rsp (show accessOf iExit s₁ = [] by rfl) f₂
    exact stepAt hm (s := s) (off := 5) (i := iCount) hloaded h.pc rfl (by decide) hl h₁ h.carry.rsp rfl f₁
  · refine ⟨hp₆, h.mem, h.carry.trans ?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, rfl, rfl, fun g hax hdi hsi => ?_⟩
      simp [s₆, s₅, s₄, s₃, s₂, s₁, logic, regs_set_ne, Ne.symm hax, Ne.symm hdi, Ne.symm hsi]
    · simpa [s₆, s₅, s₄, s₃, s₂, s₁, logic, regs_set_ne, regs_set_same, h.ptr,
        ← BitVec.ofNat_add, Nat.add_assoc]
    · have hs : count m a - k = count m a - (k + 1) + 1 := by omega
      simp [s₆, s₅, s₄, s₃, s₂, s₁, logic, regs_set_ne, regs_set_same, h.remaining, hs, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    · simp [s₆, s₅, s₄, s₃, logic, regs_set_ne, regs_set_same, v]

private theorem scanPrefix (e : Env) (m : Memory) (a : Args)
    (hm : Match e) (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem) (s : Cpu) (hs : Scan e m a 0 s)
    (k : Nat) (hk : k ≤ count m a) :
    ∃ t, Fragment e s (scanTrace e.base k) t (scanAccesses a.bytes k) ∧ Scan e m a k t := by
  induction k with
  | zero => exact ⟨s, Fragment.nil e s, hs⟩
  | succ k ih =>
    obtain ⟨u, fu, hu⟩ := ih (by omega)
    obtain ⟨t, ft, ht⟩ := scanOne e m a hm ha hload (by omega) hu
    exact ⟨t, fu.append ft, ht⟩

private theorem stackSlot (e : Env) (hm : Match e) {k : Nat} (hk : k < 8) :
    stack e (e.cpu.regs.get .rsp + addr k) := by
  unfold stack stackLow
  rw [hm.bound]
  change (e.cpu.regs.get .rsp + addr k - (e.cpu.regs.get .rsp + (8#64) - (8#64))).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show k < 2^64 by omega)]
  exact hk

private theorem loadedAfterWrite (e : Env) (m : Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem) (v : Val) :
    bytesLoaded bytes0 e.base (e.cpu.mem.writeSize .q (addr a.out) v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged _ _ _ he.outFits]
  · exact (hload.2 k).2
  · intro hw
    apply ha.dataApart _ hw
    unfold code
    rw [hm.size, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have hb : k.val < bytes0.size := k.isLt; have hn := imageSize; omega)]
    exact k.isLt

private theorem returnAfterWrite (e : Env) (m : Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m) (v : Val) :
    (e.cpu.mem.writeSize .q (addr a.out) v).readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  let p := (e.cpu.regs.get .rsp).toNat
  have hs : Fits p 8 := ha.stackFits.2
  have ha' : addr p = e.cpu.regs.get .rsp := by simp [p, BitVec.ofNat_toNat]
  have hR := readSize_q_eq_ofNat_u64At e.cpu.mem e.cpu.mem.read p (fun _ => rfl) hs
  let newMem := e.cpu.mem.writeSize .q (addr a.out) v
  have hW := readSize_q_eq_ofNat_u64At newMem newMem.read p (fun _ => rfl) hs
  have hq : u64At newMem.read p = u64At e.cpu.mem.read p := by
    apply readLE_agree
    intro k hk
    have ha'' : addr (p + k) = e.cpu.regs.get .rsp + addr k := by
      change BitVec.ofNat 64 (p + k) = _
      rw [BitVec.ofNat_add]
      exact congrArg (· + addr k) ha'
    apply writeSize_q_unchanged _ _ _ he.outFits
    rw [ha'']
    exact (ha.stackApart _ (stackSlot e hm hk)).2.2
  change newMem.readSize .q _ = _
  rw [← ha', hW, hR, hq]

private def finishTestTrace (base : Val) : Trace :=
  [(base + 5#64, iCount), (base + 8#64, iExit), (base + 20#64, iTest),
    (base + 22#64, iSet)]

private def finishStoreTrace (base : Val) : Trace :=
  [(base + 25#64, iStore), (base + 28#64, iZero), (base + 30#64, iRet)]

private theorem finishTest (e : Env) (m : Memory) (a : Args)
    (hm : Match e)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem) {s : Cpu} (h : Scan e m a (count m a) s) :
    ∃ t, Fragment e s (finishTestTrace e.base) t [] ∧
      t.rip = e.base + addr 25 ∧ t.mem = e.cpu.mem ∧ Carry e.cpu t ∧
      t.regs.get .rax = addr (flag m a) := by
  have hl : Live s := h.carry.1.trans ha.live
  have hc : s.regs.get .rsi = 0 := by simpa using h.remaining
  let s₁ := next (logic s .q (s.regs.get .rsi)) 3
  have h₁ : step iCount s = s₁ := countTest s hl
  have p₁ : s₁.rip = e.base + addr 8 := by simp [s₁, logic, h.pc, BitVec.add_assoc] <;> rfl
  have z₁ : s₁.flags.zf = true := by
    change (logic s .q (s.regs.get .rsi)).flags.zf = true
    rw [countZero, hc]
    decide
  let s₂ := next s₁ 12
  have h₂ : step iExit s₁ = s₂ := by
    have hc₁ : canonical (s₁.rip + 2 + 10) = true := by
      rw [p₁, BitVec.add_assoc, BitVec.add_assoc]
      exact bytesLoaded_canonical_at hload 20 (by rw [imageSize]; decide)
    rw [exit s₁ (show Live s₁ from hl) (fun _ => hc₁), z₁]
    rfl
  have p₂ : s₂.rip = e.base + addr 20 := by simp [s₂, p₁, BitVec.add_assoc] <;> rfl
  let acc := accumulated m a.bytes (count m a)
  have ha₂ : s₂.regs.get .rax = byte acc := h.acc
  let s₃ := next (logic s₂ .b (byte acc)) 2
  have h₃ : step iTest s₂ = s₃ := accTest s₂ (show Live s₂ from hl) acc ha₂
  have p₃ : s₃.rip = e.base + addr 22 := by simp [s₃, logic, p₂, BitVec.add_assoc] <;> rfl
  have ha₃ : s₃.regs.get .rax = byte acc := ha₂
  have hflag : (if s₃.flags.zf then 1 else 0 : Val) = addr (flag m a) := by
    change (if (logic s₂ .b (byte acc)).flags.zf then 1 else 0 : Val) = addr (flag m a)
    rw [accZero]
    by_cases hz : acc = 0
    · have ho := (accumulated_ref m a).mp hz
      simp [flag, hz, ho]
    · have ho : allZeroBytes m a = false := Bool.eq_false_iff.mpr (mt (accumulated_ref m a).mpr hz)
      have hn : acc ≠ 0#8 := hz
      simp [flag, hn, ho]
  let s₄ := next (put s₃ .rax (addr (flag m a))) 3
  have h₄ : step iSet s₃ = s₄ := by rw [accFlag s₃ (show Live s₃ from hl) acc ha₃, hflag]
  have p₄ : s₄.rip = e.base + addr 25 := by simp [s₄, p₃, BitVec.add_assoc] <;> rfl
  have hload₀ : bytesLoaded bytes0 e.base s.mem := h.mem ▸ hload
  have hs₄ : Carry s s₄ := by
    refine ⟨rfl, rfl, rfl, fun g hn _ _ => ?_⟩
    simp [s₄, s₃, s₂, s₁, logic, regs_set_ne, Ne.symm hn]
  have ha₄ : s₄.regs.get .rax = addr (flag m a) := by
    change (s₃.regs.set .rax (addr (flag m a))).get .rax = _
    exact regs_set_same s₃.regs .rax (addr (flag m a))
  refine ⟨s₄, ?_, p₄, h.mem, h.carry.trans hs₄, ha₄⟩
  have f₃ := stepAt hm (s := s₃) (off := 22) (i := iSet) hload₀ p₃ rfl (by decide)
    hl h₄ h.carry.rsp (show accessOf iSet s₃ = [] by rfl) (Fragment.nil e s₄)
  have f₂ := stepAt hm (s := s₂) (off := 20) (i := iTest) hload₀ p₂ rfl (by decide)
    hl h₃ h.carry.rsp (show accessOf iTest s₂ = [] by rfl) f₃
  have f₁ := stepAt hm (s := s₁) (off := 8) (i := iExit) hload₀ p₁ rfl (by decide)
    hl h₂ h.carry.rsp (show accessOf iExit s₁ = [] by rfl) f₂
  exact stepAt hm (s := s) (off := 5) (i := iCount) hload₀ h.pc rfl (by decide)
    hl h₁ h.carry.rsp rfl f₁

private theorem finishStore (e : Env) (m : Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem) (s₄ : Cpu)
    (p₄ : s₄.rip = e.base + addr 25) (hmem : s₄.mem = e.cpu.mem)
    (hc : Carry e.cpu s₄) (hval : s₄.regs.get .rax = addr (flag m a)) :
    ∃ f, Fragment e s₄ (finishStoreTrace e.base) f
        [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
      Returned e f ∧ floatingState f = floatingState e.cpu ∧
      f.regs.get .rax = 0 ∧ f.mem = e.cpu.mem.writeSize .q (addr a.out) (addr (flag m a)) := by
  have hl : Live s₄ := hc.1.trans ha.live
  have ho : e.cpu.regs.get .rdx = addr a.out := ha.argValues 2 (by change 2 < 3; decide)
  have hrsp₄ := hc.rsp
  have hout₄ := hc.rdx.trans ho
  let output := e.cpu.mem.writeSize .q (addr a.out) (addr (flag m a))
  let s₅ := next { s₄ with mem := output } 3
  have h₅ : step iStore s₄ = s₅ := by
    rw [store s₄ (show Live s₄ from hl), hout₄]
    rw [hval, hmem]
  have p₅ : s₅.rip = e.base + addr 28 := by simp [s₅, p₄, BitVec.add_assoc] <;> rfl
  let s₆ := next (put (logic s₅ .d 0) .rax 0) 2
  have h₆ : step iZero s₅ = s₆ := clear s₅ (show Live s₅ from hl)
  have p₆ : s₆.rip = e.base + addr 30 := by simp [s₆, logic, p₅, BitVec.add_assoc] <;> rfl
  have hrsp₆ : s₆.regs.get .rsp = e.cpu.regs.get .rsp := by simpa [s₆, s₅, logic, regs_set_ne] using hrsp₄
  have hm₆ : s₆.mem = output := rfl
  have hret : s₆.mem.readSize .q (s₆.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hm₆, hrsp₆]
    exact returnAfterWrite e m a he hm ha _
  let f := { put s₆ .rsp (s₆.regs.get .rsp + 8) with rip := s₆.mem.readSize .q (s₆.regs.get .rsp) }
  have hf : step iRet s₆ = f := ret s₆ (show Live s₆ from hl) (hret ▸ ha.returnCanonical)
  have hloaded₀ : bytesLoaded bytes0 e.base s₄.mem := hmem ▸ hload
  have hloaded₁ : bytesLoaded bytes0 e.base output := loadedAfterWrite e m a he hm ha hload _
  have hc₆ : Carry e.cpu s₆ := by
    apply hc.trans
    refine ⟨rfl, rfl, rfl, fun g hax _ _ => ?_⟩
    simp [s₆, s₅, logic, regs_set_ne, Ne.symm hax]
  refine ⟨f, ?_, ?_, hc₆.2.2.1, ?_, rfl⟩
  · have ar : accessOf iRet s₆ = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      change [DataAccess.mk false (s₆.regs.get .rsp) 8] = _
      rw [hrsp₆]
    have f₆ := stepAt hm (s := s₆) (off := 30) (i := iRet) hloaded₁ p₆ rfl (by decide) hl hf hrsp₆ ar (Fragment.nil e f)
    have f₅ := stepAt hm (s := s₅) (off := 28) (i := iZero) hloaded₁ p₅ rfl (by decide) hl h₆ hrsp₄ (show accessOf iZero s₅ = [] by rfl) f₆
    have a₄ : accessOf iStore s₄ = [⟨true, addr a.out, 8⟩] := by rw [access_store, hout₄]
    exact stepAt hm (s := s₄) (off := 25) (i := iStore) hloaded₀ p₄ rfl (by decide) hl h₅ hrsp₄ a₄ f₅
  · refine ⟨hret, ?_, ?_, hc₆.2.1.trans ha.direction⟩
    · simp [f, regs_set_same, hrsp₆]
    · intro g hg
      have hne : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rdi ∧ g ≠ .rsi := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [show f.regs.get g = s₆.regs.get g from regs_set_ne _ _ _ (Ne.symm hne.1) _]
      exact hc₆.2.2.2 _ hne.2.1 hne.2.2.1 hne.2.2.2
  · simp [f, s₆, logic, regs_set_ne, regs_set_same]

private theorem finish (e : Env) (m : Memory) (a : Args)
    (he : Entry m a) (hm : Match e)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem) {s : Cpu} (h : Scan e m a (count m a) s) :
    ∃ f, Fragment e s (endTrace e.base) f
        [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
      Returned e f ∧ floatingState f = floatingState e.cpu ∧
      f.regs.get .rax = 0 ∧ f.mem = e.cpu.mem.writeSize .q (addr a.out) (addr (flag m a)) := by
  obtain ⟨t, ht, p, hmem, hc, hv⟩ := finishTest e m a hm ha hload h
  obtain ⟨f, hf, hr⟩ := finishStore e m a he hm ha hload t p hmem hc hv
  exact ⟨f, ht.append hf, hr⟩

private def allTrace (e : Env) (n : Nat) : Trace :=
  (startTrace e.base ++ scanTrace e.base n) ++ endTrace e.base

private def allAccesses (e : Env) (a : Args) (n : Nat) : List DataAccess :=
  ([⟨false, addr a.length, 8⟩] ++ scanAccesses a.bytes n) ++
     [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩]

private theorem scanNoTransfer (base : Val) (n : Nat) :
    ∀ p ∈ scanTrace base n, isCall p.2 = false ∧ isReturn p.2 = false := by
  induction n with
  | zero => simp [scanTrace]
  | succ n ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih _ hp
    · simp [stepTrace] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem allCloses (e : Env) (n : Nat) : closes 0 (allTrace e n) = true := by
  have hx : endTrace e.base =
      [(e.base + 5#64, iCount), (e.base + 8#64, iExit), (e.base + 20#64, iTest),
        (e.base + 22#64, iSet), (e.base + 25#64, iStore), (e.base + 28#64, iZero)] ++
        [(e.base + 30#64, iRet)] := rfl
  rw [allTrace, hx, ← List.append_assoc]
  apply closes_append_ret _ rfl
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · simp [startTrace] at hp
      rcases hp with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact scanNoTransfer _ _ _ hp
  · simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem allNoCall (e : Env) (n : Nat) :
    ∀ p ∈ allTrace e n, isCall p.2 = false := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · simp [startTrace] at hp
      rcases hp with rfl | rfl <;> rfl
    · exact (scanNoTransfer _ _ _ hp).1
  · simp [endTrace] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem allLength (e : Env) (n : Nat) : (allTrace e n).length = 6 * n + 9 := by
  have h : (scanTrace e.base n).length = 6 * n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [scanTrace, stepTrace, ih, Nat.mul_succ]
  simp [allTrace, startTrace, endTrace, h]

private structure Replay (e : Env) (m : Memory) (a : Args) (f : Cpu) : Prop where
  fragment : Fragment e e.cpu (allTrace e (count m a)) f (allAccesses e a (count m a))
  returned : machine.returned e f
  status : f.regs.get .rax = 0
  memory : f.mem = e.cpu.mem.writeSize .q (addr a.out) (addr (flag m a))

private theorem replay (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : Admit e m a) :
    ∃ f, Replay e m a f := by
  have hload := ha.1.loaded ▸ ha.2.loaded
  obtain ⟨s, hs, si⟩ := initScan e m a he ha.1 ha.2 hload
  obtain ⟨t, ht, ti⟩ := scanPrefix e m a ha.1 ha.2 hload s si (count m a) (Nat.le_refl _)
  obtain ⟨f, hf, habi, hfp, hstatus, hmem⟩ := finish e m a he ha.1 ha.2 hload ti
  exact ⟨f, (hs.append ht).append hf, ⟨habi, hfp⟩, hstatus, hmem⟩

private theorem traceExact (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : Admit e m a)
    {f : Cpu} {trace : Trace} (hw : Run e.fetch e.cpu trace f) (hc : closes 0 trace = true) :
    trace = allTrace e (count m a) ∧ Replay e m a f := by
  obtain ⟨t, h⟩ := replay e m a he ha
  obtain ⟨htrace, rfl⟩ := closes_unique hw hc h.fragment.run (allCloses e _)
  exact ⟨htrace, h⟩

/-- The instruction trace at a linked leaf placement and public count. -/
def linkedTrace (base : Val) (n : Nat) : List (Val × Instr) :=
  (startTrace base ++ scanTrace base n) ++ endTrace base

theorem linkedTraceNoCall (e : Env) (n : Nat) :
    ∀ p ∈ linkedTrace e.base n, isCall p.2 = false :=
  allNoCall e n

/-- Raw ordered accesses, before an enclosing caller applies its stack and code filters. -/
def linkedAccesses (rsp : Val) (a : Args) (n : Nat) : List DataAccess :=
  ([⟨false, addr a.length, 8⟩] ++
    (List.range n).map (fun k => ⟨false, addr (a.bytes + k), 1⟩)) ++
    [⟨true, addr a.out, 8⟩, ⟨false, rsp, 8⟩]

/-- Reuse the actual leaf replay to expose the ordered trace, all data accesses,
and stack pointer before each retirement, including RET. -/
theorem linkedObservations (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : Admit e m a)
    {f : Cpu} {trace : List (Val × Instr)}
    (hr : Run e.fetch e.cpu trace f) (hc : closes 0 trace = true) :
    trace = linkedTrace e.base (count m a) ∧
    accessList (observe e.cpu (trace.map Prod.snd)) = linkedAccesses (e.cpu.regs.get .rsp) a (count m a) ∧
    (∀ x ∈ observe e.cpu (trace.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  obtain ⟨rfl, h⟩ := traceExact e m a he ha hr hc
  refine ⟨rfl, h.fragment.access.trans ?_, h.fragment.stack⟩
  have hscan (n : Nat) : scanAccesses a.bytes n = (List.range n).map
      (fun k => ⟨false, addr (a.bytes + k), 1⟩) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [scanAccesses, List.range_succ, List.map_append, ih, List.map_singleton]
  rw [allAccesses, linkedAccesses, hscan]

private theorem read_access_bytes (base n : Nat) (hfit : Fits base n) (p : Val) :
    p ∈ (DataAccess.mk false (addr base) n).addresses → Within base n p := by
  intro hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  exact within_of_add hfit (List.mem_range.mp hj)

private theorem scanReads (a : Args) (n : Nat) (hfit : Fits a.bytes n) (p : Val) :
    p ∈ (scanAccesses a.bytes n).flatMap DataAccess.addresses → Within a.bytes n p := by
  intro hp
  induction n with
  | zero => cases hp
  | succ n ih =>
    simp only [scanAccesses, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hp
    rcases hp with hp | hp
    · have hw := ih (by unfold Fits at *; omega) hp
      exact ⟨hw.1, by have := hw.2; omega⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hzero : j = 0 := by have h : j < 1 := List.mem_range.mp hj; omega
      subst j
      simpa [BitVec.ofNat_add] using
        (within_of_add hfit (j := n) (Nat.lt_succ_self _))

private theorem scanFilters (base n : Nat) :
    (scanAccesses base n).filter (fun a => a.write == false) = scanAccesses base n ∧
    (scanAccesses base n).filter (fun a => a.write == true) = [] := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [scanAccesses, List.filter_append, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private theorem readProjected (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : Admit e m a)
    (f : Cpu) (hr : Replay e m a f) (p : Val) :
    p ∈ (project e f (allTrace e (count m a))).reads → readable m a p := by
  intro hp
  simp only [project, dataBytes] at hp
  rw [hr.fragment.access] at hp
  have hp' := (List.mem_filter.mp hp)
  dsimp only [allAccesses] at hp'
  simp only [List.filter_append, List.filter_cons, List.filter_nil, beq_self_eq_true,
    show (false == true) = false from rfl, show (true == false) = false from rfl,
    Bool.false_eq_true, ite_true, ite_false, List.nil_append,
    (scanFilters _ _).1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at hp'
  rcases hp'.1 with (hp | hp) | hret
  · exact .inl (read_access_bytes _ _ he.lenFits _ hp)
  · exact .inr (scanReads a _ he.bytesFits _ hp)
  · exfalso
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hret
    have hw := stackSlot e ha.1 (List.mem_range.mp hj)
    simpa [hw] using hp'.2

private theorem writeProjected (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    (f : Cpu) (hr : Replay e m a f) (p : Val) :
    p ∈ (project e f (allTrace e (count m a))).writes → writable m a p := by
  intro hp
  simp only [project, dataBytes] at hp
  rw [hr.fragment.access] at hp
  have hp' := (List.mem_filter.mp hp).1
  dsimp only [allAccesses] at hp'
  simp only [List.filter_append, List.filter_cons, List.filter_nil, beq_self_eq_true,
    show (false == true) = false from rfl, show (true == false) = false from rfl,
    Bool.false_eq_true, ite_true, ite_false, List.nil_append,
    (scanFilters _ _).2, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp'
  exact within_of_add he.outFits (List.mem_range.mp hj)

private theorem outputFrame (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : Admit e m a)
    (f : Cpu) (hr : Replay e m a f) (p : Val) (hp : ¬writable m a p) :
    f.mem.read p = m p := by
  rw [hr.memory, ← ha.2.memory p]
  exact writeSize_q_unchanged _ _ _ he.outFits _ hp

private theorem projectedNoCall (e : Env) (n : Nat) (s : Cpu) :
    calls e (observe s ((allTrace e n).map Prod.snd)) = [] := by
  apply calls_eq_nil_of_no_call
  intro p hp
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp (observe_mem_snd hp)
  rw [← heq]
  exact allNoCall _ _ _ hq

theorem equal : AllZero.spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨f, hr⟩ := replay e m a he ha
  refine ⟨⟨f, _, allTrace e (count m a), hr.fragment.run, allCloses e _, rfl⟩, ?_⟩
  intro g run hrun
  change Cpu at g
  change Exec e g run at hrun
  obtain ⟨t, hw, hc, hproj⟩ := hrun
  obtain ⟨rfl, hg⟩ := traceExact e m a he ha hw hc
  rw [hproj]
  refine ⟨⟨?_, ?_, ?_, ?_, fun _ _ h => False.elim h, fun _ => rfl, ?_, ?_, ?_, rfl⟩, hg.returned⟩
  · refine ⟨by simp [project, hg.status, Status.OK], ?_, outputFrame e m a he ha g hg⟩
    have hflag : flag m a < 2^64 := by unfold flag; split <;> decide
    refine ⟨hflag, ?_⟩
    simp only [project, hg.memory, u64At, Mem.writeSize, show Size.q.bytes = 8 from rfl,
      readLE_write8 _ _ _ he.outFits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hflag]
  · exact fun p hp => .inl (writeProjected e m a he g hg p hp)
  · exact fun p hp => .inl (readProjected e m a he ha g hg p hp)
  · exact fun p hp _ _ => outputFrame e m a he ha g hg p hp
  · simp [project, projectedNoCall]
  · apply stackUse_le_of_all e _ 8
    intro x hx
    rw [hg.fragment.stack x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    decide
  · simp [project, allLength, stepBound]

theorem publicTrace : AllZero.spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hp hd hr₁ hr₂
  change Env at e₁ e₂
  change Cpu at f₁ f₂
  change Exec e₁ f₁ r₁ at hr₁
  change Exec e₂ f₂ r₂ at hr₂
  obtain ⟨t₁, hw₁, hc₁, hproj₁⟩ := hr₁
  obtain ⟨t₂, hw₂, hc₂, hproj₂⟩ := hr₂
  obtain ⟨rfl, h₁⟩ := traceExact e₁ m₁ a he₁ ha₁ hw₁ hc₁
  obtain ⟨rfl, h₂⟩ := traceExact e₂ m₂ a he₂ ha₂ hw₂ hc₂
  have hn := count_public m₁ m₂ a he₁ hd
  have hs := hp.2.2.2.2.2.1
  have hfilt : (fun p : Val => !decide (stack e₁ p) && !decide (code e₁ p)) =
      (fun p : Val => !decide (stack e₂ p) && !decide (code e₂ p)) := by
    funext p
    simp only [stack, stackLow, code, hp.1, hp.2.1, hs, ha₁.1.bound, ha₂.1.bound]
  have hraw : allAccesses e₁ a (count m₁ a) = allAccesses e₂ a (count m₂ a) := by
    simp only [allAccesses, hn, hs]
  rw [hproj₁, hproj₂]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, dataBytes]
    rw [h₁.fragment.access, h₂.fragment.access, hraw, hfilt]
  · simp only [project, dataBytes]
    rw [h₁.fragment.access, h₂.fragment.access, hraw, hfilt]
  · simp [project, projectedNoCall]
  · simp [project, allLength, hn]

def controlExecution (e : Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ trace : Trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧ pcs = trace.map Prod.fst

def ControlTrace : Prop :=
    ∀ (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : Cpu) (pcs₁ pcs₂ : List Val),
    Entry m₁ a → Entry m₂ a → Admit e₁ m₁ a → Admit e₂ m₂ a → SamePublic e₁ e₂ →
    (∀ p, readable m₁ a p → ¬secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hd h₁ h₂
  obtain ⟨t₁, hw₁, hc₁, rfl⟩ := h₁
  obtain ⟨t₂, hw₂, hc₂, rfl⟩ := h₂
  rw [(traceExact e₁ m₁ a he₁ ha₁ hw₁ hc₁).1, (traceExact e₂ m₂ a he₂ ha₂ hw₂ hc₂).1]
  simp only [allTrace, count_public m₁ m₂ a he₁ hd, hp.1]

set_option maxRecDepth 4096 in
theorem nonVacuity : ∃ e m a, AllZero.spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000
  let rsp : Val := 0x10008
  let a : Args := ⟨0x20000, 0x30000, 0x40000⟩
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs := (((Regs.set default .rdi (addr a.bytes)).set .rsi (addr a.length)).set .rdx (addr a.out)).set .rsp rsp
  let cpu : Cpu := { (default : Cpu) with rip := base, regs := regs, mem := mem }
  let e : Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 instrAt base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
      bound := 8
      entryOffset := 0 }
  have hcnt : count mem.read a = 0 := by decide
  have he : Entry mem.read a := ⟨by decide, by decide, by decide,
    by decide, by change a.bytes + count mem.read a ≤ _; rw [hcnt]; decide,
    by unfold Fits; decide, by unfold Fits; decide, .inl hcnt, by unfold Apart; decide⟩
  refine ⟨e, mem.read, a, he, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  refine { valid := trivial
           loaded := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
           live := rfl
           pc := rfl
           memory := fun _ => rfl
           argCount := by decide
           argFit := ?_
           argValues := ?_
           direction := rfl
           aligned := by decide
           stackFits := by decide
           returnCanonical := by decide
           stackApart := ?_
           dataApart := ?_
           codePerm := fun _ _ => ⟨trivial, trivial⟩
           stackPerm := fun _ _ => ⟨trivial, trivial⟩
           readPerm := fun _ _ => trivial
           writePerm := fun _ _ => ⟨trivial, trivial⟩ }
  · intro x hx
    simp [AllZero.argsList, a] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro i hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | i + 3 => have hlen : (argsList a).length = 3 := rfl; omega
  · intro p hp
    unfold stack stackLow at hp
    rw [show e.cpu.regs.get .rsp = 0x10008#64 by rfl, show e.bound = 8 by rfl] at hp
    have hs : (p - 0x10008#64).toNat < 8 := hp
    have hpr : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by bv_omega
    refine ⟨?_, ?_, ?_⟩
    · change ¬((p - 0x1000#64).toNat < bytes0.size)
      rw [imageSize]
      bv_omega
    · change ¬(Within 0x30000 8 p ∨ Within 0x20000 (count mem.read a) p)
      rw [hcnt]
      unfold Within
      omega
    · change ¬Within 0x40000 8 p
      unfold Within
      omega
  · intro p hp
    change Within 0x40000 8 p at hp
    unfold Within at hp
    change ¬((p - 0x1000#64).toNat < bytes0.size)
    rw [imageSize]
    bv_omega

end Lantern.Proofs.X86_64.lantern_all_zero

namespace Lantern.X86_64.lantern_all_zero

abbrev machine := Lantern.Proofs.X86_64.lantern_all_zero.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_all_zero.stepBound

theorem equal : Lantern.Reference.AllZero.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_all_zero.equal

theorem publicTrace : Lantern.Reference.AllZero.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_all_zero.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AllZero.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_all_zero.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_all_zero.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_all_zero.controlTrace

end Lantern.X86_64.lantern_all_zero

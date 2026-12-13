import LanternProofs.X86_64.lantern_is_merge_transition_complete.Stage

/-! Save the six incoming preserved registers in the actual Bellatrix frame. -/
namespace Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

def savedRegisters : Array GPR := #[.rbx, .rbp, .r12, .r13, .r14, .r15]

def pushOffset (k : Nat) : Nat := if k ≤ 1 then k else 2 * k - 2

def pushLength (k : Nat) : Nat := if k ≤ 1 then 1 else 2

def saveSlot (e : Env) (k : Nat) : Nat := stackBase e + (120 - 8 * k)

def saveInstr (k : Nat) : Instr := ⟨.push .q (.reg savedRegisters[k]!), pushLength k⟩

def floatingState := lantern_all_zero.floatingState

def preservedWord (mem old : Mem) (base : Nat) : Prop :=
  ∀ j < 8, mem.read (addr (base + j)) = old.read (addr (base + j))

structure SavedPrefix (e : Env) (m : Memory) (a : Args) (n : Nat) (s : Cpu) : Prop where
  regs : ∀ g, g ≠ .rsp → s.regs.get g = e.cpu.regs.get g
  rsp : s.regs.get .rsp = e.cpu.regs.get .rsp - addr (8 * n)
  pc : s.rip = e.base + addr (pushOffset n)
  outside : ∀ q, ¬stack e q → s.mem.read q = m q
  slots : ∀ k < n, s.mem.readSize .q (addr (saveSlot e k)) = e.cpu.regs.get savedRegisters[k]!
  returnWord : preservedWord s.mem e.cpu.mem (origin e)
  live : Live s
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem loadedOfOutside {e : Env} {m : Memory} {a : Args} (ha : Admit e m a)
    {s : Cpu} (outside : ∀ q, ¬stack e q → s.mem.read q = m q) :
    loaded a.preset e.base s.mem := by
  have h := ha.entry.loaded
  rw [ha.matching.loaded] at h
  refine ⟨⟨h.1.1, fun i => ⟨(h.1.2 i).1, ?_⟩⟩,
    ⟨h.2.1, fun i => ⟨(h.2.2 i).1, ?_⟩⟩⟩
  · have hi : i.val < 225 := by simpa only [linkedSize] using i.isLt
    have hc := wrapperCodeAt ha hi
    have hn : ¬stack e (e.base + addr i.val) := fun h => (ha.entry.stackApart _ h).1 hc
    rw [outside _ hn, ← ha.entry.memory]
    exact (h.1.2 i).2
  · have hi : i.val < 31 := by simpa only [lantern_all_zero.imageSize] using i.isLt
    have hc : (leafBase e.base + addr i.val - leafBase e.base).toNat < 31 := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi
    rw [outside _ (ha.leafOutside _ hc).1, ← ha.entry.memory]
    exact (h.2.2 i).2

private theorem saveSite (p : Preset) (k : Fin 6) :
    instrAt p (pushOffset k) = some (saveInstr k) ∧
    pushOffset k + (saveInstr k).len ≤ 225 ∧ pushOffset k < 225 ∧
    pushOffset k + pushLength k = pushOffset (k.val + 1) ∧ savedRegisters[k.val]! ≠ .rsp := by
  cases p <;> decide +revert

theorem saveSlotFit {e : Env} {m : Memory} {a : Args} (ha : Admit e m a) {k : Nat} (hk : k < 6) :
    Fits (saveSlot e k) 8 := slotFits ha (by omega : 120 - 8 * k + 8 ≤ 136)

theorem saveSlotInside {e : Env} {m : Memory} {a : Args} (ha : Admit e m a)
    {k : Nat} (hk : k < 6) {q : Lantern.Reference.Address} (hq : Within (saveSlot e k) 8 q) :
    stack e q := slotInside ha (by omega : 120 - 8 * k + 8 ≤ 136) q hq

theorem saveSlotAddr {e : Env} {m : Memory} {a : Args} (ha : Admit e m a) {k : Nat} (hk : k < 6) :
    addr (saveSlot e k) = e.cpu.regs.get .rsp - addr (8 * (k + 1)) := by
  have hor := (originRoom ha).1
  unfold saveSlot stackBase origin addr at *
  bv_omega

theorem readLECongr (m₁ m₂ : Memory) (base bytes : Nat)
    (h : ∀ j < bytes, m₁ (addr (base + j)) = m₂ (addr (base + j))) :
    readLE m₁ base bytes = readLE m₂ base bytes := by
  induction bytes generalizing base with
  | zero => rfl
  | succ n ih =>
    have hz := h 0 (by omega)
    have ht := ih (base + 1) (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (by omega))
    simp only [readLE, byteAt, Nat.add_zero] at hz ⊢
    rw [hz, ht]

theorem sameWord {mem old : Mem} {base : Nat} (hf : Fits base 8)
    (hp : preservedWord mem old base) :
    mem.readSize .q (addr base) = old.readSize .q (addr base) := by
  rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) hf,
      readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) hf]
  exact congrArg addr (readLECongr _ _ _ _ hp)

theorem writeWord (mem : Mem) (base : Nat) (v : Val) (hf : Fits base 8) :
    (mem.writeSize .q (addr base) v).readSize .q (addr base) = v := by
  rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) hf]
  change addr (readLE (mem.writeN (addr base) v 8).read base 8) = v
  rw [readLE_write8 _ _ _ hf]
  exact BitVec.ofNat_toNat 64 v

private theorem saveStep {e : Env} {m : Memory} {a : Args} (ha : Admit e m a)
    {k : Nat} {s : Cpu} (hk : k < 6) (h : SavedPrefix e m a k s) :
    ∃ t, Lantern.Models.X86_64.Run e.fetch s [(e.base + addr (pushOffset k), saveInstr k)] t ∧
      SavedPrefix e m a (k + 1) t ∧
      Observed e s [(e.base + addr (pushOffset k), saveInstr k)] [⟨true, addr (saveSlot e k), 8⟩] := by
  let reg := savedRegisters[k]!
  let t : Cpu := { s with
    regs := s.regs.set .rsp (addr (saveSlot e k))
    mem := s.mem.writeSize .q (addr (saveSlot e k)) (e.cpu.regs.get reg)
    rip := s.rip + addr (pushLength k) }
  have hd := saveSite a.preset ⟨k, hk⟩
  have hf := wrapperFetch ha.matching (loadedOfOutside ha h.outside) h.pc hd.1 hd.2.1 hd.2.2.1
  have haddr : s.regs.get .rsp - 8#64 = addr (saveSlot e k) := by
    rw [h.rsp, saveSlotAddr ha hk]
    bv_omega
  have hstep : X86.step (saveInstr k) s = t := by
    change X86.step ⟨.push .q (.reg reg), _⟩ s = t
    rw [step_push_reg .q reg h.live]
    simp only [Size.bytes, getReg_q]
    rw [haddr, h.regs reg hd.2.2.2.2]
  have hr : Lantern.Models.X86_64.Run e.fetch s [(s.rip, saveInstr k)] t :=
    .step h.live hf (hstep ▸ .nil _)
  have hobs : Observed e s [(e.base + addr (pushOffset k), saveInstr k)] [⟨true, addr (saveSlot e k), 8⟩] := by
    apply Observed.one
    · change [DataAccess.mk true (s.regs.get .rsp - 8) 8] = _
      exact congrArg (fun p => [DataAccess.mk true p 8]) haddr
    · have hsp : s.regs.get .rsp = addr (origin e - 8 * k) := by
        rw [h.rsp]
        have hw := (originRoom ha).1
        have hn : origin e - 8 * k + 8 * k = origin e := by omega
        have hrsp : addr (origin e) = e.cpu.regs.get .rsp := BitVec.ofNat_toNat 64 _
        have heq : addr (origin e - 8 * k) + addr (8 * k) = addr (origin e) :=
          (BitVec.ofNat_add _ _).symm.trans (congrArg addr hn)
        rw [← hrsp, ← heq, BitVec.add_sub_cancel]
      rw [hsp]
      exact stackHeight ha (by omega)
  refine ⟨t, by simpa only [h.pc] using hr, ?_, hobs⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.live, h.direction, h.fp⟩
  · intro g hg
    change (s.regs.set .rsp _).get g = _
    rw [regs_set_ne _ _ _ hg.symm, h.regs _ hg]
  · change (s.regs.set .rsp _).get .rsp = _
    rw [regs_set_same, saveSlotAddr ha hk]
  · change s.rip + addr (pushLength k) = _
    rw [h.pc, BitVec.add_assoc, ← BitVec.ofNat_add, hd.2.2.2.1]
  · intro q hq
    change (s.mem.writeSize .q _ _).read q = _
    exact (writeSize_q_unchanged _ _ _ (saveSlotFit ha hk) _ (fun hi => hq (saveSlotInside ha hk hi))).trans
      (h.outside q hq)
  · intro j hj
    change (s.mem.writeSize .q _ _).readSize .q _ = _
    by_cases heq : j = k
    · subst j
      exact writeWord _ _ _ (saveSlotFit ha hk)
    · have hlt : j < k := by omega
      have hfit := saveSlotFit ha (by omega : j < 6)
      rw [sameWord hfit ?_, h.slots _ hlt]
      intro off hoff
      apply writeSize_q_unchanged _ _ _ (saveSlotFit ha hk)
      intro hz
      have hpre := within_addr hfit hoff
      unfold Within saveSlot at hz hpre
      omega
  · intro j hj
    change (s.mem.writeSize .q _ _).read _ = _
    rw [writeSize_q_unchanged _ _ _ (saveSlotFit ha hk)]
    · exact h.returnWord j hj
    · have hfit : Fits (origin e) 8 := (originRoom ha).2
      have hret := within_addr hfit hj
      have ho := (originRoom ha).1
      intro hz
      unfold Within saveSlot stackBase at hz
      unfold Within at hret
      omega

def pushTrace (e : Env) (n : Nat) : List (Val × Instr) :=
  (List.range n).map fun k => (e.base + addr (pushOffset k), saveInstr k)

def pushAccess (e : Env) (n : Nat) : List DataAccess :=
  (List.range n).map fun k => ⟨true, addr (saveSlot e k), 8⟩

theorem savedPrefix {e : Env} {m : Memory} {a : Args} (ha : Admit e m a) (n : Nat) (hn : n ≤ 6) :
    ∃ s, Lantern.Models.X86_64.Run e.fetch e.cpu (pushTrace e n) s ∧ SavedPrefix e m a n s ∧
      Observed e e.cpu (pushTrace e n) (pushAccess e n) := by
  induction n with
  | zero =>
    refine ⟨e.cpu, .nil _, ⟨fun _ _ => rfl, ?_, ?_, fun q _ => ha.entry.memory q,
      fun k hk => (Nat.not_lt_zero k hk).elim, fun _ _ => rfl,
      ha.entry.live, ha.entry.direction, rfl⟩, Observed.nil _ _⟩
    · simp [addr]
    · rw [ha.entry.pc, ha.matching.offset]
      rfl
  | succ n ih =>
    obtain ⟨s, hs, h, hobs⟩ := ih (by omega)
    obtain ⟨t, hstep, ht, htobs⟩ := saveStep ha (by omega : n < 6) h
    refine ⟨t, ?_, ht, ?_⟩
    · simpa only [pushTrace, List.range_succ, List.map_append, List.map_singleton] using hs.append hstep
    · simpa only [pushTrace, pushAccess, List.range_succ, List.map_append, List.map_singleton]
        using Observed.append hs hobs htobs

def adjustStack : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩

def spillOutput : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.reg .rsi), 5⟩

def locateHeader (p : Preset) : Instr :=
  ⟨.bin .add .q (.reg .rdi) (.mem { base := some .rdi, disp := addr (headerPart p) }), 7⟩

def putHeader : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩

structure FrameState (e : Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  inFrame : InFrame e m a s
  output : s.mem.readSize .q (addr (outputSlot e)) = addr a.out
  saved : ∀ k < 6, s.mem.readSize .q (addr (saveSlot e k)) = e.cpu.regs.get savedRegisters[k]!
  returnWord : preservedWord s.mem e.cpu.mem (origin e)
  fp : floatingState s = floatingState e.cpu

private theorem headerRead {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (he : Entry m a) (ha : Admit e m a) (hm : ∀ p, ¬stack e p → s.mem.read p = m p) :
    s.mem.readSize .q (addr (a.state + headerPart a.preset)) = addr (headerOffset m a) := by
  rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.offsetFits]
  apply congrArg addr
  refine readLECongr _ _ _ _ (fun j hj => hm _ ?_)
  intro hs
  exact (ha.entry.stackApart _ hs).2.1 (he.offsetReadable _ (within_addr he.offsetFits hj))

private theorem evalLocateHeader (s : Cpu) (p : Preset) (hl : Live s) :
    X86.step (locateHeader p) s =
      let x := s.regs.get .rdi
      let y := s.mem.readSize .q (x + addr (headerPart p))
      { s with regs := s.regs.set .rdi (x + y)
               rip := s.rip + 7
               flags := X86.Flags.add .q x y s.flags } := by
  simp [locateHeader, step, Cpu.stopped, hl, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Ea.addr, Ea.offset,
    Flags.addResult, Value.trunc_q]

/-- Complete the caller prologue. The initial offset word is fetched from the
independently accessible state and the saved output pointer is the real caller argument. -/
def entryTrace (e : Env) (p : Preset) : Trace :=
  pushTrace e 6 ++
    [(e.base + addr 10, adjustStack), (e.base + addr 14, spillOutput),
     (e.base + addr 19, locateHeader p), (e.base + addr 26, putHeader)]

def entryAccess (e : Env) (a : Args) : List DataAccess :=
  pushAccess e 6 ++ [⟨true, addr (outputSlot e), 8⟩,
    ⟨false, addr (a.state + headerPart a.preset), 8⟩]

theorem establishFrame {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : Admit e m a) :
    ∃ s trace, Lantern.Models.X86_64.Run e.fetch e.cpu trace s ∧
      s.rip = e.base + addr (startOffset .packed) ∧ FrameState e m a s ∧ trace.length = 10 ∧ OpenPrefix trace ∧
      trace = entryTrace e a.preset ∧ Observed e e.cpu trace (entryAccess e a) := by
  obtain ⟨s₀, hpre, h₀, hpreObs⟩ := savedPrefix ha 6 (by decide)
  have harg₀ : e.cpu.regs.get .rdi = addr a.state := ha.entry.argValues 0 (by change 0 < 2; decide)
  have harg₁ : e.cpu.regs.get .rsi = addr a.out := ha.entry.argValues 1 (by change 1 < 2; decide)
  have h₁sp : s₀.regs.get .rsp - 72#64 = addr (localBase e) := by
    rw [h₀.rsp]
    have hh := (originRoom ha).1
    unfold addr localBase origin at *
    bv_omega
  let s₁ : Cpu := { s₀ with
    regs := s₀.regs.set .rsp (addr (localBase e))
    rip := s₀.rip + 4
    flags := Flags.sub .q (s₀.regs.get .rsp) 72 s₀.flags }
  let s₂ : Cpu := { s₁ with
    mem := s₁.mem.writeSize .q (addr (outputSlot e)) (addr a.out)
    rip := s₁.rip + 5 }
  let s₃ : Cpu := { s₂ with
    regs := s₂.regs.set .rdi (addr (headerBase m a))
    rip := s₂.rip + 7
    flags := Flags.add .q (addr a.state) (addr (headerOffset m a)) s₂.flags }
  let t : Cpu := { s₃ with
    regs := s₃.regs.set .rbx (addr (headerBase m a))
    rip := s₃.rip + 3 }
  have hb : s₀.rip = e.base + addr 10 := h₀.pc
  have h₁ : X86.step adjustStack s₀ = s₁ := by
    change X86.step ⟨.bin .sub .q (.reg .rsp) (.imm 72#64), 4⟩ s₀ = _
    rw [step_sub_reg_imm .q .rsp 72#64 h₀.live]
    simp only [getReg_q, Value.writeView_q, Value.trunc_q, Flags.subResult, h₁sp]
    rfl
  have hsp : s₁.regs.get .rsp = addr (localBase e) := by
    change (s₀.regs.set .rsp _).get .rsp = _
    rw [regs_set_same]
  have hrs : s₁.regs.get .rsi = addr a.out := by
    change (s₀.regs.set .rsp _).get .rsi = _
    rw [regs_set_ne _ _ _ (by decide), h₀.regs _ (by decide), harg₁]
  have h₂ : X86.step spillOutput s₁ = s₂ := by
    change X86.step ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.reg .rsi), 5⟩ s₁ = _
    rw [step_mov_mem_reg .q _ _ (show Live s₁ from h₀.live) rfl]
    have ho : s₁.regs.get .rsp + 32#64 = addr (outputSlot e) := by
      rw [hsp]
      exact (BitVec.ofNat_add _ _).symm
    simp [Ea.addr, Ea.offset, getReg_q, ho, hrs, s₂]
  have hs : s₂.regs.get .rdi = addr a.state := by
    change (s₀.regs.set .rsp _).get .rdi = _
    rw [regs_set_ne _ _ _ (by decide), h₀.regs _ (by decide), harg₀]
  have ho : outputSlot e = stackBase e + 40 := (frameAddresses ha).2.2.2
  have hslot : Fits (outputSlot e) 8 := ho ▸ slotFits ha (by decide : 40 + 8 ≤ 136)
  have hw : ∀ q, ¬stack e q → s₂.mem.read q = m q := by
    intro q hn
    change (s₀.mem.writeSize .q _ _).read q = _
    refine (writeSize_q_unchanged _ _ _ hslot _ (fun h => hn ?_)).trans (h₀.outside q hn)
    rw [ho] at h
    exact slotInside ha (by decide : 40 + 8 ≤ 136) q h
  have h₃ : X86.step (locateHeader a.preset) s₂ = s₃ := by
    rw [evalLocateHeader _ _ (show Live s₂ from h₀.live)]
    dsimp only
    rw [hs]
    unfold addr
    rw [← BitVec.ofNat_add, headerRead he ha hw, ← BitVec.ofNat_add]
    rfl
  have h₄ : X86.step putHeader s₃ = t := by
    change X86.step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ s₃ = _
    rw [step_mov_reg_reg .q .rbx .rdi (show Live s₃ from h₀.live)]
    simp only [Value.writeView_q, getReg_q]
    have hr : s₃.regs.get .rdi = addr (headerBase m a) := by
      change (s₂.regs.set .rdi _).get .rdi = _
      rw [regs_set_same]
    rw [hr]
    rfl
  have h₁pc : s₁.rip = e.base + addr 14 := by change s₀.rip + 4 = _; rw [hb]; bv_omega
  have h₂pc : s₂.rip = e.base + addr 19 := by change s₁.rip + 5 = _; rw [h₁pc]; bv_omega
  have h₃pc : s₃.rip = e.base + addr 26 := by change s₂.rip + 7 = _; rw [h₂pc]; bv_omega
  have h₄pc : t.rip = e.base + addr (startOffset .packed) := by
    change s₃.rip + 3 = e.base + addr 29
    rw [h₃pc]
    bv_omega
  have f₀ : e.fetch s₀ = some adjustStack :=
    wrapperFetch ha.matching (loadedOfOutside ha h₀.outside) hb (by cases a.preset <;> decide)
      (by decide) (by decide)
  have f₁ : e.fetch s₁ = some spillOutput :=
    wrapperFetch ha.matching (loadedOfOutside ha h₀.outside) h₁pc (by cases a.preset <;> decide)
      (by decide) (by decide)
  have f₂ : e.fetch s₂ = some (locateHeader a.preset) :=
    wrapperFetch ha.matching (loadedOfOutside ha hw) h₂pc (by cases a.preset <;> decide)
      (by change 19 + 7 ≤ 225; decide) (by decide)
  have f₃ : e.fetch s₃ = some putHeader :=
    wrapperFetch ha.matching (loadedOfOutside ha hw) h₃pc (by cases a.preset <;> decide)
      (by decide) (by decide)
  have hr : Lantern.Models.X86_64.Run e.fetch s₀
      [(s₀.rip, adjustStack), (s₁.rip, spillOutput), (s₂.rip, locateHeader a.preset), (s₃.rip, putHeader)] t := by
    apply Lantern.Models.X86_64.Run.step h₀.live f₀
    rw [h₁]
    apply Lantern.Models.X86_64.Run.step (show Live s₁ from h₀.live) f₁
    rw [h₂]
    apply Lantern.Models.X86_64.Run.step (show Live s₂ from h₀.live) f₂
    rw [h₃]
    apply Lantern.Models.X86_64.Run.step (show Live s₃ from h₀.live) f₃
    rw [h₄]
    exact .nil _
  have hcl₀ : OpenPrefix (pushTrace e 6) := by
    apply OpenPrefix.flat
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl, rfl⟩
  have hcl₁ : OpenPrefix [(s₀.rip, adjustStack), (s₁.rip, spillOutput),
      (s₂.rip, locateHeader a.preset), (s₃.rip, putHeader)] := by
    apply OpenPrefix.flat
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have htailObs : Observed e s₀ [(s₀.rip, adjustStack), (s₁.rip, spillOutput),
      (s₂.rip, locateHeader a.preset), (s₃.rip, putHeader)]
      [⟨true, addr (outputSlot e), 8⟩, ⟨false, addr (a.state + headerPart a.preset), 8⟩] := by
    have hob : observe s₀ [adjustStack, spillOutput, locateHeader a.preset, putHeader] =
        [(s₀, adjustStack), (s₁, spillOutput), (s₂, locateHeader a.preset), (s₃, putHeader)] := by
      simp only [observe, h₁, h₂, h₃]
    refine ⟨?_, ?_⟩
    · change accessList (observe s₀ [adjustStack, spillOutput, locateHeader a.preset, putHeader]) = _
      rw [hob]
      have hs₁ : s₁.regs.get .rsp + 32#64 = addr (outputSlot e) := by
        rw [hsp]
        exact (BitVec.ofNat_add _ _).symm
      have hs₂ : s₂.regs.get .rdi + addr (headerPart a.preset) = addr (a.state + headerPart a.preset) := by
        change s₀.regs.get .rdi + addr (headerPart a.preset) = _
        rw [h₀.regs _ (by decide), harg₀]
        exact (BitVec.ofNat_add _ _).symm
      simp [accessList, accessOf, dataAccesses, operandAccess, adjustStack, spillOutput, locateHeader,
        putHeader, Ea.addr, Ea.offset, Size.bytes, hs₁, hs₂]
    · intro x hx
      change x ∈ observe s₀ [adjustStack, spillOutput, locateHeader a.preset, putHeader] at hx
      rw [hob] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have hp : s₀.regs.get .rsp = addr (origin e - 48) := by
          rw [h₀.rsp]
          have hh := (originRoom ha).1
          simp only [origin, addr, Nat.reduceMul] at *
          bv_omega
        rw [hp]
        exact stackHeight ha (k := 48) (by decide)
      · exact frameHeight ha hsp
      · exact frameHeight ha (s := s₂) hsp
      · have hs' : s₃.regs.get .rsp = addr (localBase e) := by
          change (s₂.regs.set .rdi _).get .rsp = _
          rw [regs_set_ne _ _ _ (by decide)]
          exact hsp
        exact frameHeight ha hs'
  refine ⟨t, _, hpre.append hr, h₄pc, ?_, rfl, hcl₀.append hcl₁, ?_,
    Observed.append hpre hpreObs htailObs⟩
  rotate_left
  · rw [entryTrace, hb, h₁pc, h₂pc, h₃pc]
  refine ⟨⟨?_, ?_, h₀.direction, h₀.live, hw, loadedOfOutside ha hw⟩,
    writeWord _ _ _ hslot, ?_, ?_, h₀.fp⟩
  · change ((s₂.regs.set .rdi _).set .rbx _).get .rsp = _
    rwa [regs_set_ne _ _ _ (by decide), regs_set_ne _ _ _ (by decide)]
  · change (s₃.regs.set .rbx _).get .rbx = _
    rw [regs_set_same]
  · intro k hk
    change (s₀.mem.writeSize .q _ _).readSize .q _ = _
    rw [sameWord (saveSlotFit ha hk) ?_, h₀.slots _ hk]
    intro j hj
    apply writeSize_q_unchanged _ _ _ hslot
    intro hz
    have hsave := within_addr (saveSlotFit ha hk) hj
    rw [ho] at hz
    unfold Within at hsave hz
    unfold saveSlot at hsave hz
    omega
  · intro j hj
    change (s₀.mem.writeSize .q _ _).read _ = _
    rw [writeSize_q_unchanged _ _ _ hslot]
    · exact h₀.returnWord j hj
    · have hr : Fits (origin e) 8 := (originRoom ha).2
      have hret := within_addr hr hj
      have ho' := (originRoom ha).1
      intro hz
      rw [ho] at hz
      unfold Within stackBase at hz
      unfold Within at hret
      omega

open Classical in
/-- A completed scan leaves the saved output pointer, return word and all six
preserved-register slots intact. -/
theorem scannedFrame {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (he : Entry m a) (ha : Admit e m a) (hf : FrameState e m a s) (sc : Scan)
    (hs : s.rip = e.base + addr (startOffset sc)) :
    ∃ t trace,
      Lantern.Models.X86_64.Run e.fetch s trace t ∧
      t.rip = e.base + addr (callOffset sc + 5) ∧
      u64At t.mem.read (flagAddr e) = (if sc.zero m a then 1 else 0) ∧
      FrameState e m a t ∧ trace.length ≤ 6 * sc.length + 14 ∧ OpenPrefix trace ∧ trace = scanTrace e sc ∧
      Observed e s trace (scanAccess e m a sc) := by
  obtain ⟨t, tr, hr, hp, hsp, hdr, hdf, hv, hstat, hflag, hout, hkeep, hfp, hn, hcl, htrace, hobs⟩ :=
    runScan he ha hf.inFrame sc hs
  refine ⟨t, tr, hr, hp, hflag, ?_, hn, hcl, htrace, hobs⟩
  refine ⟨⟨hsp, hdr, hdf, hv, hout, loadedOfOutside ha hout⟩, ?_, ?_, ?_, hfp.trans hf.fp⟩
  · have ho := (frameAddresses ha).2.2.2
    have hfit : Fits (outputSlot e) 8 := ho ▸ slotFits ha (by decide : 40 + 8 ≤ 136)
    rw [sameWord hfit ?_, hf.output]
    intro j hj
    have h := within_addr hfit hj
    have h₁ := (frameAddresses ha).2.1
    have h₂ := (frameAddresses ha).2.2.1
    apply hkeep <;> unfold Within at * <;> omega
  · intro k hk
    have hfit := saveSlotFit ha hk
    rw [sameWord hfit ?_, hf.saved _ hk]
    intro j hj
    have h := within_addr hfit hj
    have h₁ := (frameAddresses ha).2.1
    have h₂ := (frameAddresses ha).2.2.1
    apply hkeep <;> unfold Within saveSlot at * <;> omega
  · intro k hk
    rw [hkeep]
    · exact hf.returnWord k hk
    · have h := within_addr (show Fits (origin e) 8 from (originRoom ha).2) hk
      have hh := (originRoom ha).1
      unfold Within stackBase at *
      omega
    · have h := within_addr (show Fits (origin e) 8 from (originRoom ha).2) hk
      have hh := (originRoom ha).1
      have h₁ := (frameAddresses ha).2.1
      unfold Within stackBase at *
      omega
    · have h := within_addr (show Fits (origin e) 8 from (originRoom ha).2) hk
      have hh := (originRoom ha).1
      have h₁ := (frameAddresses ha).2.2.1
      unfold Within stackBase at *
      omega

end Lantern.Proofs.X86_64.lantern_is_merge_transition_complete

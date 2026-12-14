import LanternProofs.ARM64.lantern_node_eth1_check.Frame

namespace Lantern.Proofs.ARM64.lantern_node_eth1_check

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false

structure BodyCursor (e : Env) (s : State) (i : Nat) : Prop where
  pc : s.pc = e.base + addr (4*i)
  live : s.status = .Running
  sp : s.sp = low e
  fp : floatingState s = floatingState e.state
  kept : ∀ k, k < 32 → k ∉ [9, 10, 11, 16, 29] → value s k = value e.state k
  memory : StackMem e s.mem 96

theorem FrameCursor.body {e : Env} {s : State} (h : FrameCursor e s 7 96) : BodyCursor e s 7 :=
  ⟨h.pc, h.live, h.sp, h.fp, fun k hk ne => h.regs k hk (fun eq => ne (by simp [eq])), h.memory⟩

theorem BodyCursor.put {e : Env} {s : State} {i : Nat} (h : BodyCursor e s i)
    (d : Nat) (hd : d ∈ [9, 10, 11, 16, 29]) (v : BitVec 64) : BodyCursor e (put s d v) (i+1) := by
  have dBound : d < 32 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨pcNext h.pc, h.live, h.sp, h.fp, ?_, h.memory⟩
  intro k hk other
  exact (putOther _ _ _ _ dBound hk (fun eq => other (eq.symm ▸ hd))).trans (h.kept k hk other)

theorem BodyCursor.arg0 {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}
    (ha : admitted e m a) (h : BodyCursor e s i) : value s 0 = addr a.state :=
  (h.kept 0 (by decide) (by decide)).trans (argState ha)

theorem BodyCursor.arg1 {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}
    (ha : admitted e m a) (h : BodyCursor e s i) : value s 1 = addr a.out :=
  (h.kept 1 (by decide) (by decide)).trans (argOut ha)

theorem stateWordByte {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {off j : Nat} (h : off+8 ≤ a.stateBytes) (hj : j < 8) :
    readable m a (addr (a.state + off) + addr j) := addr_within_sub he.stateFits h hj

theorem readStateWord {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (h : BodyCursor e s i)
    {off : Nat} (ho : off + 8 ≤ a.stateBytes) :
    s.mem.canRead (addr (a.state+off)) 8 = true ∧
      s.mem.read64 (addr (a.state+off)) = addr (u64At m (a.state+off)) := by
  have hf : Fits (a.state+off) 8 := by
    have hs := he.stateFits
    unfold Fits at *
    omega
  have can := wordCanRead s.mem e.state.mem (addr (a.state+off))
    h.memory.permissions.perm h.memory.permissions.lazy
    (fun j hj => ha.2.readPerm _ (stateWordByte he ho hj))
  have relation : s.mem.read64 (addr (a.state+off)) = e.state.mem.read64 (addr (a.state+off)) := by
    apply read64_eq_of_read8_eq
    intro j hj
    exact h.memory.outside _ (fun hs => (ha.2.stackApart _ hs).2.1 (stateWordByte he ho hj))
  refine ⟨can, relation.trans ?_⟩
  apply BitVec.eq_of_toNat_eq
  have eq := read64_toNat_eq_u64At e.state.mem m ha.2.memory (a.state+off)
  have lim := (e.state.mem.read64 (addr (a.state+off))).isLt
  rw [eq] at lim
  rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lim]

def indexEnd (p : Preset) : Nat := 7 + (indexInstructions p).length
def flagEnd (p : Preset) (f : Fork) : Nat := indexEnd p + (flagInstructions p f).length

def loadAccess (a : Args) (off : Nat) : List DataAccess :=
  [⟨false, addr (a.state+off), 8⟩]

def openEvents (e : Env) (a : Args) : List Event :=
  (if a.preset == .mainnet then [frameEvent e 7 [], frameEvent e 8 []] else []) ++
  [frameEvent e (indexEnd a.preset-2) (loadAccess a (indexOffset a.preset)),
   frameEvent e (indexEnd a.preset-1) []]

theorem writeRegAt {e : Env} {a : Args} {s : State} {i : Nat} (ha : Match e a)
    (h : BodyCursor e s i) (within : i < (words a.preset a.fork).size)
    {ins : Instr} (code : (instructions a.preset a.fork)[i]! = ins) (d : Nat)
    (v : BitVec 64) (nr : isReturn ins = false) (nc : isCall ins = false)
    {data : List DataAccess} (ev : event ins s = frameEvent e i data)
    (step : e.prog.evalInst ins s = put s d v) :
    Prefix e s (put s d v) [frameEvent e i data] :=
  stepAt ha h.live h.memory.permissions.loaded h.pc within code nr nc ev step

theorem movAt {e : Env} {a : Args} {s : State} {i : Nat} (ha : Match e a)
    (h : BodyCursor e s i) (within : i < (words a.preset a.fork).size)
    (d : Nat) (v : BitVec 16) (code : (instructions a.preset a.fork)[i]! = movz d v) :
    Prefix e s (put s d (v.zeroExtend 64)) [frameEvent e i []] :=
  writeRegAt ha h within code d _ rfl rfl
    (by simp [event, dataAccesses, frameEvent, h.sp, h.pc]) (moveZero _ _ _ _)

theorem highAt {e : Env} {a : Args} {s : State} {i : Nat} (ha : Match e a)
    (h : BodyCursor e s i) (within : i < (words a.preset a.fork).size)
    (lo hi : BitVec 16) (low : value s 16 = lo.zeroExtend 64)
    (code : (instructions a.preset a.fork)[i]! = movk 16 hi) :
    Prefix e s (put s 16 (lo.zeroExtend 64 &&& 18446744069414649855#64 ||| (hi.zeroExtend 64 <<< 16)))
      [frameEvent e i []] :=
  writeRegAt ha h within code 16 _ rfl rfl (by simp [event, dataAccesses, frameEvent, h.sp, h.pc])
    (moveHigh _ _ _ _ low)

theorem loadAtCursor {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {s : State} {i : Nat} (he : Entry m a) (ha : admitted e m a)
    (h : BodyCursor e s i) (within : i < (words a.preset a.fork).size)
    (d off : Nat) (_hd : d < 31) (hoi : off + 8 ≤ a.stateBytes) (mode : AddrMode)
    (code : (instructions a.preset a.fork)[i]! = .ldr .W64 .X64 false (r d) mode)
    (ea : evalAddrMode s mode = (addr (a.state+off), none)) (aligned : checkAddrSPAligned s mode = true) :
    Prefix e s (put s d (addr (u64At m (a.state+off)))) [frameEvent e i (loadAccess a off)] := by
  have ⟨can, eq⟩ := readStateWord he ha h hoi
  refine writeRegAt ha.1 h within code d (addr (u64At m (a.state+off))) rfl rfl (data := loadAccess a off) ?_ ?_
  · simp only [event, dataAccesses, h.pc, h.sp, ea, frameEvent, loadAccess, MemWidth.bytes]
  · rw [loadAt _ _ _ _ _ ea aligned can, eq]

private theorem modeDirect {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}
    (ha : admitted e m a) (h : BodyCursor e s i) (off : Nat) :
    evalAddrMode s (.Offset (r 0) (addr off)) = (addr (a.state+off), none) := by
  change (value s 0 + addr off, none) = _
  rw [h.arg0 ha, ← BitVec.ofNat_add]

private theorem modeOffset {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}
    (ha : admitted e m a) (h : BodyCursor e s i) {off : Nat} (r16 : value s 16 = addr off) :
    evalAddrMode s (.RegOffset (r 0) (r 16) .UXTX 0) = (addr (a.state+off), none) := by
  dsimp only [evalAddrMode, extendVal]
  rw [BitVec.shiftLeft_zero]
  change (value s 0 + value s 16, none) = _
  rw [h.arg0 ha, r16, ← BitVec.ofNat_add]


theorem readDirectAt {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (h : BodyCursor e s i)
    (d off : Nat) (hd : d ∈ [9, 10, 11, 16, 29]) (hlim : d < 31) (hoff : off+8 ≤ a.stateBytes)
    (within : i < (words a.preset a.fork).size)
    (code : (instructions a.preset a.fork)[i]! = directLoad d off) :
    ∃ t, BodyCursor e t (i+1) ∧ value t d = addr (u64At m (a.state+off)) ∧
      (∀ k, k < 32 → k ≠ d → value t k = value s k) ∧
      Prefix e s t [frameEvent e i (loadAccess a off)] := by
  let v := addr (u64At m (a.state+off))
  refine ⟨put s d v, h.put d hd v, putValue _ _ _ (by omega),
    fun k kn ne => putOther _ _ _ _ (by omega) kn ne, ?_⟩
  exact loadAtCursor he ha h within d off hlim hoff _ code (modeDirect ha h off) rfl

theorem readOffsetAt {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}
    (he : Entry m a) (ha : admitted e m a) (h : BodyCursor e s i)
    (d off : Nat) (hd : d ∈ [9, 10, 11, 16, 29]) (hlim : d < 31) (hoff : off+8 ≤ a.stateBytes)
    (b₀ b₁ : BitVec 16) (expected : b₀.zeroExtend 64 &&& 18446744069414649855#64
      ||| (b₁.zeroExtend 64 <<< 16) = addr off)
    (within : i+2 < (words a.preset a.fork).size)
    (c₀ : (instructions a.preset a.fork)[i]! = movz 16 b₀)
    (c₁ : (instructions a.preset a.fork)[i+1]! = movk 16 b₁)
    (c₂ : (instructions a.preset a.fork)[i+2]! = offsetLoad d) :
    ∃ t, BodyCursor e t (i+3) ∧ value t d = addr (u64At m (a.state+off)) ∧
      (∀ k, k < 32 → k ≠ d → k ≠ 16 → value t k = value s k) ∧
      Prefix e s t [frameEvent e i [], frameEvent e (i+1) [], frameEvent e (i+2) (loadAccess a off)] := by
  let v := addr (u64At m (a.state+off))
  let s₁ := put s 16 (b₀.zeroExtend 64)
  let s₂ := put s₁ 16 (addr off)
  let t := put s₂ d v
  have h₁ : BodyCursor e s₁ (i+1) := h.put 16 (by decide) _
  have h₂ : BodyCursor e s₂ (i+2) := h₁.put 16 (by decide) _
  have w₁ : Prefix e s s₁ [frameEvent e i []] := movAt ha.1 h (by omega) 16 b₀ c₀
  have w₂ : Prefix e s₁ s₂ [frameEvent e (i+1) []] := by
    have hh := highAt ha.1 h₁ (by omega) b₀ b₁ (putValue _ _ _ (by decide)) c₁
    rw [expected] at hh
    exact hh
  have w₃ : Prefix e s₂ t [frameEvent e (i+2) (loadAccess a off)] :=
    loadAtCursor he ha h₂ within d off hlim hoff _ c₂
      (modeOffset ha h₂ (putValue _ _ _ (by decide))) rfl
  have other (k : Nat) (hk : k < 32) (ne : k ≠ d) (nd : k ≠ 16) :
      value t k = value s k :=
    (putOther _ _ _ _ (by omega) hk ne).trans
      ((putOther _ _ _ _ (by decide) hk nd).trans (putOther _ _ _ _ (by decide) hk nd))
  exact ⟨t, h₂.put d hd _, putValue _ _ _ (by omega), other, Prefix.append (Prefix.append w₁ w₂) w₃⟩

theorem setupDecode (p : Preset) (f : Fork) :
    (indexEnd p < (words p f).size) ∧
      (instructions p f)[indexEnd p-1]! = movz 10 1 ∧
      (if p == .mainnet then
        (instructions p f)[7]! = movz 16 0x0120 ∧
        (instructions p f)[8]! = movk 16 8 ∧
        (instructions p f)[9]! = offsetLoad 9
      else (instructions p f)[7]! = directLoad 9 (indexOffset p)) := by
  cases p <;> cases f <;> decide

theorem setupBody {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (he : Entry m a) (ha : admitted e m a) (h : BodyCursor e s 7) :
    ∃ t, BodyCursor e t (indexEnd a.preset) ∧ value t 9 = addr (index m a) ∧
      value t 10 = 1 ∧ Prefix e s t (openEvents e a) := by
  have ⟨bound, mov, body⟩ := setupDecode a.preset a.fork
  have hf := Nat.le_trans (indexBound a.preset a.fork) he.fixedFits
  cases p : a.preset with
  | mainnet =>
    have ⟨c₀, c₁, c₂⟩ := show (instructions a.preset a.fork)[7]! = movz 16 0x0120 ∧
      (instructions a.preset a.fork)[8]! = movk 16 8 ∧ (instructions a.preset a.fork)[9]! = offsetLoad 9 from
        by simpa [p] using body
    have endPc : indexEnd Preset.mainnet = 11 := rfl
    rw [p, endPc] at bound
    obtain ⟨s₁, h₁, v₁, _, w₁⟩ := readOffsetAt he ha h 9 (indexOffset a.preset) (by decide)
      (by decide) hf 0x0120 8 (by rw [p]; decide) (by rw [p]; omega)
      c₀ c₁ c₂
    have wm : Prefix e s₁ (put s₁ 10 1) [frameEvent e 10 []] := by
      apply movAt ha.1 h₁ (by rw [p]; omega) 10 1
      simpa only [p, endPc] using mov
    refine ⟨put s₁ 10 1, (by simpa only [endPc] using h₁.put 10 (by decide) 1), ?_, putValue _ _ _ (by decide), ?_⟩
    · exact (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans v₁
    · simpa [openEvents, p, endPc] using Prefix.append w₁ wm
  | minimal =>
    have c := show (instructions a.preset a.fork)[7]! = directLoad 9 (indexOffset a.preset) from
      by simpa [p] using body
    have endPc : indexEnd Preset.minimal = 9 := rfl
    rw [p, endPc] at bound
    obtain ⟨s₁, h₁, v₁, _, w₁⟩ := readDirectAt he ha h 9 (indexOffset a.preset) (by decide)
      (by decide) hf (by rw [p]; omega) c
    have wm : Prefix e s₁ (put s₁ 10 1) [frameEvent e 8 []] := by
      apply movAt ha.1 h₁ (by rw [p]; omega) 10 1
      simpa only [p, endPc] using mov
    refine ⟨put s₁ 10 1, (by simpa only [endPc] using h₁.put 10 (by decide) 1), ?_, putValue _ _ _ (by decide), ?_⟩
    · exact (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans v₁
    · simpa [openEvents, p, endPc] using Prefix.append w₁ wm

end Lantern.Proofs.ARM64.lantern_node_eth1_check

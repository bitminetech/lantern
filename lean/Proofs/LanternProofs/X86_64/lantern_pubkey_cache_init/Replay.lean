import LanternProofs.X86_64.lantern_pubkey_cache_init.Execution

namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open _root_.Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

structure Frame (e : Env) (s : Cpu) : Prop where
  live : Live s
  rsp : s.regs.get .rsp = e.cpu.regs.get .rsp
  df : s.flags.df = false
  saved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g
  floating : floatingState s = floatingState e.cpu

theorem initialFrame {e : Env} {a : Args} {m : Memory} (h : admitted e m a) : Frame e e.cpu :=
  ⟨h.2.live, rfl, h.2.direction, fun _ _ => rfl, rfl⟩

private theorem notSavedRdx {g : GPR} (h : g ∈ sysvCalleeSaved) : g ≠ .rdx := by
  intro he
  subst g
  simp [sysvCalleeSaved] at h

private theorem notSavedRcx {g : GPR} (h : g ∈ sysvCalleeSaved) : g ≠ .rcx := by
  intro he
  subst g
  simp [sysvCalleeSaved] at h

theorem runAt {e : Env} {p : Preset} {fork : Fork} (hm : Match e p fork)
    {s t final : Cpu} {offset : Nat} {ins : Instr} {trace : List (Val × Instr)}
    (live : Live s) (loaded : bytesLoaded (presetBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr offset) (lookup : instrAt p offset = some ins)
    (inside : offset + ins.len ≤ 133) (stepEq : step ins s = t)
    (rest : Run e.fetch t trace final) :
    Run e.fetch s ((e.base + addr offset, ins) :: trace) final := by
  rw [← pc]
  subst t
  exact .step live (fetch hm loaded pc lookup inside) rest

theorem joinsRun {e : Env} {start mid final : Cpu} {xs ys : List (Val × Instr)}
    (h₁ : Run e.fetch start xs mid) (h₂ : Run e.fetch mid ys final) :
    Run e.fetch start (xs ++ ys) final := by
  induction h₁ with
  | nil => exact h₂
  | step hLive hFetch _ ih =>
    exact .step hLive hFetch (ih h₂)

theorem loadedAfterStore {e : Env} {a : Args} {m : Memory} {capture : Mem}
    (h : admitted e m a) (loaded : bytesLoaded (presetBytes a.preset) e.base capture)
    (base : Nat) (value : Val) (within : ∀ q, Within base 8 q → writable m a q)
    (addressFits : Fits base 8) :
    bytesLoaded (presetBytes a.preset) e.base (capture.writeSize .q (addr base) value) := by
  refine ⟨loaded.1, fun i => ⟨(loaded.2 i).1, ?_⟩⟩
  have hc : code e (e.base + addr i.val) := by
    unfold code
    rw [show e.base + addr i.val - e.base = addr i.val by bv_omega]
    have hi : i.val < 133 := by simpa only [imageSize] using i.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h.1.textSize]
    exact hi
  have hw : ¬Within base 8 (e.base + addr i.val) :=
    fun ht => h.2.dataApart _ (within _ ht) hc
  rw [writeSize_q_unchanged _ _ _ addressFits _ hw]
  exact (loaded.2 i).2

theorem writeMatches (mem : Mem) (base value : Nat)
    (hb : Fits base 8) (hv : value < 2 ^ 64) :
    (mem.writeSize .q (addr base) (addr value)).read =
      storeWord mem.read base value := by
  funext q
  by_cases hq : Within base 8 q
  · have hdiff : q.toNat - base < 8 := by unfold Within at hq; omega
    have haddr : addr (base + (q.toNat - base)) = q := by
      rw [Nat.add_sub_of_le hq.1]
      exact BitVec.ofNat_toNat 64 q
    have hh := writeN_read_inside mem (addr value) 8 base hb (q.toNat - base) hdiff
    rw [haddr] at hh
    change (mem.writeN (addr base) (addr value) 8).read q = _
    rw [hh]
    simp only [storeWord, ite_eq_left hq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hv, BitVec.toNat_ofNat]
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ (8 * (q.toNat - base)) = 256 ^ (q.toNat - base) by
      rw [Nat.pow_mul]]
  · rw [writeSize_q_unchanged _ _ _ hb _ hq, storeWord, ite_eq_right hq]

def writeBytes (base : Nat) : DataAccess := ⟨true, addr base, 8⟩

def cursor (a : Args) (index : Nat) : Nat := a.cache + (fixedBytes a.preset - 152) + 152 * index

theorem cursorOffset (a : Args) (index : Nat) :
    cursor a index + 152 = a.cache + entryStatus a.preset index := by
  have hf : 152 ≤ fixedBytes a.preset := by cases a.preset <;> decide
  unfold cursor entryStatus
  change a.cache + (fixedBytes a.preset - 152) + 152 * index + 152 =
    a.cache + (fixedBytes a.preset + 152 * index)
  omega

theorem cursorNext (a : Args) (index : Nat) : cursor a (index + 1) = cursor a index + 152 := by
  unfold cursor
  omega

def loopBlock (e : Env) : List (Val × Instr) :=
  [(e.base + 0x62, nextEntry), (e.base + 0x69, clearEntry),
   (e.base + 0x70, nextCount), (e.base + 0x74, jumpLoop)]

def loopTrace (e : Env) : Nat → List (Val × Instr)
  | 0 => []
  | n + 1 => loopBlock e ++ loopTrace e n

def loopWrites (a : Args) (index : Nat) : Nat → List DataAccess
  | 0 => []
  | n + 1 => writeBytes (a.cache + entryStatus a.preset index) :: loopWrites a (index + 1) n

theorem loopTrace_len (e : Env) (n : Nat) : (loopTrace e n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [loopTrace, List.length_append, loopBlock, List.length_cons,
      List.length_nil, ih]; omega

structure LoopState (e : Env) (a : Args) (m : Memory) (s : Cpu) (index remaining : Nat) : Prop where
  loaded : bytesLoaded (presetBytes a.preset) e.base s.mem
  frame : Frame e s
  pc : s.rip = e.base + (if remaining = 0 then 0x76 else 0x62)
  cursorValue : s.regs.get .rdx = addr (cursor a index)
  remainingCount : s.regs.get .rcx = addr remaining
  memory : s.mem.read = applyWrites m a.cache
    (fixedWrites a.preset (u64At m a.validators) ++ entryWrites a.preset index)

theorem stepLoop {e : Env} {a : Args} {m : Memory} {s : Cpu} {index remaining : Nat}
    (ha : admitted e m a) (entry : Entry m a)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent)
    (hlen : index + remaining + 1 ≤ u64At m a.validators)
    (hs : LoopState e a m s index (remaining + 1)) :
    ∃ t, Run e.fetch s (loopBlock e) t ∧ LoopState e a m t (index + 1) remaining ∧
      accessList (observe s ((loopBlock e).map Prod.snd)) =
        [writeBytes (a.cache + entryStatus a.preset index)] ∧
      ∀ y ∈ observe s ((loopBlock e).map Prod.snd),
        y.1.regs.get .rsp = e.cpu.regs.get .rsp := by
  have hw : (entryStatus a.preset index, 0) ∈
      fixedWrites a.preset (u64At m a.validators) ++ entryWrites a.preset (u64At m a.validators) := by
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨index, List.mem_range.mpr (by omega), rfl⟩
  have hb := wordWithin hsize hw (base := a.cache)
  have hspan : Fits (a.cache + entryStatus a.preset index) 8 := by
    have hfit := entry.cacheFit
    unfold Fits at *
    have hwithin : entryStatus a.preset index + 8 ≤ a.extent := hb.2.2.1
    omega
  have hcount : remaining + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega) (PubkeyCacheSize.u64At_lt m a.validators)
  have hdecr : addr (remaining + 1) - 1 = addr remaining := by
    unfold addr
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have haddr : s.regs.get .rdx + 152 = addr (a.cache + entryStatus a.preset index) := by
    rw [hs.cursorValue]
    unfold addr
    rw [← show BitVec.ofNat 64 152 = (152 : Val) by rfl, ← BitVec.ofNat_add, cursorOffset]
  let atWrite := a.cache + entryStatus a.preset index
  let s1 := next
    {put s .rdx (addr atWrite) with flags := Flags.add .q (s.regs.get .rdx) 152 s.flags} 7
  let mem' := s.mem.writeSize .q (addr atWrite) 0
  let s2 := next {s1 with mem := mem'} 7
  let s3 := next
    {put s2 .rcx (addr remaining) with flags := Flags.sub .q (addr (remaining + 1)) 1 s2.flags} 4
  let t := next s3 (if remaining = 0 then 2 else -18)
  have he1 : step nextEntry s = s1 := by rw [stepNextEntry _ hs.frame.live, haddr]
  have he2 : step clearEntry s1 = s2 := by
    change step (storeImm .rdx 0 0 7) s1 = s2
    rw [stepValue s1 (show Live s1 from hs.frame.live) .rdx 0 0 7]
    have hr : s1.regs.get .rdx = addr atWrite := by
      change (s.regs.set .rdx (addr atWrite)).get .rdx = _
      exact regs_set_same _ _ _
    rw [hr, show addr 0 = 0#64 by rfl, BitVec.add_zero]
    rfl
  have he3 : step nextCount s2 = s3 := by
    rw [stepDec s2 (show Live s2 from hs.frame.live)]
    have hc : s2.regs.get .rcx = addr (remaining + 1) := hs.remainingCount
    rw [hc, hdecr]
  have hp0 : s.rip = e.base + addr 0x62 := by
    have hh := hs.pc
    rw [ite_eq_right (by omega : remaining + 1 ≠ 0)] at hh
    exact hh
  have hp1 : s1.rip = e.base + addr 0x69 := by change s.rip + 7 = _; rw [hp0, BitVec.add_assoc]; rfl
  have hp2 : s2.rip = e.base + addr 0x70 := by change s1.rip + 7 = _; rw [hp1, BitVec.add_assoc]; rfl
  have hp3 : s3.rip = e.base + addr 0x74 := by change s2.rip + 4 = _; rw [hp2, BitVec.add_assoc]; rfl
  have loaded' : bytesLoaded (presetBytes a.preset) e.base mem' :=
    loadedAfterStore ha hs.loaded atWrite 0 hb.2.2.2 hspan
  have hcanon : canonical (s3.rip + 2 + (-20)) = true := by
    rw [hp3, BitVec.add_assoc, BitVec.add_assoc]
    exact bytesLoaded_canonical_at loaded' 0x62 (by rw [imageSize]; decide)
  have hbranch : Cc.ne.eval s3.flags = decide (remaining ≠ 0) := by
    change Cc.ne.eval (Flags.sub .q (addr (remaining + 1)) 1 s2.flags) = _
    unfold Cc.eval Flags.sub Flags.fromResult Flags.subResult Value.isZero
    simp only [trunc_q, hdecr]
    by_cases he : remaining = 0
    · subst remaining
      decide
    · have hz : addr remaining ≠ 0 := by
        intro hf
        have hh := congrArg BitVec.toNat hf
        change remaining % 2 ^ 64 = 0 at hh
        rw [Nat.mod_eq_of_lt (by omega : remaining < 2 ^ 64)] at hh
        exact he hh
      simp [he]
      exact hz
  have he4 : step jumpLoop s3 = t := by
    change step ⟨.jcc .ne (-20), 2⟩ s3 = t
    rw [stepJump s3 (show Live s3 from hs.frame.live) .ne (-20) hcanon, hbranch]
    by_cases hr : remaining = 0
    · simp only [t, hr, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_true]
    · simp only [t, hr, ne_eq, not_false_eq_true, decide_true, ite_false, ite_true]
      rw [show (2 : Val) + (-20) = -18 by decide]
  have hrun : Run e.fetch s (loopBlock e) t := by
    refine runAt ha.1 hs.frame.live hs.loaded hp0 (by cases a.preset <;> rfl) (by decide) he1 ?_
    refine runAt ha.1 hs.frame.live hs.loaded hp1 (by cases a.preset <;> rfl) (by decide) he2 ?_
    refine runAt ha.1 hs.frame.live loaded' hp2 (by cases a.preset <;> rfl) (by decide) he3 ?_
    exact runAt ha.1 hs.frame.live loaded' hp3 (by cases a.preset <;> rfl) (by decide) he4 (.nil t)
  refine ⟨t, hrun, ⟨loaded', ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨hs.frame.live, hs.frame.rsp, hs.frame.df, ?_, hs.frame.floating⟩
    intro g hg
    change ((s.regs.set .rdx (addr atWrite)).set .rcx _).get g = _
    rw [regs_set_ne _ _ _ (Ne.symm (notSavedRcx hg)) _, regs_set_ne _ _ _ (Ne.symm (notSavedRdx hg)) _]
    exact hs.frame.saved _ hg
  · change s3.rip + (if remaining = 0 then 2 else -18) = _
    rw [hp3]
    by_cases hr : remaining = 0
    · rw [ite_eq_left hr, ite_eq_left hr, BitVec.add_assoc]
      rfl
    · rw [ite_eq_right hr, ite_eq_right hr, BitVec.add_assoc]
      rfl
  · rw [cursorNext, cursorOffset]
    change ((s.regs.set .rdx (addr atWrite)).set .rcx _).get .rdx = _
    rw [regs_set_ne _ _ _ (by intro h; cases h) _, regs_set_same]
  · change ((s.regs.set .rdx (addr atWrite)).set .rcx (addr remaining)).get .rcx = _
    exact regs_set_same _ _ _
  · change mem'.read = _
    rw [entryWrites_succ, ← List.append_assoc, applyWrites, List.foldl_append]
    change mem'.read = storeWord (applyWrites m a.cache
      (fixedWrites a.preset (u64At m a.validators) ++ entryWrites a.preset index)) atWrite 0
    rw [← hs.memory]
    exact writeMatches _ _ _ hspan (by decide)
  · simp only [loopBlock, List.map_cons, List.map_nil, observe, he1, he2, he3, he4]
    change accessOf nextEntry s ++ accessOf clearEntry s1 ++
      accessOf nextCount s2 ++ accessOf jumpLoop s3 ++ [] = _
    have hpt : s1.regs.get .rdx = addr atWrite := by
      change (s.regs.set .rdx (addr atWrite)).get .rdx = _
      exact regs_set_same _ _ _
    simp [accessOf, dataAccesses, operandAccess, nextEntry, nextCount, jumpLoop,
      clearEntry, storeImm, atReg, Ea.addr, Ea.offset, hpt, writeBytes, atWrite,
      show addr 0 = 0#64 by rfl, Size.bytes, Size.bits]
  · intro y hy
    simp only [loopBlock, List.map_cons, List.map_nil, observe, he1, he2, he3, he4,
      List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact hs.frame.rsp

theorem evalLoop {e : Env} {a : Args} {m : Memory} {s : Cpu} {index remaining : Nat}
    (ha : admitted e m a) (entry : Entry m a)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent)
    (hlen : index + remaining ≤ u64At m a.validators)
    (hs : LoopState e a m s index remaining) :
    ∃ t, Run e.fetch s (loopTrace e remaining) t ∧ LoopState e a m t (index + remaining) 0 ∧
      accessList (observe s ((loopTrace e remaining).map Prod.snd)) = loopWrites a index remaining ∧
      ∀ y ∈ observe s ((loopTrace e remaining).map Prod.snd),
        y.1.regs.get .rsp = e.cpu.regs.get .rsp := by
  induction remaining generalizing s index with
  | zero =>
    exact ⟨s, .nil s, hs, rfl, fun _ h => nomatch h⟩
  | succ remaining ih =>
    obtain ⟨middle, first, hfollow, firstWrites, firstRsp⟩ :=
      stepLoop ha entry hsize (by omega) hs
    obtain ⟨t, rest, hdone, nextWrites, nextRsp⟩ :=
      ih (by omega : index + 1 + remaining ≤ u64At m a.validators) hfollow
    refine ⟨t, joinsRun first rest, ?_, ?_, ?_⟩
    · rwa [show index + (remaining + 1) = index + 1 + remaining by omega]
    · rw [loopTrace, List.map_append, observe_append, run_foldl_eq first, accessList,
        List.flatMap_append]
      change accessList (observe s ((loopBlock e).map Prod.snd)) ++
        accessList (observe middle ((loopTrace e remaining).map Prod.snd)) = _
      rw [firstWrites, nextWrites]
      rfl
    · intro y hy
      rw [loopTrace, List.map_append, observe_append, run_foldl_eq first] at hy
      exact (List.mem_append.mp hy).elim (firstRsp y) (nextRsp y)

theorem loopNoCallsOrReturns {e : Env} {n : Nat} {x : Val × Instr}
    (hx : x ∈ loopTrace e n) : isCall x.2 = false ∧ isReturn x.2 = false := by
  induction n with
  | zero => simp [loopTrace] at hx
  | succ n ih =>
    simp only [loopTrace, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [loopBlock, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact ih hx

end Lantern.Proofs.X86_64.lantern_pubkey_cache_init

import LanternProofs.X86_64.lantern_pubkey_cache_init.Replay

namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

structure StoreState (e : Env) (m : Memory) (a : Args) (s : Cpu) (off : Nat)
    (writes : List WordWrite) : Prop where
  loaded : bytesLoaded (presetBytes a.preset) e.base s.mem
  frame : Frame e s
  pc : s.rip = e.base + addr off
  cache : s.regs.get .rsi = addr a.cache
  count : s.regs.get .rcx = addr (u64At m a.validators)
  memory : s.mem.read = applyWrites m a.cache writes

def ExecStore (e : Env) (m : Memory) (a : Args) (s : Cpu) (off : Nat) (rows : List WordWrite)
    (write : WordWrite) (i : Instr) : Prop :=
  ∃ t, Run e.fetch s [(e.base + addr off, i)] t ∧
    StoreState e m a t (off + i.len) (rows ++ [write]) ∧
    accessOf i s = [writeBytes (a.cache + write.1)]

theorem storeStep {e : Env} {m : Memory} {a : Args} {s : Cpu} {off : Nat} {rows : List WordWrite}
    (ha : admitted e m a) (he : Entry m a)
    (hs : StoreState e m a s off rows)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent)
    (write : WordWrite) (hwrite : write ∈ fixedWrites a.preset (u64At m a.validators))
    (hvalue : write.2 < 2 ^ 64) (i : Instr)
    (hfetch : instrAt a.preset off = some i) (hlen : off + i.len ≤ 133)
    (hstep : step i s = next
      {s with mem := s.mem.writeSize .q (addr (a.cache + write.1)) (addr write.2)}
        (addr i.len))
    (access : accessOf i s = [writeBytes (a.cache + write.1)]) :
    ExecStore e m a s off rows write i := by
  let mem' := s.mem.writeSize .q (addr (a.cache + write.1)) (addr write.2)
  let t := next {s with mem := mem'} (addr i.len)
  have hw := wordWithin hsize (base := a.cache) (List.mem_append_left (entryWrites _ _) hwrite)
  have hb : Fits (a.cache + write.1) 8 := by
    have fc := he.cacheFit
    have hwithin := hw.2.2.1
    unfold Fits at *
    omega
  have content : mem'.read = applyWrites m a.cache (rows ++ [write]) := by
    rw [applyWrites, List.foldl_append]
    change mem'.read = storeWord (applyWrites m a.cache rows) (a.cache + write.1) write.2
    rw [← hs.memory]
    exact writeMatches s.mem _ _ hb hvalue
  have hl := loadedAfterStore ha hs.loaded (a.cache + write.1) (addr write.2) hw.2.2.2 hb
  have hp : t.rip = e.base + addr (off + i.len) := by
    change s.rip + addr i.len = _
    rw [hs.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨t, runAt ha.1 hs.frame.live hs.loaded hs.pc hfetch hlen hstep (.nil t),
    ⟨hl, ⟨hs.frame.live, hs.frame.rsp, hs.frame.df, hs.frame.saved, hs.frame.floating⟩,
      hp, hs.cache, hs.count, content⟩, access⟩

theorem storeValue {e : Env} {m : Memory} {a : Args} {s : Cpu} {off : Nat} {rows : List WordWrite}
    (ha : admitted e m a) (he : Entry m a) (hs : StoreState e m a s off rows)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent)
    {field value len : Nat} (hwrite : (field, value) ∈ fixedWrites a.preset (u64At m a.validators))
    (hvalue : value < 2 ^ 64)
    (hfetch : instrAt a.preset off = some (storeImm .rsi field value len)) (hlen : off + len ≤ 133) :
    ExecStore e m a s off rows (field, value) (storeImm .rsi field value len) := by
  apply storeStep ha he hs hsize _ hwrite hvalue _ hfetch hlen
  · rw [stepValue s hs.frame.live .rsi field value len, hs.cache, ← BitVec.ofNat_add]
    rfl
  · change accessOf (storeImm .rsi field value len) s = _
    simp [accessOf, dataAccesses, operandAccess, storeImm, atReg, Ea.addr, Ea.offset,
      hs.cache, writeBytes, Size.bytes, Size.bits, ← BitVec.ofNat_add]

theorem storeValidatorCount {e : Env} {m : Memory} {a : Args} {s : Cpu} {off : Nat}
    {rows : List WordWrite} (ha : admitted e m a) (he : Entry m a) (hs : StoreState e m a s off rows)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent)
    (hfetch : instrAt a.preset off = some storeCount) (hlen : off + 4 ≤ 133) :
    ExecStore e m a s off rows (24, u64At m a.validators) storeCount := by
  apply storeStep ha he hs hsize _ (by simp [fixedWrites]) (PubkeyCacheSize.u64At_lt _ _) _ hfetch hlen
  · rw [stepRegWrite s hs.frame.live, hs.cache, hs.count, ← show addr 24 = (24 : Val) by rfl,
      ← BitVec.ofNat_add]
    rfl
  · simp [accessOf, dataAccesses, operandAccess, storeCount, atReg, Ea.addr, Ea.offset,
      hs.cache, writeBytes, Size.bytes, Size.bits, ← show addr 24 = (24 : Val) by rfl,
      ← BitVec.ofNat_add]

def fixedTrace (e : Env) (p : Preset) : List (Val × Instr) :=
  [(e.base + addr 39, storeImm .rsi 8 validatorStride 8),
   (e.base + addr 47, storeImm .rsi 16 (fixedBytes p) 8),
   (e.base + addr 55, storeCount),
   (e.base + addr 59, storeImm .rsi sigUsed 0 8),
   (e.base + addr 67, storeImm .rsi sigRoom sigRoomBytes 8),
   (e.base + addr 75, storeImm .rsi syncValid 0 11)]

theorem writeMetadata {e : Env} {m : Memory} {a : Args} {s : Cpu} (ha : admitted e m a)
    (he : Entry m a) (hs : StoreState e m a s 39 [])
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent) :
    ∃ t, Run e.fetch s (fixedTrace e a.preset) t ∧
      StoreState e m a t 86 (fixedWrites a.preset (u64At m a.validators)) ∧
      accessList (observe s ((fixedTrace e a.preset).map Prod.snd)) =
        (fixedWrites a.preset (u64At m a.validators)).map (fun w => writeBytes (a.cache + w.1)) ∧
      ∀ y ∈ observe s ((fixedTrace e a.preset).map Prod.snd),
        y.1.regs.get .rsp = e.cpu.regs.get .rsp := by
  obtain ⟨t1, r1, f1, a1⟩ := storeValue ha he hs hsize (field := 8) (value := validatorStride) (len := 8)
    (by simp [fixedWrites]) (by rw [validatorStride_eq]; decide) (by cases a.preset <;> rfl) (by decide)
  obtain ⟨t2, r2, f2, a2⟩ := storeValue ha he f1 hsize (field := 16) (value := fixedBytes a.preset) (len := 8)
    (by simp [fixedWrites]) (by cases a.preset <;> decide) (by cases a.preset <;> rfl) (by decide)
  obtain ⟨t3, r3, f3, a3⟩ := storeValidatorCount ha he f2 hsize (by cases a.preset <;> rfl) (by change 55 + 4 ≤ 133; decide)
  obtain ⟨t4, r4, f4, a4⟩ := storeValue ha he f3 hsize (field := sigUsed) (value := 0) (len := 8)
    (by simp [fixedWrites]) (by decide) (by cases a.preset <;> rfl) (by change 59 + 8 ≤ 133; decide)
  obtain ⟨t5, r5, f5, a5⟩ := storeValue ha he f4 hsize (field := sigRoom) (value := sigRoomBytes) (len := 8)
    (by simp [fixedWrites]) (by decide) (by cases a.preset <;> rfl) (by change 67 + 8 ≤ 133; decide)
  obtain ⟨t6, r6, f6, a6⟩ := storeValue ha he f5 hsize (field := syncValid) (value := 0) (len := 11)
    (by simp [fixedWrites]) (by decide) (by cases a.preset <;> rfl) (by change 75 + 11 ≤ 133; decide)
  have hrun : Run e.fetch s (fixedTrace e a.preset) t6 :=
    joinsRun r1 (joinsRun r2 (joinsRun r3 (joinsRun r4 (joinsRun r5 r6))))
  have eq1 : step (storeImm .rsi 8 validatorStride 8) s = t1 := run_foldl_eq r1
  have eq2 : step (storeImm .rsi 16 (fixedBytes a.preset) 8) t1 = t2 := run_foldl_eq r2
  have eq3 : step storeCount t2 = t3 := run_foldl_eq r3
  have eq4 : step (storeImm .rsi sigUsed 0 8) t3 = t4 := run_foldl_eq r4
  have eq5 : step (storeImm .rsi sigRoom sigRoomBytes 8) t4 = t5 := run_foldl_eq r5
  refine ⟨t6, hrun, f6, ?_, ?_⟩
  · simp only [fixedTrace, List.map_cons, List.map_nil, observe, eq1, eq2, eq3, eq4, eq5,
      accessList, List.flatMap_cons, List.flatMap_nil, a1, a2, a3, a4, a5, a6, fixedWrites]
    rfl
  · intro y hy
    simp only [fixedTrace, List.map_cons, List.map_nil, observe, eq1, eq2, eq3, eq4, eq5,
      List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs.frame.rsp
    · exact f1.frame.rsp
    · exact f2.frame.rsp
    · exact f3.frame.rsp
    · exact f4.frame.rsp
    · exact f5.frame.rsp

def cursorTrace (e : Env) (p : Preset) : List (Val × Instr) :=
  [(e.base + addr 86, cursorInit p), (e.base + addr 93, testCount), (e.base + addr 96, jumpZero)]

theorem prepareLoop {e : Env} {m : Memory} {a : Args} {s : Cpu} (ha : admitted e m a)
    (hs : StoreState e m a s 86 (fixedWrites a.preset (u64At m a.validators))) :
    ∃ t, Run e.fetch s (cursorTrace e a.preset) t ∧ LoopState e a m t 0 (u64At m a.validators) ∧
      accessList (observe s ((cursorTrace e a.preset).map Prod.snd)) = [] ∧
      ∀ y ∈ observe s ((cursorTrace e a.preset).map Prod.snd),
        y.1.regs.get .rsp = e.cpu.regs.get .rsp := by
  let n := u64At m a.validators
  let t1 := next (put s .rdx (addr (cursor a 0))) 7
  let t2 := next {t1 with
    flags := Flags.logic .q (addr n) (t1.oracle.bits t1.oracle.cursor) t1.flags
    oracle := {t1.oracle with cursor := t1.oracle.cursor + 1}} 3
  let t := next t2 (if n = 0 then 22 else 2)
  have hcursor : s.regs.get .rsi + addr (fixedBytes a.preset - entryBytes) = addr (cursor a 0) := by
    rw [hs.cache, ← BitVec.ofNat_add]
    rfl
  have h1 : step (cursorInit a.preset) s = t1 := by
    rw [stepCursor s hs.frame.live, hcursor]
  have h2 : step testCount t1 = t2 := by
    rw [stepTest t1 (show Live t1 from hs.frame.live)]
    have hr : t1.regs.get .rcx = addr n := hs.count
    rw [hr]
  have hp1 : t1.rip = e.base + addr 93 := by change s.rip + 7 = _; rw [hs.pc, BitVec.add_assoc]; rfl
  have hp2 : t2.rip = e.base + addr 96 := by change t1.rip + 3 = _; rw [hp1, BitVec.add_assoc]; rfl
  have hcan : canonical (t2.rip + 2 + 20) = true := by
    rw [hp2, BitVec.add_assoc, BitVec.add_assoc]
    exact bytesLoaded_canonical_at hs.loaded 118 (by rw [imageSize]; decide)
  have decision : Cc.e.eval t2.flags = decide (n = 0) := by
    change Cc.e.eval (Flags.logic .q (addr n) (t1.oracle.bits t1.oracle.cursor) t1.flags) = _
    unfold Cc.eval Flags.logic Flags.fromResult Value.isZero
    simp only [trunc_q]
    by_cases h : n = 0
    · have hn : addr n = 0 := by rw [h]; rfl
      simp only [h, hn, beq_self_eq_true, decide_true]
      decide
    · have hn : addr n ≠ 0 := by
        intro hh
        have heq := congrArg BitVec.toNat hh
        change n % 2 ^ 64 = 0 at heq
        rw [Nat.mod_eq_of_lt (PubkeyCacheSize.u64At_lt _ _)] at heq
        exact h heq
      simp [h, hn]
      exact hn
  have h3 : step jumpZero t2 = t := by
    rw [stepJump t2 (show Live t2 from hs.frame.live) .e 20 hcan, decision,
      show (2 : Val) + 20 = 22 by decide]
    by_cases h : n = 0 <;> simp only [t, h, decide_true, decide_false, Bool.false_eq_true,
      ite_true, ite_false]
  have hrun : Run e.fetch s (cursorTrace e a.preset) t := by
    refine runAt ha.1 hs.frame.live hs.loaded hs.pc (by cases a.preset <;> rfl)
      (by change 86 + 7 ≤ 133; decide) h1 ?_
    refine runAt ha.1 hs.frame.live hs.loaded hp1 (by cases a.preset <;> rfl) (by decide) h2 ?_
    exact runAt ha.1 hs.frame.live hs.loaded hp2 (by cases a.preset <;> rfl) (by decide) h3 (.nil t)
  refine ⟨t, hrun, ⟨hs.loaded, ⟨hs.frame.live, hs.frame.rsp, hs.frame.df, ?_, hs.frame.floating⟩,
    ?_, ?_, hs.count, ?_⟩, ?_, ?_⟩
  · intro g hg
    have hg' : .rdx ≠ g := by
      intro he
      subst g
      simp [sysvCalleeSaved] at hg
    change (s.regs.set .rdx (addr (cursor a 0))).get g = _
    rw [regs_set_ne _ _ _ hg' _]
    exact hs.frame.saved _ hg
  · change t2.rip + (if n = 0 then 22 else 2) = _
    rw [hp2]
    by_cases h : n = 0
    · rw [ite_eq_left h, ite_eq_left h, BitVec.add_assoc]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, BitVec.add_assoc]
      rfl
  · change (s.regs.set .rdx (addr (cursor a 0))).get .rdx = _
    exact regs_set_same _ _ _
  · rw [entryWrites, List.range_zero, List.map_nil, List.append_nil]
    exact hs.memory
  · simp only [cursorTrace, List.map_cons, List.map_nil, observe, h1, h2, h3]
    rfl
  · intro y hy
    simp only [cursorTrace, List.map_cons, List.map_nil, observe, h1, h2, h3, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> exact hs.frame.rsp

end Lantern.Proofs.X86_64.lantern_pubkey_cache_init

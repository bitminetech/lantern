import LanternProofs.ARM64.lantern_pubkey_cache_init.Execution
import LanternProofs.ARM64.lantern_pubkey_cache_size.Memory

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)
open lantern_pubkey_cache_size (BytesRelation canWrite_of_perm_eq)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev nextEntry := add 12 12 10
abbrev clearEntry := write64 .xzr 12 0
abbrev nextCount := subtract 9 9 1
abbrev loopBack := Instr.cbz .W64 true (argReg 9) (-12)

theorem byteInImage {e : Env} {p : Preset} {f : Fork} (hm : Match e p f)
    (hfit : e.base.toNat + e.textBytes ≤ 2 ^ 64) {i : Nat} (hi : i < e.prog.code.length) :
    image e (e.prog.base + addr i) := by
  have hb : e.prog.base = e.base := by rw [hm.program]; rfl
  have hn : e.prog.code.length = e.textBytes := by
    rw [hm.program, hm.textBytes]
    unfold program
    rw [ofWords_code_length, Array.length_toList, wordsSize]
  rw [hn] at hi
  have hlt : e.base.toNat + i < 2 ^ 64 := by omega
  have hpc : (e.base + addr i).toNat = e.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
  unfold image Within
  rw [hb, hpc]
  omega

theorem storesPreserveCode {e : Env} {p : Preset} {f : Fork} {m m' : Arm64.Memory}
    {a : Reference.Address → Prop} (h : BytesRelation m m' a) (hm : Match e p f)
    (hfit : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hd : ∀ q, a q → ¬image e q) (hl : e.prog.CodeLoaded m) : e.prog.CodeLoaded m' := by
  unfold Program.CodeLoaded at hl ⊢
  obtain ⟨hal, hfit', hbytes⟩ := hl
  refine ⟨hal, hfit', fun i hi => ?_⟩
  let q := e.prog.base + addr i
  obtain ⟨hr, hp, hz⟩ := hbytes i hi
  exact ⟨(h.outside q (fun hq => hd q hq (byteInImage hm hfit hi))).trans hr,
    (h.perm q).trans hp, h.lazy q hz⟩

theorem exactStore (mem : Arm64.Memory) (base value : Nat)
    (hb : Fits base 8) (hv : value < 2 ^ 64) :
    (mem.write64 (addr base) (addr value)).read8 = storeWord mem.read8 base value := by
  funext q
  by_cases hq : Within base 8 q
  · have hdiff : q.toNat - base < 8 := by unfold Within at hq; omega
    have haddr : addr (base + (q.toNat - base)) = q := by
      rw [Nat.add_sub_of_le hq.1]
      exact BitVec.ofNat_toNat 64 q
    have hread := read8_write64_byte mem base hb (addr value) (q.toNat - base) hdiff
    rw [haddr] at hread
    rw [hread, storeWord, ite_eq_left hq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ (8 * (q.toNat - base)) = 256 ^ (q.toNat - base) by
      rw [Nat.pow_mul]]
    rfl
  · rw [read8_write64_outside _ _ hb _ _ hq, storeWord, ite_eq_right hq]

theorem evalAdd (s : State) (rd rn rm : Nat) :
    run (add rd rn rm) s =
      (s.writeReg64 (argReg rd) (s.readReg64 (argReg rn) + s.readReg64 (argReg rm))).advancePC := by
  simp only [add, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, State.readReg,
    State.writeReg, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, addWithCarry64_false_res,
    Bool.false_eq_true, ite_false]

theorem evalSubtract (s : State) (rd rn : Nat) (imm : BitVec 12) :
    run (subtract rd rn imm) s =
      (s.writeReg64 (argReg rd) (s.readReg64 (argReg rn) - imm.zeroExtend 64)).advancePC := by
  have hv (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
    unfold AddWithCarry64
    change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 = x - y
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
    bv_omega
  simp only [subtract, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    hv, Bool.false_eq_true, Bool.true_eq, ite_true, ite_false]

theorem evalClear (s : State) (h : s.mem.canWrite (s.readReg64 (argReg 12)) 8 = true) :
    run clearEntry s = (s.setMem (s.mem.write64 (s.readReg64 (argReg 12)) 0)).advancePC := by
  simp [clearEntry, write64, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.writeSized, State.readReg64, argReg] at h ⊢
  simp [h]

theorem evalLoopBack (s : State) :
    run loopBack s =
      if s.readReg64 (argReg 9) = 0 then s.advancePC else s.setPC (s.pc - 12) := by
  by_cases h : s.readReg64 (argReg 9) = 0#64
  · simp [loopBack, execInstWithSvc, State.readReg, h]
  · have heq : s.pc + 18446744073709551604#64 = s.pc - 12#64 := by bv_omega
    simp [loopBack, execInstWithSvc, State.readReg, h, heq]

def cursor (a : Args) (index : Nat) : Nat := a.cache + (fixedBytes a.preset - 152) + 152 * index

theorem cursorOffset (a : Args) (i : Nat) : cursor a i + 152 = a.cache + entryStatus a.preset i := by
  have hf : 152 ≤ fixedBytes a.preset := by cases a.preset <;> decide
  unfold cursor entryStatus
  change a.cache + (fixedBytes a.preset - 152) + 152 * i + 152 = a.cache + (fixedBytes a.preset + 152 * i)
  omega

theorem cursorNext (a : Args) (i : Nat) : cursor a (i + 1) = cursor a i + 152 := by
  unfold cursor
  omega

def plain (e : Env) (off : Nat) (accesses : List DataAccess := []) : Event :=
  ⟨e.base + addr off, e.state.sp, accesses, none⟩

def loopBlock (e : Env) (a : Args) (i : Nat) : List Event :=
  [plain e 116, plain e 120 [⟨true, addr (a.cache + entryStatus a.preset i), 8⟩],
   plain e 124, plain e 128]

def loopTrace (e : Env) (a : Args) (i : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => loopBlock e a i ++ loopTrace e a (i + 1) n

structure Frame (e : Env) (s : State) : Prop where
  running : s.status = .Running
  sp : s.sp = e.state.sp
  saved : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 → s.readReg64 (.gpr g) = e.state.readReg64 (.gpr g)
  floating : floatingState s = floatingState e.state

structure LoopState (e : Env) (a : Args) (m : Reference.Memory) (s : State) (index remaining : Nat) : Prop where
  loaded : e.prog.CodeLoaded s.mem
  frame : Frame e s
  pc : s.pc = e.base + (if remaining = 0 then 132 else 116)
  stride : s.readReg64 (argReg 10) = 152
  cursorValue : s.readReg64 (argReg 12) = addr (cursor a index)
  remainingCount : s.readReg64 (argReg 9) = addr remaining
  memory : s.mem.read8 = applyWrites m a.cache
    (fixedWrites a.preset (u64At m a.validators) ++ entryWrites a.preset index)
  permissions : ∀ p, s.mem.perm p = e.state.mem.perm p

theorem stepLoop {e : Env} {a : Args} {m : Reference.Memory} {s : State} {index remaining : Nat}
    (ha : admitted e m a) (he : Entry m a)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent)
    (hlen : index + remaining + 1 ≤ u64At m a.validators)
    (hs : LoopState e a m s index (remaining + 1)) :
    ∃ t, LoopState e a m t (index + 1) remaining ∧
      ∀ {finish tail}, DWalk e.prog e.mkEvent 0 t finish tail →
        DWalk e.prog e.mkEvent 0 s finish (loopBlock e a index ++ tail) := by
  let slot := a.cache + entryStatus a.preset index
  let t1 := (s.writeReg64 (argReg 12) (addr slot)).advancePC
  let mem' := s.mem.write64 (addr slot) 0
  let t2 := (t1.setMem mem').advancePC
  let t3 := (t2.writeReg64 (argReg 9) (addr remaining)).advancePC
  let t := if remaining = 0 then t3.advancePC else t3.setPC (t3.pc - 12)
  have hslot : (entryStatus a.preset index, 0) ∈
      fixedWrites a.preset (u64At m a.validators) ++ entryWrites a.preset (u64At m a.validators) := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨index, List.mem_range.mpr (by omega), rfl⟩
  have hallowed := wordWithin hsize (base := a.cache) hslot
  have hf : Fits slot 8 := by
    have hbound : entryStatus a.preset index + 8 ≤ a.extent := hallowed.2.2.1
    have hc := he.cacheFit
    unfold Fits slot at *
    omega
  have wb : e.state.mem.canWrite (addr slot) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    exact (ha.2.writePerm _ (hallowed.2.2.2 _ (lantern_pubkey_cache_size.wordAddr hf hj))).2
  have wbs : s.mem.canWrite (addr slot) 8 = true := by
    rw [canWrite_of_perm_eq hs.permissions]
    exact wb
  have relation : BytesRelation s.mem mem' (Within slot 8) :=
    ⟨fun p hp => read8_write64_outside _ _ hf _ _ hp, fun p => perm_write64 _ _ p _,
      fun p => isLazyFree_write64_false _ _ p _⟩
  have hload : e.prog.CodeLoaded mem' :=
    storesPreserveCode relation ha.1 ha.2.placed
      (fun p hp => ha.2.dataApart p (hallowed.2.2.2 p hp)) hs.loaded
  have eq1 : run nextEntry s = t1 := by
    rw [evalAdd, hs.cursorValue, hs.stride]
    change (s.writeReg64 (argReg 12) (addr (cursor a index) + addr 152)).advancePC = _
    rw [← BitVec.ofNat_add, cursorOffset]
  have reg1 : t1.readReg64 (argReg 12) = addr slot :=
    writeReg64_readReg64_same _ 12 (by decide) _
  have eq2 : run clearEntry t1 = t2 := by
    rw [evalClear t1 (by rwa [reg1]), reg1]
    rfl
  have eq3 : run nextCount t2 = t3 := by
    rw [evalSubtract]
    have hreg : t2.readReg64 (argReg 9) = addr (remaining + 1) := by
      exact (writeReg64_readReg64_diff s 12 9 (addr slot) (by decide)).trans hs.remainingCount
    rw [hreg]
    change (t2.writeReg64 (argReg 9) (addr (remaining + 1) - addr 1)).advancePC = _
    unfold addr
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  have reg3 : t3.readReg64 (argReg 9) = addr remaining :=
    writeReg64_readReg64_same _ 9 (by decide) _
  have eq4 : run loopBack t3 = t := by
    rw [evalLoopBack, reg3]
    have hfit : remaining < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (by omega) (PubkeyCacheSize.u64At_lt m a.validators)
    have hz : addr remaining = 0 ↔ remaining = 0 := by
      constructor
      · intro h
        have h' := congrArg BitVec.toNat h
        change remaining % 2 ^ 64 = 0 at h'
        rwa [Nat.mod_eq_of_lt hfit] at h'
      · rintro rfl
        rfl
    simp only [hz, t]
  have hp0 : s.pc = e.base + addr (4 * 29) := by
    have h := hs.pc
    rw [ite_eq_right (by omega : remaining + 1 ≠ 0)] at h
    exact h
  have hp1 : t1.pc = e.base + addr (4 * 30) := by change s.pc + 4 = _; rw [hp0, BitVec.add_assoc]; rfl
  have hp2 : t2.pc = e.base + addr (4 * 31) := by change t1.pc + 4 = _; rw [hp1, BitVec.add_assoc]; rfl
  have hp3 : t3.pc = e.base + addr (4 * 32) := by change t2.pc + 4 = _; rw [hp2, BitVec.add_assoc]; rfl
  have hp : t.pc = e.base + (if remaining = 0 then 132 else 116) := by
    by_cases h : remaining = 0
    · simp only [t, h, ite_true]
      change t3.pc + 4 = _
      rw [hp3, BitVec.add_assoc]
      rfl
    · simp only [t, h, ite_false]
      change t3.pc - 12 = _
      rw [hp3]
      change e.base + 128#64 - 12#64 = e.base + 116#64
      bv_omega
  refine ⟨t, ⟨?_, ?_, hp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold t
    split <;> exact hload
  · have saved (g : BitVec 5) (hg : 18 ≤ g.toNat) (hg' : g.toNat ≤ 30) :
        t3.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := by
      change (t2.writeReg64 (.gpr 9) (addr remaining)).readReg64 (.gpr g) = _
      rw [writeReg64_readReg64_diff _ 9 _ _ (by intro h; subst g; simp at hg)]
      change (s.writeReg64 (.gpr 12) (addr slot)).readReg64 (.gpr g) = _
      rw [writeReg64_readReg64_diff _ 12 _ _ (by intro h; subst g; simp at hg)]
      exact hs.frame.saved _ hg hg'
    unfold t
    split <;> exact ⟨hs.frame.running, hs.frame.sp, saved, hs.frame.floating⟩
  · have ht : t3.readReg64 (argReg 10) = 152 := by
      change (t2.writeReg64 (.gpr 9) (addr remaining)).readReg64 (.gpr 10) = _
      rw [writeReg64_readReg64_diff _ 9 10 _ (by decide)]
      exact (writeReg64_readReg64_diff s 12 10 (addr slot) (by decide)).trans hs.stride
    unfold t
    split <;> exact ht
  · have ht : t3.readReg64 (argReg 12) = addr (cursor a (index + 1)) := by
      change (t2.writeReg64 (.gpr 9) (addr remaining)).readReg64 (.gpr 12) = _
      rw [writeReg64_readReg64_diff _ 9 12 _ (by decide), cursorNext, cursorOffset]
      exact reg1
    unfold t
    split <;> exact ht
  · unfold t
    split <;> exact reg3
  · have hmem : mem'.read8 = applyWrites m a.cache
        (fixedWrites a.preset (u64At m a.validators) ++ entryWrites a.preset (index + 1)) := by
      rw [entryWrites_succ, ← List.append_assoc, applyWrites, List.foldl_append]
      change mem'.read8 = storeWord (applyWrites m a.cache
        (fixedWrites a.preset (u64At m a.validators) ++ entryWrites a.preset index)) slot 0
      rw [← hs.memory]
      exact exactStore _ _ _ hf (by decide)
    unfold t
    split <;> exact hmem
  · intro p
    have ph := (relation.perm p).trans (hs.permissions p)
    unfold t
    split <;> exact ph
  · intro finish tail htail
    have evt0 : event nextEntry s = plain e 116 := by
      have sp : s.sp = e.state.sp := hs.frame.sp
      change (⟨s.pc, s.sp, [], none⟩ : Event) = _
      rw [hp0, sp]
      rfl
    have evt1 : event clearEntry t1 = plain e 120 [⟨true, addr slot, 8⟩] := by
      have hsp : t1.sp = e.state.sp := hs.frame.sp
      simp [event, clearEntry, write64, dataAccesses, evalAddrMode, MemWidth.bytes, hp1, hsp, plain, reg1]
    have evt2 : event nextCount t2 = plain e 124 := by
      have sp : t2.sp = e.state.sp := hs.frame.sp
      change (⟨t2.pc, t2.sp, [], none⟩ : Event) = _
      rw [hp2, sp]
      rfl
    have evt3 : event loopBack t3 = plain e 128 := by
      have sp : t3.sp = e.state.sp := hs.frame.sp
      change (⟨t3.pc, t3.sp, [], none⟩ : Event) = _
      rw [hp3, sp]
      rfl
    have take {s t : State} {i : Fin 39} {ins : Instr} {ev : Event} {tail : List Event}
        (lookup : (instrs a.preset)[i.val]! = ins) (pc : s.pc = e.base + addr (4 * i.val))
        (loaded : e.prog.CodeLoaded s.mem) (running : s.status = .Running)
        (hr : isReturn ins = false) (hc : isCall ins = false)
        (eq : run ins s = t) (evt : event ins s = ev)
        (rest : DWalk e.prog e.mkEvent 0 t finish tail) :
        DWalk e.prog e.mkEvent 0 s finish (ev :: tail) := by
      have hs := stepHere ha.1 i pc loaded running (lookup.symm ▸ hr)
        (lookup.symm ▸ hc) (lookup.symm ▸ eq) rest
      simpa only [lookup, evt] using hs
    simp only [loopBlock, List.cons_append, List.nil_append]
    refine take (i := ⟨29, by decide⟩) (by cases a.preset <;> rfl) hp0 hs.loaded hs.frame.running
      rfl rfl eq1 evt0 ?_
    refine take (i := ⟨30, by decide⟩) (by cases a.preset <;> rfl) hp1 hs.loaded hs.frame.running
      rfl rfl eq2 evt1 ?_
    refine take (i := ⟨31, by decide⟩) (by cases a.preset <;> rfl) hp2 hload hs.frame.running
      rfl rfl eq3 evt2 ?_
    exact take (i := ⟨32, by decide⟩) (by cases a.preset <;> rfl) hp3 hload hs.frame.running
      rfl rfl eq4 evt3 htail

theorem evalLoop {e : Env} {a : Args} {m : Reference.Memory} {s : State} {index remaining : Nat}
    (ha : admitted e m a) (he : Entry m a)
    (hsize : exactSize a.preset (u64At m a.validators) ≤ a.extent)
    (hlen : index + remaining ≤ u64At m a.validators)
    (hs : LoopState e a m s index remaining) :
    ∃ t, LoopState e a m t (index + remaining) 0 ∧
      ∀ {finish tail}, DWalk e.prog e.mkEvent 0 t finish tail →
        DWalk e.prog e.mkEvent 0 s finish (loopTrace e a index remaining ++ tail) := by
  induction remaining generalizing index s with
  | zero => exact ⟨s, hs, fun h => h⟩
  | succ n ih =>
    obtain ⟨step, hs', one⟩ := stepLoop ha he hsize (by omega) hs
    obtain ⟨t, ht, rest⟩ := ih (by omega : index + 1 + n ≤ u64At m a.validators) hs'
    have eq : index + (n + 1) = index + 1 + n := by omega
    refine ⟨t, eq.symm ▸ ht, ?_⟩
    intro finish tail hf
    simpa only [loopTrace, List.append_assoc] using one (rest hf)

theorem loopTrace_len (e : Env) (a : Args) (i n : Nat) :
    (loopTrace e a i n).length = 4 * n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [loopTrace, List.length_append, loopBlock, List.length_cons, List.length_nil, ih]
    omega

end Lantern.Proofs.ARM64.lantern_pubkey_cache_init

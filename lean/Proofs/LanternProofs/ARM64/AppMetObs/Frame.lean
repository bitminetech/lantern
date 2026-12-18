import LanternProofs.ARM64.AppMetObs.Program

namespace Lantern.ARM64.AppMetObs

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

theorem pcEntry {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    e.state.pc = e.base + addr 0 := by simpa only [ha.1.offset] using ha.2.pc

theorem lowEq {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    low e = e.state.sp - 16 := by
  apply BitVec.eq_of_toNat_eq
  have room := ha.2.stackRoom
  have limit := e.state.sp.isLt
  have sub (x : BitVec 64) (hx : 16 ≤ x.toNat) : (x - 16).toNat = x.toNat - 16 := by bv_omega
  unfold low addr stackBase
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), sub _ room]

theorem frameFits (e : Env) {n : Nat} (hn : n + 8 ≤ 16) : Fits (stackBase e + n) 8 := by
  have := e.state.sp.isLt
  unfold Fits stackBase
  omega

theorem stackByte {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} (ho : off + 8 ≤ 16) {p : BitVec 64}
    (h : Within (stackBase e + off) 8 p) : stack e p := by
  have room := ha.2.stackRoom
  unfold stack
  rw [ha.2.stackBytes]
  unfold Within stackBase at h
  omega

theorem stackWordByte {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (n j : Nat) (hn : n + 8 ≤ 16) (hj : j < 8) :
    stack e (addr (stackBase e + n) + addr j) := by
  apply stackByte ha hn
  exact addr_within_sub (frameFits e hn) (off := 0) (by decide) hj

structure MemRel (e : Env) (a : Args) (memory : Arm64.Memory) : Prop where
  perm : ∀ p, memory.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → memory.isLazyFree p = false
  loaded : e.prog.CodeLoaded memory
  nested : (subprog e a).CodeLoaded memory

theorem MemRel.entry {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    MemRel e a e.state.mem := ⟨fun _ => rfl, fun _ h => h, ha.2.loaded, ha.1.loaded⟩

theorem MemRel.write {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {mem : Arm64.Memory} (hm : MemRel e a mem) {n : Nat} (hf : Fits n 8) (v : BitVec 64)
    (outside : ∀ q, image e q → ¬Within n 8 q)
    (other : ∀ q, subimage a q → ¬Within n 8 q) :
    MemRel e a (mem.write64 (addr n) v) := by
  refine ⟨fun q => (perm_write64 _ _ _ _).trans (hm.perm q),
    fun q h => isLazyFree_write64_false _ _ _ _ (hm.lazy q h), ?_, ?_⟩
  · have loaded := hm.loaded
    unfold Program.CodeLoaded at loaded ⊢
    obtain ⟨al, fit, bytes⟩ := loaded
    refine ⟨al, fit, fun i hi => ?_⟩
    let q := e.prog.base + addr i
    have len : e.prog.code.length = e.textBytes := by
      rw [ha.1.program, program, ofWords_code_length, Array.length_toList, ha.1.size]; rfl
    have base : e.prog.base = e.base := by rw [ha.1.program]; rfl
    have hi' : i < e.textBytes := by rwa [len] at hi
    have placed := ha.2.placed
    have hnat : q.toNat = e.base.toNat + i := by
      change (e.prog.base + addr i).toNat = _
      rw [base, BitVec.toNat_add]
      change (e.base.toNat + i % 2^64) % 2^64 = _
      rw [Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega)]
    have inside : image e q := by unfold image Within; rw [hnat]; omega
    obtain ⟨rd, pr, ly⟩ := bytes i hi
    exact ⟨(read8_write64_outside _ _ hf _ _ (outside q inside)).trans rd,
      (perm_write64 _ _ _ _).trans pr, isLazyFree_write64_false _ _ _ _ ly⟩

  have otherLoaded := hm.nested
  unfold Program.CodeLoaded at otherLoaded ⊢
  obtain ⟨al, fit, bytes⟩ := otherLoaded
  refine ⟨al, fit, fun i hi => ?_⟩
  let q := (subprog e a).base + addr i
  have len : (subprog e a).code.length = 116 := by rw [subprog,ofWords_code_length,Array.length_toList,Lantern.Proofs.ARM64.lantern_metrics_observe.wordsLength]
  rw [len] at hi
  have inside : subimage a q := by
    rw [len] at fit
    have hnat : q.toNat = (a.target).toNat + i := by
      change ((subprog e a).base + addr i).toNat = (subprog e a).base.toNat + i
      rw [BitVec.toNat_add,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega)]
    unfold subimage Within
    rw [hnat]; omega
  obtain ⟨rd, pr, ly⟩ := bytes i (by rwa [len])
  exact ⟨(read8_write64_outside _ _ hf _ _ (other q inside)).trans rd,
    (perm_write64 _ _ _ _).trans pr, isLazyFree_write64_false _ _ _ _ ly⟩

theorem MemRel.stackWrite {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {mem : Arm64.Memory} (hm : MemRel e a mem) {off : Nat} (ho : off + 8 ≤ 16) (v : BitVec 64) :
    MemRel e a (mem.write64 (addr (stackBase e + off)) v) :=
  hm.write ha (frameFits e ho) v (fun q hi h => (ha.2.stackApart q (stackByte ha ho h)).1 hi)
    (fun q hi h => (ha.1.apart q hi).1 (stackByte ha ho h))

theorem MemRel.stackCanRead {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {mem : Arm64.Memory} (hm : MemRel e a mem) (n : Nat) (hn : n + 8 ≤ 16) :
    mem.canRead (addr (stackBase e + n)) 8 = true :=
  wordCanRead _ _ _ hm.perm hm.lazy fun j hj => (ha.2.stackPerm _ (stackWordByte ha n j hn hj)).1

theorem MemRel.stackCanWrite {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {mem : Arm64.Memory} (hm : MemRel e a mem) (n : Nat) (hn : n + 8 ≤ 16) :
    mem.canWrite (addr (stackBase e + n)) 8 = true :=
  wordCanWrite _ _ _ hm.perm fun j hj => (ha.2.stackPerm _ (stackWordByte ha n j hn hj)).2

@[irreducible] def Prefix (e : Env) (start finish : State) (here : List Event) : Prop :=
  ∀ {f trail}, DWalk e.prog e.mkEvent 0 finish f trail →
    DWalk e.prog e.mkEvent 0 start f (here ++ trail)

theorem Prefix.nil (e : Env) (s : State) : Prefix e s s [] := by
  unfold Prefix
  exact fun walked => walked

theorem Prefix.append {e : Env} {s t u : State} {xs ys : List Event}
    (l : Prefix e s t xs) (r : Prefix e t u ys) : Prefix e s u (xs ++ ys) := by
  unfold Prefix at *
  intro f trail walk
  rw [List.append_assoc]
  exact l (r walk)

theorem stepAt {e : Env} {a : Args} {s t : State} {i : Nat} (ha : Match e a)
    (live : s.status = .Running) (loaded : e.prog.CodeLoaded s.mem)
    (pc : s.pc = e.base + addr (4 * i)) (within : i < 5)
    {ins : Instr} (decodeEq : (ops e a)[i]! = ins)
    (nr : isReturn ins = false) (nc : isCall ins = false)
    {ev : Event} (observed : event ins s = ev) (stepEq : e.prog.evalInst ins s = t) :
    Prefix e s t [ev] := by
  unfold Prefix
  intro f trail rest
  have fetched := (fetch ha loaded ⟨i, within⟩ pc).trans (congrArg some decodeEq)
  have walked := dwalk_flat_step live fetched nr nc (stepEq.symm ▸ rest)
  simpa only [ha.event, observed, List.singleton_append] using walked

abbrev slot (e : Env) (n : Nat) := addr (stackBase e + n)

theorem slotAdd (e : Env) (n k : Nat) : slot e n + addr k = slot e (n + k) := by
  simp only [addr, BitVec.ofNat_add, BitVec.add_assoc]

theorem slotLow (e : Env) (n : Nat) : low e + addr n = slot e n := by
  simp only [low, addr, BitVec.ofNat_add]

theorem readElsewhere (mem : Arm64.Memory) (dst src : Nat) (hDst : Fits dst 8)
    (hSrc : Fits src 8) (separate : dst + 8 ≤ src ∨ src + 8 ≤ dst) (v : BitVec 64) :
    (mem.write64 (addr dst) v).read64 (addr src) = mem.read64 (addr src) := by
  apply read64_eq_of_read8_eq
  intro j hj
  apply read8_write64_outside mem dst hDst v
  have hf := hSrc
  unfold Fits at hf
  rw [addr_add_nat _ _ (by omega)]
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

def pairMemory (e : Env) (mem : Arm64.Memory) (reg n : Nat) : Arm64.Memory :=
  (mem.write64 (slot e n) (value e.state reg)).write64 (slot e (n+8)) (value e.state (reg+1))

inductive Saved (e : Env) : Nat → Nat → Prop
  | first : Saved e 0 29
  | link : Saved e 8 30

theorem savedBound {e : Env} {n k : Nat} (h : Saved e n k) : n + 8 ≤ 16 := by
  cases h <;> omega

theorem savedAligned {e : Env} {n k : Nat} (h : Saved e n k) : n % 8 = 0 := by
  cases h <;> omega

structure StackMem (e : Env) (a : Args) (mem : Arm64.Memory) (extent : Nat) : Prop where
  permissions : MemRel e a mem
  outside : ∀ q, ¬stack e q → mem.read8 q = e.state.mem.read8 q
  saved : ∀ n k, Saved e n k → n + 8 ≤ extent → mem.read64 (slot e n) = value e.state k

theorem StackMem.start {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    StackMem e a e.state.mem 0 := ⟨MemRel.entry ha, fun _ _ => rfl, fun _ _ _ h => (by omega : False).elim⟩

theorem StackMem.writePair {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Arm64.Memory} {n reg : Nat} (h : StackMem e a mem n)
    (hn : n + 16 ≤ 16) (_al : n % 8 = 0) (s₀ : Saved e n reg) (s₁ : Saved e (n+8) (reg+1)) :
    StackMem e a (pairMemory e mem reg n) (n+16) := by
  have m0 := h.permissions.stackWrite ha (off := n) (by omega) (value e.state reg)
  have m1 := m0.stackWrite ha (off := n+8) (by omega) (value e.state (reg+1))
  refine ⟨m1, ?_, ?_⟩
  · intro q out
    unfold pairMemory
    rw [read8_write64_outside _ _ (frameFits e (by omega : n+8+8 ≤ 16)) _ _ (fun hh => out
        (stackByte ha (by omega : n+8+8 ≤ 16) hh)),
      read8_write64_outside _ _ (frameFits e (by omega : n+8 ≤ 16)) _ _ (fun hh => out
        (stackByte ha (by omega : n+8 ≤ 16) hh)), h.outside _ out]
  · intro off k s new
    have aln := savedAligned s
    have ub := savedBound s
    have uniq {i j i' l : Nat} (x : Saved e i j) (y : Saved e i' l) (same : i = i') : j = l := by
      cases x <;> cases y <;> omega
    rcases (show off + 8 ≤ n ∨ off = n ∨ off = n+8 by omega) with old | eq | eq
    · unfold pairMemory
      rw [readElsewhere _ _ _ (frameFits e (by omega : n+8+8 ≤ 16)) (frameFits e ub)
          (Or.inr (by omega)),
        readElsewhere _ _ _ (frameFits e (by omega : n+8 ≤ 16)) (frameFits e ub)
          (Or.inr (by omega)), h.saved _ _ s old]
    · subst off
      have eq := uniq s s₀ rfl
      subst k
      unfold pairMemory
      rw [readElsewhere _ _ _ (frameFits e (by omega : n+8+8 ≤ 16)) (frameFits e ub)
          (Or.inr (by omega))]
      apply read64_write64
      have hf := frameFits e ub
      have lim : stackBase e + n < 2^64 := by unfold Fits at hf; omega
      simpa only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lim] using hf
    · subst off
      have eq := uniq s s₁ rfl
      subst k
      unfold pairMemory
      apply read64_write64
      have hf := frameFits e ub
      have lim : stackBase e + (n+8) < 2^64 := by unfold Fits at hf; omega
      simpa only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lim] using hf

def frameEvent (e : Env) (i : Nat) (ds : List DataAccess) : Event :=
  ⟨e.base + addr (4*i), low e, ds, none⟩

def pairAccess (e : Env) (wr : Bool) (n : Nat) : List DataAccess :=
  [⟨wr, slot e n, 8⟩, ⟨wr, slot e (n+8), 8⟩]

structure FrameCursor (e : Env) (a : Args) (s : State) (i n : Nat) : Prop where
  pc : s.pc = e.base + addr (4*i)
  live : s.status = .Running
  sp : s.sp = low e
  fp : floatingState s = floatingState e.state
  regs : ∀ k, k < 32 → k ≠ 29 → value s k = value e.state k
  memory : StackMem e a s.mem n

theorem armSpAligned (s : State) (hs : s.sp.toNat % 16 = 0) :
    s.spAligned = true := by
  unfold State.spAligned
  apply decide_eq_true
  apply BitVec.eq_of_toNat_eq
  change (s.sp &&& (15#64)).toNat = 0
  rw [BitVec.toNat_and]
  change s.sp.toNat &&& 15 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod _ 4]
  exact hs

theorem lowAligned {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    (low e).toNat % 16 = 0 := by
  have hsp := ha.2.spAligned
  have room := ha.2.stackRoom
  have limit := e.state.sp.isLt
  have bf : e.state.sp.toNat - 16 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) limit
  unfold low addr stackBase
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bf]
  omega

theorem pushFirst {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    ∃ t, FrameCursor e a t 1 16 ∧ Prefix e e.state t [⟨e.base + addr 0, e.state.sp, pairAccess e true 0, none⟩] := by
  let s := e.state
  let mem := pairMemory e s.mem 29 0
  let t := ((s.setMem mem).writeReg64 .sp (low e)).advancePC
  have memory : StackMem e a mem 16 :=
    (StackMem.start ha).writePair ha (by decide) (by decide) .first .link
  have ea : s.sp + (0xfffffffffffffff0#64) = low e := by simpa [BitVec.sub_eq_add_neg] using (lowEq ha).symm
  have first : s.mem.canWrite (s.sp + (0xfffffffffffffff0#64)) 8 = true := by
    rw [ea]
    simpa only [Nat.add_zero, low] using (MemRel.entry ha).stackCanWrite ha 0 (by decide)
  have second : s.mem.canWrite (s.sp + (0xfffffffffffffff0#64) + 8) 8 = true := by
    rw [ea, ← show addr 8 = (8 : BitVec 64) by rfl, slotLow]
    exact (MemRel.entry ha).stackCanWrite ha 8 (by decide)
  have step : e.prog.evalInst saveFirst s = t := by
    unfold Program.evalInst
    rw [show saveFirst = .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (0xfffffffffffffff0#64)) from rfl]
    rw [step_stp_sp_pre (svc := evalSvc e.prog.svc) (29#5) (30#5) (0xfffffffffffffff0#64) s (armSpAligned s ha.2.spAligned) first second, ea]
    change (((s.setMem ((s.mem.write64 (low e) (value s 29)).write64
      (low e + addr 8) (value s 30))).writeReg64 .sp (low e)).advancePC) = _
    rw [slotLow]
    rfl
  have pc : t.pc = e.base + addr (4*1) := pcNext (pcEntry ha)
  refine ⟨t, ⟨pc, ha.2.running, rfl, rfl, fun _ _ _ => rfl, memory⟩, ?_⟩
  refine stepAt (i:=0) ha.1 ha.2.running ha.2.loaded (pcEntry ha) (by decide) (ins:=saveFirst) rfl rfl rfl ?_ step
  change Event.mk s.pc s.sp [⟨true, s.sp + (0xfffffffffffffff0#64), 8⟩, ⟨true, s.sp + (0xfffffffffffffff0#64) + 8, 8⟩] none = _
  rw [pcEntry ha, ea, ← show addr 8 = (8 : BitVec 64) by rfl, slotLow]
  rfl

theorem setFramePointer {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {s : State} (h : FrameCursor e a s 1 16) :
    ∃ t, FrameCursor e a t 2 16 ∧ Prefix e s t [frameEvent e 1 []] := by
  let t := put s 29 s.sp
  have step : e.prog.evalInst setFp s = t := step_add_imm_zero _ _ _
  refine ⟨t, ⟨pcNext h.pc, h.live, h.sp, h.fp, ?_, h.memory⟩, ?_⟩
  · intro k hk ne
    exact (putOther _ _ _ _ (by decide) hk ne).trans (h.regs k hk ne)
  · refine stepAt ha.1 h.live h.memory.permissions.loaded h.pc (by decide) (ins:=setFp) rfl rfl rfl ?_ step
    simp [event, frameEvent, dataAccesses, h.pc, h.sp]


end Lantern.ARM64.AppMetObs

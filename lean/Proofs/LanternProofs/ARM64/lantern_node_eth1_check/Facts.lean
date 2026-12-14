import LanternProofs.ARM64.lantern_node_eth1_check.Execution

namespace Lantern.Proofs.ARM64.lantern_node_eth1_check

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false

abbrev value (s : State) (k : Nat) := s.readReg64 (r k)

theorem pcEntry {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    e.state.pc = e.base + addr 0 := by simpa only [ha.1.offset] using ha.2.pc

theorem argState {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    value e.state 0 = addr a.state := ha.2.argRegs 0 (by change 0 < 2; decide)

theorem argOut {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    value e.state 1 = addr a.out := ha.2.argRegs 1 (by change 1 < 2; decide)

@[simp] theorem putValue (s : State) (d : Nat) (v : BitVec 64) (hd : d % 32 ≠ 31) :
    value (put s d v) d = v := by
  apply writeReg64_readReg64_same
  intro h
  have hv := congrArg BitVec.toNat h
  change d % 32 = 31 at hv
  exact hd hv

theorem putOther (s : State) (d k : Nat) (v : BitVec 64) (hd : d < 32) (hk : k < 32) (ne : k ≠ d) :
    value (put s d v) k = value s k := by
  apply writeReg64_readReg64_diff
  intro h
  apply ne
  have eq := congrArg BitVec.toNat h
  change k % 32 = d % 32 at eq
  simpa only [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hd] using eq

@[simp] theorem putPC (s : State) (d : Nat) (v : BitVec 64) :
    (put s d v).pc = s.pc + 4 := by
  change ((s.writeReg64 (r d) v).pc + 4) = _
  rfl

@[simp] theorem putMemPC (s : State) (mem : Arm64.Memory) :
    (putMem s mem).pc = s.pc + 4 := rfl

theorem pcNext {e : Env} {s : State} {i : Nat} (h : s.pc = e.base + addr (4 * i)) :
    s.pc + 4 = e.base + addr (4 * (i + 1)) := by
  rw [h, BitVec.add_assoc, ← show addr 4 = (4 : BitVec 64) from rfl, ← BitVec.ofNat_add, Nat.mul_succ]

@[simp] theorem putMemValue (s : State) (mem : Arm64.Memory) (k : Nat) :
    value (putMem s mem) k = value s k := rfl

@[simp] theorem putSameMem (s : State) (k : Nat) (v : BitVec 64) : (put s k v).mem = s.mem := rfl

abbrev stackBase (e : Env) : Nat := e.state.sp.toNat - 96

def low (e : Env) : BitVec 64 := addr (stackBase e)

theorem lowEq {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    low e = e.state.sp - 96 := by
  apply BitVec.eq_of_toNat_eq
  have room := ha.2.stackRoom
  have limit := e.state.sp.isLt
  have sub (x : BitVec 64) (hx : 96 ≤ x.toNat) : (x - 96).toNat = x.toNat - 96 := by bv_omega
  unfold low addr stackBase
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), sub _ room]

theorem frameFits (e : Env) {n : Nat} (hn : n + 8 ≤ 96) : Fits (stackBase e + n) 8 := by
  have := e.state.sp.isLt
  unfold Fits stackBase
  omega

theorem stackByte {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} (ho : off + 8 ≤ 96) {p : BitVec 64}
    (h : Within (stackBase e + off) 8 p) : stack e p := by
  have room := ha.2.stackRoom
  unfold stack
  rw [ha.2.stackBytes]
  unfold Within stackBase at h
  omega

theorem stackWordByte {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (n j : Nat) (hn : n + 8 ≤ 96) (hj : j < 8) :
    stack e (addr (stackBase e + n) + addr j) := by
  apply stackByte ha hn
  exact addr_within_sub (frameFits e hn) (off := 0) (by decide) hj

theorem wordCanRead (memory initial : Arm64.Memory) (loc : BitVec 64)
    (perm : ∀ p, memory.perm p = initial.perm p)
    (lazy : ∀ p, initial.isLazyFree p = false → memory.isLazyFree p = false)
    (old : ∀ j < 8, initial.canRead (loc + addr j) 1 = true) :
    memory.canRead loc 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  have h := old j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_true, BitVec.add_zero, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  exact ⟨(perm _).symm ▸ h.1, lazy _ h.2⟩

theorem wordCanWrite (memory initial : Arm64.Memory) (loc : BitVec 64)
    (perm : ∀ p, memory.perm p = initial.perm p)
    (old : ∀ j < 8, initial.canWrite (loc + addr j) 1 = true) :
    memory.canWrite loc 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  have h := old j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, BitVec.add_zero] at h ⊢
  rwa [perm]

structure MemRel (e : Env) (memory : Arm64.Memory) : Prop where
  perm : ∀ p, memory.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → memory.isLazyFree p = false
  loaded : e.prog.CodeLoaded memory

theorem MemRel.entry {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    MemRel e e.state.mem := ⟨fun _ => rfl, fun _ h => h, ha.2.loaded⟩

theorem MemRel.write {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {mem : Arm64.Memory} (hm : MemRel e mem) {n : Nat} (hf : Fits n 8) (v : BitVec 64)
    (outside : ∀ q, image e q → ¬Within n 8 q) :
    MemRel e (mem.write64 (addr n) v) := by
  refine ⟨fun q => (perm_write64 _ _ _ _).trans (hm.perm q),
    fun q h => isLazyFree_write64_false _ _ _ _ (hm.lazy q h), ?_⟩
  have loaded := hm.loaded
  unfold Program.CodeLoaded at loaded ⊢
  obtain ⟨al, fit, bytes⟩ := loaded
  refine ⟨al, fit, fun i hi => ?_⟩
  let q := e.prog.base + addr i
  have len : e.prog.code.length = e.textBytes := by
    rw [ha.1.program, program, ofWords_code_length, Array.length_toList, ha.1.size]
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

theorem MemRel.stackWrite {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {mem : Arm64.Memory} (hm : MemRel e mem) {off : Nat} (ho : off + 8 ≤ 96) (v : BitVec 64) :
    MemRel e (mem.write64 (addr (stackBase e + off)) v) :=
  hm.write ha (frameFits e ho) v (fun q hi h => (ha.2.stackApart q (stackByte ha ho h)).1 hi)

theorem MemRel.stackCanRead {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {mem : Arm64.Memory} (hm : MemRel e mem) (n : Nat) (hn : n + 8 ≤ 96) :
    mem.canRead (addr (stackBase e + n)) 8 = true :=
  wordCanRead _ _ _ hm.perm hm.lazy fun j hj => (ha.2.stackPerm _ (stackWordByte ha n j hn hj)).1

theorem MemRel.stackCanWrite {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {mem : Arm64.Memory} (hm : MemRel e mem) (n : Nat) (hn : n + 8 ≤ 96) :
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
    (pc : s.pc = e.base + addr (4 * i)) (within : i < (words a.preset a.fork).size)
    {ins : Instr} (decodeEq : (instructions a.preset a.fork)[i]! = ins)
    (nr : isReturn ins = false) (nc : isCall ins = false)
    {ev : Event} (observed : event ins s = ev) (stepEq : e.prog.evalInst ins s = t) :
    Prefix e s t [ev] := by
  unfold Prefix
  intro f trail rest
  have fetched := (fetch ha loaded ⟨i, within⟩ pc).trans (congrArg some decodeEq)
  have walked := dwalk_flat_step live fetched nr nc (stepEq.symm ▸ rest)
  simpa only [ha.event, observed, List.singleton_append] using walked

theorem read64_eq_of_read8_eq (m1 m2 : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j < 8, m1.read8 (a + BitVec.ofNat 64 j) = m2.read8 (a + BitVec.ofNat 64 j)) :
    m1.read64 a = m2.read64 a := by
  unfold Arm64.Memory.read64; dsimp only
  have h0 : m1.read8 (a + 0#64) = m2.read8 (a + 0#64) := h 0 (by omega)
  rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) (ha : Fits a.toNat 8) :
    (m.write64 a v).read64 a = v := by
  have ha_eq : a = addr a.toNat := by unfold addr; simp [BitVec.ofNat_toNat]
  rw [ha_eq]
  have hb : ∀ j < 8, (m.write64 (addr a.toNat) v).read8 (addr a.toNat + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := fun j hj => by
    have hadd : addr a.toNat + BitVec.ofNat 64 j = addr (a.toNat + j) :=
      addr_add_nat a.toNat j (by unfold Fits at ha; omega)
    rw [hadd]; exact read8_write64_byte m a.toNat ha v j hj
  have h0 : (m.write64 (addr a.toNat) v).read8 (addr a.toNat + 0#64) = v.extractLsb' 0 8 := hb 0 (by omega)
  have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega)
  have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  unfold Arm64.Memory.read64; dsimp only
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have hsp : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases hsp with h | h | h | h | h | h | h | h
  · simp [h]
  · simp [show ¬(k < 8) by omega, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show k - 8 - 8 < 8 by omega, show 16 + (k - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 < 8 by omega, show 24 + (k - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 < 8 by omega, show 32 + (k - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (k - 8 - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 48 + (k - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]
  · simp [show ¬(k < 8) by omega, show ¬(k - 8 < 8) by omega, show ¬(k - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(k - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show k - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 56 + (k - 8 - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]

end Lantern.Proofs.ARM64.lantern_node_eth1_check

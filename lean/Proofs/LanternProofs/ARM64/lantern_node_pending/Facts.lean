import LanternProofs.ARM64.lantern_node_pending.Execution

namespace Lantern.Proofs.ARM64.lantern_node_pending

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

abbrev value (s : State) (k : Nat) := s.readReg64 (r k)

theorem pcEntry {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    e.state.pc = e.base + addr 0 := by simpa only [ha.1.offset] using ha.2.pc

theorem argState {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    value e.state 0 = addr a.state := ha.2.argRegs 0 (by change 0 < 3; decide)

theorem argOut {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    value e.state 2 = addr a.out := ha.2.argRegs 2 (by change 2 < 3; decide)

theorem argKind {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    value e.state 1 = addr a.kind := ha.2.argRegs 1 (by change 1 < 3; decide)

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

theorem outFits {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    {j : Nat} (hj : j ≤ 16) : Fits (a.out + j) 8 := by
  have h := he.outFits
  unfold Fits outBytes at *
  omega

theorem kindAllows {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    {i : Nat} (hi : i < 8) : readable m a (addr a.kind + addr i) :=
  Or.inr (addr_within_sub he.kindFits (off := 0) (by decide : 0 + 8 ≤ kindBytes) hi)

theorem readsAllow {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    {k : Kind} (hk : available a.fork k = true) (hne : k ≠ .builderPayments)
    {off i : Nat} (ho : off ≤ 8) (hi : i < 8) :
    readable m a (addr (a.state + field a.preset a.fork k + off) + addr i) := by
  have enough := he.fixedFits
  have extent := he.sizeWithinExtent
  have bound := descriptor_fits a.preset a.fork k hk hne
  have regroup : a.state + field a.preset a.fork k + off = a.state + (field a.preset a.fork k + off) := by omega
  rw [regroup]
  exact Or.inl (addr_within_sub he.stateFits (off := field a.preset a.fork k + off) (by omega) hi)

theorem writesAllow {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    {off i : Nat} (ho : off ≤ 16) (hi : i < 8) :
    writable m a (addr (a.out + off) + addr i) :=
  addr_within_sub he.outFits (off := off) (by unfold outBytes; omega) hi

theorem storeFrame {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    (mem : Arm64.Memory) {j : Nat} (hj : j ≤ 16) (v : BitVec 64) (p : Lantern.Reference.Address)
    (outside : ¬writable m a p) :
    (mem.write64 (addr (a.out + j)) v).read8 p = mem.read8 p := by
  apply read8_write64_outside _ _ (outFits he hj)
  intro h
  apply outside
  unfold writable Within outBytes at *
  omega

theorem storeLoaded {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) {mem : Arm64.Memory} (old : e.prog.CodeLoaded mem)
    {j : Nat} (hj : j ≤ 16) (v : BitVec 64) :
    e.prog.CodeLoaded (mem.write64 (addr (a.out + j)) v) := by
  unfold Program.CodeLoaded at old ⊢
  obtain ⟨hal, hfit, hbytes⟩ := old
  refine ⟨hal, hfit, fun i hi => ?_⟩
  let p := e.prog.base + addr i
  have hlen : e.prog.code.length = e.textBytes := by
    rw [ha.1.program, program, ofWords_code_length, Array.length_toList, ha.1.size]
  have hb : e.prog.base = e.base := by rw [ha.1.program]; rfl
  have bound := ha.2.placed
  have hi' : i < e.textBytes := by rwa [hlen] at hi
  have hpc : p.toNat = e.base.toNat + i := by
    change (e.prog.base + addr i).toNat = _
    rw [hb, BitVec.toNat_add]
    change (e.base.toNat + i % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega)]
  have hImage : image e p := by unfold image Within; rw [hpc]; omega
  have outside : ¬writable m a p := fun h => ha.2.dataApart p h hImage
  obtain ⟨rd, perm, lazy⟩ := hbytes i hi
  exact ⟨(storeFrame he mem hj v p outside).trans rd,
    (perm_write64 mem _ p v).trans perm,
    isLazyFree_write64_false mem _ p v lazy⟩

structure Observed (e : Env) (i : Nat) (accesses : List DataAccess) where
  state : State
  pc : state.pc = e.base + addr (4 * i)
  sp : state.sp = e.state.sp
  live : state.status = .Running
  loaded : e.prog.CodeLoaded state.mem
  saved : ∀ k, 18 ≤ k → k ≤ 30 → value state k = value e.state k
  fp : floatingState state = floatingState e.state

def atIndex (e : Env) (i : Nat) (accesses : List DataAccess) : Event :=
  ⟨e.base + addr (4 * i), e.state.sp, accesses, none⟩

theorem eventAt {e : Env} {i : Nat} {d : List DataAccess} (s : Observed e i d)
    {ins : Instr} (accessEq : dataAccesses ins s.state = d)
    (targetEq : (event ins s.state).target = none) :
    event ins s.state = atIndex e i d := by
  cases ins <;> simp_all [event, atIndex, s.pc, s.sp]

def entryPoint {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) (d : List DataAccess) :
    Observed e 0 d :=
  ⟨e.state, pcEntry ha, rfl, ha.2.running, ha.2.loaded, fun _ _ _ => rfl, rfl⟩

def regPoint {e : Env} {i : Nat} {d : List DataAccess} (s : Observed e i d) (k : Nat)
    (hk : k < 18) (v : BitVec 64) (next : List DataAccess) :
    Observed e (i + 1) next where
  state := put s.state k v
  pc := (putPC _ _ _).trans (pcNext s.pc)
  sp := s.sp
  live := s.live
  loaded := s.loaded
  saved j lo hi := (putOther _ _ _ _ (by omega) (by omega) (by omega)).trans (s.saved j lo hi)
  fp := s.fp

def memPoint {e : Env} {i : Nat} {d : List DataAccess} (s : Observed e i d)
    (mem : Arm64.Memory) (loaded : e.prog.CodeLoaded mem) (next : List DataAccess) :
    Observed e (i + 1) next where
  state := putMem s.state mem
  pc := pcNext s.pc
  sp := s.sp
  live := s.live
  loaded := loaded
  saved := s.saved
  fp := s.fp

theorem stepAt {e : Env} {a : Args} {i : Nat} {d : List DataAccess} (ha : Match e a)
    (s : Observed e i d) (ih : i < (words a.preset a.fork).size)
    (ins : Instr) (decodeEq : (instructions a.preset a.fork)[i]! = ins)
    (nr : isReturn ins = false) (nc : isCall ins = false)
    (ev : event ins s.state = atIndex e i d)
    {t f : State} {trail : List Event} (stepEq : e.prog.evalInst ins s.state = t)
    (rest : DWalk e.prog e.mkEvent 0 t f trail) :
    DWalk e.prog e.mkEvent 0 s.state f (atIndex e i d :: trail) := by
  have fetched := (fetch ha s.loaded ⟨i, ih⟩ s.pc).trans (congrArg some decodeEq)
  have walk := dwalk_flat_step s.live fetched nr nc (stepEq.symm ▸ rest)
  rw [ha.event, ev] at walk
  rw [ha.event] at *
  exact walk

theorem retAt {e : Env} {a : Args} {i : Nat} (ha : Match e a)
    (s : Observed e i []) (ih : i < (words a.preset a.fork).size)
    (decodeEq : (instructions a.preset a.fork)[i]! = iRet) :
    let final := s.state.setPC (value s.state 30)
    DWalk e.prog e.mkEvent 0 s.state final [atIndex e i []] ∧ machine.returned e final := by
  intro final
  have fetched := (fetch ha s.loaded ⟨i, ih⟩ s.pc).trans (congrArg some decodeEq)
  have walked := DWalk.last s.live fetched (by decide : isReturn iRet = true)
    (show (e.prog.evalInst iRet s.state).status = .Running from s.live) (mkEv := e.mkEvent)
  rw [ha.event, eventAt s rfl rfl] at walked
  rw [ha.event]
  exact ⟨walked, ⟨⟨s.saved 30 (by decide) (by decide), s.sp,
    fun k lo hi => s.saved k (by omega) (by omega),
    s.saved 18 (by decide) (by decide)⟩, s.fp⟩⟩

end Lantern.Proofs.ARM64.lantern_node_pending

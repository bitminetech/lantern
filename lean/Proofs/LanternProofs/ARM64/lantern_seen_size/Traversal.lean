import LanternProofs.ARM64.lantern_seen_size.Execution

namespace Lantern.Proofs.ARM64.lantern_seen_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.state.sp,
    match off with
    | 0 => [⟨false, addr a.room, 8⟩, ⟨false, addr (a.room + 8), 8⟩]
    | 4 => [⟨false, addr (a.room + 16), 8⟩, ⟨false, addr (a.room + 24), 8⟩]
    | 120 => [⟨false, addr (a.room + 32), 8⟩]
    | 140 => [⟨true, addr a.size, 8⟩]
    | _ => [], none⟩

def events (e : Env) (a : Args) (path : List Nat) : List Event :=
  path.map (atOffset e a)

/-- The actual ISA execution segment can precede any compatible return walk. -/
structure Segment (e : Env) (a : Args) (s t : State) (path : List Nat) : Prop where
  prepend : ∀ {f tail}, DWalk e.prog e.mkEvent 0 t f tail →
    DWalk e.prog e.mkEvent 0 s f (events e a path ++ tail)

theorem Segment.nil (e : Env) (a : Args) (s : State) : Segment e a s s [] := ⟨fun h => h⟩

theorem Segment.append {e : Env} {a : Args} {s t u : State} {p q : List Nat}
    (h : Segment e a s t p) (j : Segment e a t u q) : Segment e a s u (p ++ q) := by
  constructor
  intro f tail last
  simpa only [events, List.map_append, List.append_assoc] using h.prepend (j.prepend last)

theorem single {e : Env} {a : Args} (hm : Match e a.preset) {s t : State} {i : Fin 40}
    (hmem : e.prog.CodeLoaded s.mem) (hp : s.pc = e.base + addr (4 * i.val))
    (hlive : s.status = .Running) (hc : isReturn instrs[i.val]! = false)
    (hn : isCall instrs[i.val]! = false) (hstep : e.prog.evalInst instrs[i.val]! s = t)
    (hev : event instrs[i.val]! s = atOffset e a (4 * i.val)) :
    Segment e a s t [4 * i.val] := by
  constructor
  intro f tail rest
  have hwalk : DWalk e.prog e.mkEvent 0 s f (e.mkEvent instrs[i.val]! s :: tail) := by
    apply dwalk_flat_step hlive (fetch hm hmem hp) hc hn
    rwa [hstep]
  rw [hm.event, hev] at hwalk
  rw [hm.event]
  exact hwalk

theorem last {e : Env} {a : Args} (hm : Match e a.preset) {s f : State} {i : Fin 40}
    (hmem : e.prog.CodeLoaded s.mem) (hp : s.pc = e.base + addr (4 * i.val))
    (hlive : s.status = .Running) (hi : instrs[i.val]! = retInst)
    (hstep : e.prog.evalInst retInst s = f)
    (hev : event retInst s = atOffset e a (4 * i.val)) :
    DWalk e.prog e.mkEvent 0 s f [atOffset e a (4 * i.val)] := by
  have hf := fetch hm hmem hp
  rw [hi] at hf
  have alive : (e.prog.evalInst retInst s).status = .Running := by rw [retStep]; exact hlive
  have h := DWalk.last hlive hf (by rfl : isReturn retInst = true) alive (mkEv := e.mkEvent)
  rw [hstep, hm.event, hev] at h
  rw [hm.event]
  exact h

theorem roomPermissions (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) {off : Nat} (hoff : off + 8 ≤ 40) :
    e.state.mem.canRead (addr (a.room + off)) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply ha.2.readPerm
  rw [← BitVec.ofNat_add, Nat.add_assoc]
  exact inRoom he.2.1 (by omega)

theorem sizePermissions (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) :
    e.state.mem.canWrite (addr a.size) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  apply (ha.2.writePerm _ ?_).2
  change Within a.size 8 (addr a.size + BitVec.ofNat 64 j)
  simpa only [Nat.add_zero] using (addr_within_sub (off := 0) he.2.2.2.1
    (by decide : 0 + 8 ≤ 8) (by omega : j < 8))

theorem imagePreserved (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ad : admitted e m a) (v : BitVec 64) :
    e.prog.CodeLoaded (e.state.mem.write64 (addr a.size) v) := by
  have old := ad.2.loaded
  unfold Arm64.Program.CodeLoaded at old ⊢
  obtain ⟨hal, hfit, hbytes⟩ := old
  refine ⟨hal, hfit, fun j hj => ?_⟩
  let p := e.prog.base + addr j
  have hlen : e.prog.code.length = 160 := by
    rw [ad.1.program, program, ofWords_code_length, Array.length_toList, wordsSize]
  have hb : e.prog.base = e.base := by rw [ad.1.program]; rfl
  have hbounds : e.base.toNat + 160 ≤ 2 ^ 64 := by simpa only [ad.1.size] using ad.2.placed
  have hj' : j < 160 := by rwa [hlen] at hj
  have hpc : p.toNat = e.base.toNat + j := by
    change (e.prog.base + addr j).toNat = _
    rw [hb, BitVec.toNat_add, addr_exact (by omega), Nat.mod_eq_of_lt (by omega)]
  have hi : image e p := by unfold image Within; rw [hpc, ad.1.size]; omega
  have outside : ¬Within a.size 8 p := fun h => ad.2.dataApart p h hi
  obtain ⟨rd, perm, lazy⟩ := hbytes j hj
  exact ⟨(read8_write64_outside e.state.mem a.size he.2.2.2.1 v p outside).trans rd,
    (perm_write64 e.state.mem (addr a.size) p v).trans perm,
    isLazyFree_write64_false e.state.mem (addr a.size) p v lazy⟩

structure Frame (start finish : State) : Prop where
  mem : finish.mem = start.mem
  sp : finish.sp = start.sp
  status : finish.status = start.status
  saved : ∀ i, 18 ≤ i → i ≤ 30 → value finish i = value start i
  fp : floatingState finish = floatingState start

theorem Frame.refl (s : State) : Frame s s := ⟨rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩

theorem Frame.trans {s t u : State} (h : Frame s t) (j : Frame t u) : Frame s u :=
  ⟨j.mem.trans h.mem, j.sp.trans h.sp, j.status.trans h.status,
    fun i hi hj => (j.saved i hi hj).trans (h.saved i hi hj), j.fp.trans h.fp⟩

theorem value_setPC (s : State) (pc : BitVec 64) (j : Nat) :
    value (s.setPC pc) j = value s j := by simp [value, State.setPC, State.readReg64]

theorem value_advancePC (s : State) (j : Nat) :
    value s.advancePC j = value s j := by simp [value, State.advancePC, State.readReg64]

theorem value_setPState (s : State) (ps : PState) (j : Nat) :
    value (s.setPState ps) j = value s j := by simp [value, State.setPState, State.readReg64]

theorem value_put_same (s : State) (i : Nat) (h : i < 31) (v : BitVec 64) :
    value (put s i v) i = v := by
  apply writeReg64_readReg64_same
  intro he
  have he := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 5)] at he
  change i = 31 at he
  omega

theorem value_put_ne (s : State) (i j : Nat) (hi : i < 32) (hj : j < 32) (hne : j ≠ i)
    (v : BitVec 64) : value (put s i v) j = value s j := by
  apply writeReg64_readReg64_diff
  intro he
  have he := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  exact hne he

theorem frame_put (s : State) (i : Nat) (h : i < 18) (v : BitVec 64) : Frame s (put s i v) :=
  ⟨rfl, rfl, rfl, fun j hj hk => value_put_ne s i j (by omega) (by omega) (by omega) v, rfl⟩

def loopPath (n : Nat) : List Nat :=
  (List.replicate n [28, 32, 36, 40]).flatten ++ [28, 32]

theorem loopPathLength (n : Nat) : (loopPath n).length = 4 * n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [loopPath, List.replicate_succ, List.flatten_cons, List.length_append] at ih ⊢
    simp at *
    omega

/-- The sole backward transfer doubles x7, up to the least admissible power of two. -/
theorem traverseLoop (e : Env) (a : Args) (hm : Match e a.preset) (k : Nat) (hk : k < 2 ^ 31)
    (n : Nat) (hn : n ≤ 32) (hslots : indexSlots k = 2 ^ n)
    (i fuel : Nat) (hcount : i + fuel = n) (s : State)
    (hpc : s.pc = e.base + addr 28) (hsp : s.sp = e.state.sp) (hl : s.status = .Running)
    (hc : e.prog.CodeLoaded s.mem) (h7 : value s 7 = addr (2 ^ i)) (h8 : value s 8 = addr (2 * k)) :
    ∃ t, Segment e a s t (loopPath fuel) ∧ Frame s t ∧
      t.pc = e.base + addr 44 ∧ value t 7 = addr (indexSlots k) ∧
      ∀ j, j < 32 → j ≠ 7 → value t j = value s j := by
  induction fuel generalizing i s with
  | zero =>
    have hin : i = n := by omega
    let c := (s.setPState (AddWithCarry64 (value s 7) (~~~(value s 8)) true).2).advancePC
    have cpc : c.pc = e.base + addr 32 := by
      change s.pc + 4#64 = _
      rw [hpc, BitVec.add_assoc]
      rfl
    have carry : c.pstate.c = true := by
      change (AddWithCarry64 (value s 7) (~~~(value s 8)) true).2.c = true
      rw [cmpCarry, h7, h8, addr_exact (by omega), addr_exact (slots_approx_lt (by omega)),
        hin, decide_eq_true_eq]
      exact slots_done hslots
    let t := c.setPC (c.pc + 12)
    have et : t.pc = e.base + addr 44 := by
      change c.pc + 12#64 = _
      rw [cpc, BitVec.add_assoc]
      rfl
    have ec : event instrs[7]! s = atOffset e a 28 := by
      change Event.mk s.pc s.sp [] none = _
      rw [hpc, hsp]
      rfl
    have ec' : event instrs[8]! c = atOffset e a 32 := by
      change Event.mk c.pc s.sp [] none = _
      rw [cpc, hsp]
      rfl
    have sc := single hm (i := ⟨7, by decide⟩) hc hpc hl rfl rfl (cmpStep e.prog s) ec
    have sb := single hm (s := c) (i := ⟨8, by decide⟩) hc cpc hl rfl rfl
      (condBranch e.prog c 12 true carry) ec'
    exact ⟨t, sc.append sb, ⟨rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩, et, by change value s 7 = _; rw [h7, hslots, hin],
      fun _ _ _ => rfl⟩
  | succ fuel ih =>
    have hi : i < n := by omega
    let c := (s.setPState (AddWithCarry64 (value s 7) (~~~(value s 8)) true).2).advancePC
    have cpc : c.pc = e.base + addr 32 := by
      change s.pc + 4#64 = _
      rw [hpc, BitVec.add_assoc]
      rfl
    have carry : c.pstate.c = false := by
      change (AddWithCarry64 (value s 7) (~~~(value s 8)) true).2.c = false
      rw [cmpCarry, h7, h8, addr_exact (by omega), addr_exact (slots_approx_lt (by omega)),
        decide_eq_false_iff_not]
      exact Nat.not_le_of_gt (slots_continue hslots hi)
    let b := c.setPC (c.pc + 4)
    have bpc : b.pc = e.base + addr 36 := by
      change c.pc + 4#64 = _
      rw [cpc, BitVec.add_assoc]
      rfl
    let doubled := value b 7 <<< (1 : Nat)
    let d := (put b 7 doubled).advancePC
    have dpc : d.pc = e.base + addr 40 := by
      change b.pc + 4#64 = _
      rw [bpc, BitVec.add_assoc]
      rfl
    let q := d.setPC (d.pc + (-12#64))
    have qpc : q.pc = e.base + addr 28 := by
      change d.pc + (-12#64) = _
      rw [dpc]
      bv_omega
    have eq : value q 7 = addr (2 ^ (i + 1)) := by
      simp only [q, d, value_setPC, value_advancePC]
      rw [value_put_same _ _ (by decide)]
      unfold doubled
      simp only [b, c, value_setPC, value_advancePC, value_setPState]
      rw [h7, shiftLow, Nat.pow_succ 2 i]
    have kq (j : Nat) (hj : j < 32) (hne : j ≠ 7) : value q j = value s j := by
      simp only [q, d, value_setPC, value_advancePC]
      rw [value_put_ne b 7 j (by decide) hj hne]
      simp only [b, c, value_setPC, value_advancePC, value_setPState]
    have fq : Frame s q :=
      ⟨rfl, rfl, rfl, fun j hj hk => kq j (by omega) (by omega), rfl⟩
    obtain ⟨t, st, ft, pt, ht, kt⟩ := ih (i + 1) (by omega) q qpc (fq.sp.trans hsp)
      (fq.status.trans hl) (show e.prog.CodeLoaded q.mem from hc) eq ((kq 8 (by decide) (by decide)).trans h8)
    have ec : event instrs[7]! s = atOffset e a 28 := by
      change Event.mk s.pc s.sp [] none = _
      rw [hpc, hsp]
      rfl
    have eb : event instrs[8]! c = atOffset e a 32 := by
      change Event.mk c.pc s.sp [] none = _
      rw [cpc, hsp]
      rfl
    have ed : event instrs[9]! b = atOffset e a 36 := by
      change Event.mk b.pc s.sp [] none = _
      rw [bpc, hsp]
      rfl
    have eq' : event instrs[10]! d = atOffset e a 40 := by
      change Event.mk d.pc s.sp [] none = _
      rw [dpc, hsp]
      rfl
    have sc := single hm (i := ⟨7, by decide⟩) hc hpc hl rfl rfl (cmpStep e.prog s) ec
    have sb := single hm (s := c) (i := ⟨8, by decide⟩) hc cpc hl rfl rfl
      (condBranch e.prog c 12 false carry) eb
    have sd := single hm (s := b) (i := ⟨9, by decide⟩) hc bpc hl rfl rfl
      (lslStep e.prog b 7 7 1 (by decide) (by decide)) ed
    have sq := single hm (s := d) (i := ⟨10, by decide⟩) hc dpc hl rfl rfl (jumpStep e.prog d) eq'
    exact ⟨t, (((sc.append sb).append sd).append sq).append st,
      fq.trans ft, pt, ht, fun j hj hne => (kt j hj hne).trans (kq j hj hne)⟩

end Lantern.Proofs.ARM64.lantern_seen_size

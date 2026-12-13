import LanternProofs.ARM64.lantern_node_size.Steps

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def accessesAt (a : Args) : Instr → List DataAccess
  | .ldr .W64 .X64 false _ (.Offset _ disp) => [⟨false, addr a.room + disp, 8⟩]
  | .str .X64 _ (.Offset _ disp) => [⟨true, addr a.size + disp, 8⟩]
  | _ => []

def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.state.sp, accessesAt a instrs[off / 4]!, none⟩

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

theorem single {e : Env} {a : Args} (hm : Match e a.preset) {s t : State} {i : Fin 136}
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

theorem last {e : Env} {a : Args} (hm : Match e a.preset) {s f : State} {i : Fin 136}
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
    (he : entry m a) (ha : admitted e m a) {off : Nat} (hoff : off + 8 ≤ roomBytes) :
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
  have hlen : e.prog.code.length = 544 := by
    rw [ad.1.program, program, ofWords_code_length, Array.length_toList, wordsSize]
  have hb : e.prog.base = e.base := by rw [ad.1.program]; rfl
  have hbounds : e.base.toNat + 544 ≤ 2 ^ 64 := by simpa only [ad.1.size] using ad.2.placed
  have hj' : j < 544 := by rwa [hlen] at hj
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
  args : ∀ i < 2, value finish i = value start i

theorem Frame.refl (s : State) : Frame s s := ⟨rfl, rfl, rfl, fun _ _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem Frame.trans {s t u : State} (h : Frame s t) (j : Frame t u) : Frame s u :=
  ⟨j.mem.trans h.mem, j.sp.trans h.sp, j.status.trans h.status,
    fun i hi hj => (j.saved i hi hj).trans (h.saved i hi hj), j.fp.trans h.fp,
    fun i hi => (j.args i hi).trans (h.args i hi)⟩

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

theorem frame_put (s : State) (i : Nat) (h : 2 ≤ i ∧ i < 18) (v : BitVec 64) : Frame s (put s i v) :=
  ⟨rfl, rfl, rfl, fun j hj hk => value_put_ne s i j (by omega) (by omega) (by omega) v, rfl,
    fun j hj => value_put_ne s i j (by omega) (by omega) (by omega) v⟩

structure Point (e : Env) (a : Args) (pc : Nat) (path : List Nat) where
  state : State
  seg : Segment e a e.state state path
  frame : Frame e.state state
  atPC : state.pc = e.base + addr pc

def enter (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a) :
    Point e a 0 [] :=
  ⟨e.state, Segment.nil e a e.state, Frame.refl e.state, by rw [ha.2.pc, ha.1.offset]⟩

def Point.next {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} {i : Fin 136} (p : Point e a (4 * i.val) path)
    {nextOff : Nat} {out : State} (frame : Frame p.state out)
    (pc : out.pc = e.base + addr nextOff)
    (hc : isReturn instrs[i.val]! = false) (hn : isCall instrs[i.val]! = false)
    (hstep : e.prog.evalInst instrs[i.val]! p.state = out)
    (hev : event instrs[i.val]! p.state = atOffset e a (4 * i.val)) :
    Point e a nextOff (path ++ [4 * i.val]) :=
  ⟨out, p.seg.append (single ha.1 (s := p.state) (i := i)
      (p.frame.mem.symm ▸ ha.2.loaded) p.atPC (p.frame.status.trans ha.2.running) hc hn hstep hev),
    p.frame.trans frame, pc⟩

theorem Point.pcAfter {e : Env} {a : Args} {pc : Nat} {path : List Nat}
    (p : Point e a pc path) : p.state.pc + 4#64 = e.base + addr (pc + 4) := by
  rw [p.atPC, BitVec.add_assoc]
  change e.base + (BitVec.ofNat 64 pc + BitVec.ofNat 64 4) = _
  rw [← BitVec.ofNat_add]

theorem regRead (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (j : Nat) : e.state.mem.read64 (addr (a.room + j)) = addr (u64At m (a.room + j)) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, addr_exact (DbSize.u64At_lt _ _)]

theorem addrAdd (x y : Nat) : addr x + addr y = addr (x + y) := (BitVec.ofNat_add _ _).symm

theorem neutralFrame {s t : State} (hmem : t.mem = s.mem) (hsp : t.sp = s.sp)
    (hst : t.status = s.status) (hreg : ∀ i, value t i = value s i)
    (hfp : floatingState t = floatingState s) : Frame s t :=
  ⟨hmem, hsp, hst, fun i _ _ => hreg i, hfp, fun i _ => hreg i⟩

theorem writtenFrame (s : State) (i : Nat) (v : BitVec 64) (h : 2 ≤ i ∧ i < 18) :
    Frame s (put s i v).advancePC := by
  obtain ⟨hm, hp, hs, hr, hf, ha⟩ := frame_put s i h v
  exact ⟨hm, hp, hs, fun j hj hk => (value_advancePC _ _).trans (hr j hj hk), hf, fun j hj => (value_advancePC _ _).trans (ha j hj)⟩

theorem eventMatches {e : Env} {a : Args} {i : Fin 136} {path : List Nat}
    (p : Point e a (4 * i.val) path) (d : Instr)
    (hd : instrs[i.val]! = d) (hac : dataAccesses d p.state = accessesAt a d)
    (hn : isCall d = false) :
    event d p.state = atOffset e a (4 * i.val) := by
  have idx : 4 * i.val / 4 = i.val := by omega
  rw [event, hac, p.atPC, p.frame.sp, atOffset, idx, hd] <;> intro x hx <;> simp [hx, isCall] at hn

def assign {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {i : Fin 136} {path : List Nat} (p : Point e a (4 * i.val) path)
    (reg : Nat) (v : BitVec 64) (hr : 2 ≤ reg ∧ reg < 18)
    {d : Instr} (hd : instrs[i.val]! = d) (hc : isReturn d = false) (hn : isCall d = false)
    (hev : dataAccesses d p.state = accessesAt a d)
    (hs : e.prog.evalInst d p.state = (put p.state reg v).advancePC) :
    Point e a (4 * i.val + 4) (path ++ [4 * i.val]) :=
  p.next ha (writtenFrame p.state reg v hr) p.pcAfter (hd.symm ▸ hc) (hd.symm ▸ hn)
    (hd.symm ▸ hs) (hd.symm ▸ eventMatches p d hd hev hn)

end Lantern.Proofs.ARM64.lantern_node_size

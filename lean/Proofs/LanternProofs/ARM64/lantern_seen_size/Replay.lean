import LanternProofs.ARM64.lantern_seen_size.Traversal

namespace Lantern.Proofs.ARM64.lantern_seen_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def prefixOffsets (keys : Nat) (exit : Exit) : List Nat :=
  if exit = .tooManyKeys then [0, 4, 8, 12, 16] else
    [0, 4, 8, 12, 16, 20, 24] ++ loopPath (loopCount keys)

def suffixOffsets (exit : Exit) : List Nat :=
  let count := match exit with
    | .tooManyKeys => 0
    | .bitsProduct => 8
    | .bitsSum => 11
    | .blocksProduct => 14
    | .blocksSum => 17
    | .headersSum => 19
    | .rootsProduct => 22
    | .rootsSum => 24
    | .success => 27
  (List.range count).map (fun i => 44 + 4 * i)

def offsets (m : Lantern.Reference.Memory) (a : Args) : List Nat :=
  let exit := outcome true m a
  prefixOffsets (roomKeys m a) exit ++ suffixOffsets exit ++
    if exit = .success then [] else [152, 156]

structure Point (e : Env) (a : Args) (pc : Nat) (path : List Nat) where
  state : State
  seg : Segment e a e.state state path
  frame : Frame e.state state
  atPC : state.pc = e.base + addr pc

def enter (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a) :
    Point e a 0 [] :=
  ⟨e.state, Segment.nil e a e.state, Frame.refl e.state, by rw [ha.2.pc, ha.1.offset]⟩

def Point.next {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} {i : Fin 40} (p : Point e a (4 * i.val) path)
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
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, addr_exact (SeenSize.u64At_lt _ _)]

theorem addrAdd (x y : Nat) : addr x + addr y = addr (x + y) := (BitVec.ofNat_add _ _).symm

theorem eventPure {e : Env} {a : Args} {pc : Nat} {path : List Nat}
    (p : Point e a pc path) (i : Instr) (h : dataAccesses i p.state = [])
    (hn : isCall i = false) (hp : pc ≠ 0 ∧ pc ≠ 4 ∧ pc ≠ 120 ∧ pc ≠ 140) :
    event i p.state = atOffset e a pc := by
  have ht : (match i with
    | .bl d => some (p.state.pc + d)
    | .blr x => some (p.state.readReg64 x)
    | _ => none) = none := by
    cases i <;> simp_all [isCall]
  simp only [event, h, ht, p.atPC, p.frame.sp]
  unfold atOffset
  split <;> simp_all

theorem neutralFrame {s t : State} (hmem : t.mem = s.mem) (hsp : t.sp = s.sp)
    (hst : t.status = s.status) (hreg : ∀ i, value t i = value s i)
    (hfp : floatingState t = floatingState s) : Frame s t :=
  ⟨hmem, hsp, hst, fun i _ _ => hreg i, hfp⟩

theorem writtenFrame (s : State) (i : Nat) (v : BitVec 64) (h : i < 18) :
    Frame s (put s i v).advancePC := by
  obtain ⟨hm, hp, hs, hr, hf⟩ := frame_put s i h v
  exact ⟨hm, hp, hs, fun j hj hk => (value_advancePC _ _).trans (hr j hj hk), hf⟩

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e a (offsets m a))
  memory : final.mem = if outcome true m a = .success then
    e.state.mem.write64 (addr a.size) (addr (exact m a)) else e.state.mem
  status : value final 0 = if outcome true m a = .success then 0 else 4
  returnAbi : Returned e final ∧ floatingState final = floatingState e.state

theorem failAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {trace : List Nat} (p : Point e a 152 trace) (hexit : outcome true m a ≠ .success)
    (hoff : offsets m a = trace ++ [152, 156]) : Nonempty (Replay e m a) := by
  let q := (put p.state 0 4).advancePC
  have s152 : e.prog.evalInst instrs[38]! p.state = q := moveStep e.prog p.state 0 4
  let p156 := p.next ha (i := ⟨38, by decide⟩) (writtenFrame p.state 0 4 (by decide))
    (nextOff := 156) p.pcAfter rfl rfl s152
    (eventPure p instrs[38]! rfl rfl (by decide))
  let out := q.setPC (value q 30)
  have stepRet : e.prog.evalInst retInst q = out := retStep e.prog q
  have hlast := last ha.1 (s := p156.state) (i := ⟨39, by decide⟩)
    (p156.frame.mem.symm ▸ ha.2.loaded) p156.atPC (p156.frame.status.trans ha.2.running)
    rfl (show e.prog.evalInst retInst p156.state = out from stepRet) (eventPure p156 retInst rfl rfl (by decide))
  have hw := p156.seg.prepend hlast
  refine ⟨⟨out, ?_, ?_, ?_, ?_⟩⟩
  · rw [hoff]
    simpa only [events, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append] using hw
  · rw [ite_eq_right hexit]
    exact p156.frame.mem
  · rw [ite_eq_right hexit]
    simp only [out, q, value_setPC, value_advancePC, value_put_same p.state 0 (by decide)]
  · refine ⟨⟨?_, p156.frame.sp, ?_, ?_⟩, p156.frame.fp⟩
    · exact p156.frame.saved 30 (by decide) (by decide)
    · intro j hj hk
      exact (value_setPC _ _ _).trans (p156.frame.saved j (by omega) (by omega))
    · exact (value_setPC _ _ _).trans (p156.frame.saved 18 (by decide) (by decide))

structure Begin (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  p : Point e a 44 ([0, 4, 8, 12, 16, 20, 24] ++ loopPath (loopCount (roomKeys m a)))
  keys : value p.state 2 = addr (roomKeys m a)
  bits : value p.state 3 = addr (roomBits m a)
  blocks : value p.state 4 = addr (roomBlocks m a)
  headers : value p.state 5 = addr (roomHeaders m a)
  fixed : value p.state 6 = 112
  slots : value p.state 7 = addr (indexSlots (roomKeys m a))
  input : value p.state 0 = addr a.room
  output : value p.state 1 = addr a.size

theorem begin (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) :
    if roomKeys m a < 2 ^ 31 then Nonempty (Begin e m a) else Nonempty (Replay e m a) := by
  let zero := enter e m a ha
  have hr (j : Nat) (h : j + 8 ≤ 40) := roomPermissions e m a he ha h
  have hi : value zero.state 0 = addr a.room := ha.2.argRegs 0 (by simp [argsList])
  have ho : value zero.state 1 = addr a.size := ha.2.argRegs 1 (by simp [argsList])
  have room8 : addr a.room + 8#64 = addr (a.room + 8) := addrAdd _ _
  have room16 : addr a.room + 16#64 = addr (a.room + 16) := addrAdd _ _
  have room24 : addr a.room + (16#64 + 8#64) = addr (a.room + 24) := addrAdd _ _
  have rk : e.state.mem.read64 (addr a.room) = addr (roomKeys m a) := regRead e m a ha 0
  let s4 := (put (put zero.state 2 (addr (roomKeys m a))) 3 (addr (roomBits m a))).advancePC
  have hread0 : zero.state.mem.canRead (value zero.state 0 + 0#64) 8 = true := by
    rw [BitVec.add_zero, hi]
    exact hr 0 (by decide)
  have hread8 : zero.state.mem.canRead (value zero.state 0 + 0#64 + 8#64) 8 = true := by
    erw [BitVec.add_zero, hi, room8]
    exact hr 8 (by decide)
  have step0 : e.prog.evalInst instrs[0]! zero.state = s4 := by
    rw [show instrs[0]! = ldp 2 3 0#64 by rfl, pairStep _ _ 2 3 0#64 hread0 hread8]
    erw [BitVec.add_zero, hi, room8]
    rw [show zero.state.mem = e.state.mem by rfl, rk, regRead e m a ha 8]
    rfl
  have event0 : event instrs[0]! zero.state = atOffset e a 0 := by
    change Event.mk zero.state.pc zero.state.sp
      [⟨false, value zero.state 0 + 0#64, 8⟩, ⟨false, value zero.state 0 + 0#64 + 8#64, 8⟩] none = _
    erw [zero.atPC, zero.frame.sp, BitVec.add_zero, BitVec.add_zero, hi, room8]
    simp [atOffset, show addr 0 = 0#64 by rfl]
  have frame4 : Frame zero.state s4 :=
    (frame_put _ 2 (by decide) _).trans (writtenFrame _ 3 _ (by decide))
  let p4 : Point e a 4 [0] := zero.next ha (i := ⟨0, by decide⟩) frame4 (nextOff := 4) zero.pcAfter rfl rfl step0 event0
  have hi4 : value s4 0 = addr a.room := by
    simp only [s4, value_advancePC, value_put_ne _ _ _ (by decide : 3 < 32)
      (by decide : 0 < 32) (by decide : 0 ≠ 3),
      value_put_ne _ _ _ (by decide : 2 < 32) (by decide : 0 < 32) (by decide : 0 ≠ 2), hi]
  let s8 := (put (put s4 4 (addr (roomBlocks m a))) 5 (addr (roomHeaders m a))).advancePC
  have hread16 : s4.mem.canRead (value s4 0 + 16#64) 8 = true := by
    rw [hi4, room16]
    exact hr 16 (by decide)
  have hread24 : s4.mem.canRead (value s4 0 + 16#64 + 8#64) 8 = true := by
    rw [BitVec.add_assoc, hi4, room24]
    exact hr 24 (by decide)
  have step4 : e.prog.evalInst instrs[1]! s4 = s8 := by
    erw [show instrs[1]! = ldp 4 5 16#64 by rfl, pairStep _ _ 4 5 16#64 hread16 hread24,
      BitVec.add_assoc, hi4, room16, room24]
    rw [show s4.mem = e.state.mem by rfl, regRead e m a ha 16, regRead e m a ha 24]
    rfl
  have event4 : event instrs[1]! s4 = atOffset e a 4 := by
    change Event.mk p4.state.pc p4.state.sp
      [⟨false, value s4 0 + 16#64, 8⟩, ⟨false, value s4 0 + 16#64 + 8#64, 8⟩] none = _
    rw [p4.atPC, p4.frame.sp, BitVec.add_assoc, hi4, room16, room24]
    rfl
  have frame8 : Frame s4 s8 :=
    (frame_put _ 4 (by decide) _).trans (writtenFrame _ 5 _ (by decide))
  let p8 : Point e a 8 [0, 4] := p4.next ha (i := ⟨1, by decide⟩) frame8 (nextOff := 8) p4.pcAfter rfl rfl step4 event4
  let s12 := (put s8 6 112).advancePC
  let p12 : Point e a 12 [0, 4, 8] := p8.next ha (i := ⟨2, by decide⟩) (writtenFrame s8 6 112 (by decide))
    (nextOff := 12) p8.pcAfter rfl rfl (moveStep e.prog s8 6 112)
    (eventPure p8 instrs[2]! rfl rfl (by decide))
  let s16 := (put s12 7 (value s12 2 >>> (31 : Nat))).advancePC
  let p16 : Point e a 16 [0, 4, 8, 12] := p12.next ha (i := ⟨3, by decide⟩) (writtenFrame s12 7 _ (by decide))
    (nextOff := 16) p12.pcAfter rfl rfl (lsrStep e.prog s12 7 2 31 (by decide))
    (eventPure p12 instrs[3]! rfl rfl (by decide))
  have hk12 : value s12 2 = addr (roomKeys m a) := by
    simp only [s12, s8, s4, value_advancePC,
      value_put_ne _ _ _ (by decide : 6 < 32) (by decide : 2 < 32) (by decide : 2 ≠ 6),
      value_put_ne _ _ _ (by decide : 5 < 32) (by decide : 2 < 32) (by decide : 2 ≠ 5),
      value_put_ne _ _ _ (by decide : 4 < 32) (by decide : 2 < 32) (by decide : 2 ≠ 4),
      value_put_ne _ _ _ (by decide : 3 < 32) (by decide : 2 < 32) (by decide : 2 ≠ 3),
      value_put_same _ _ (by decide : 2 < 31)]
  have h7 : value s16 7 = addr (roomKeys m a) >>> (31 : Nat) := by
    simp only [s16, value_advancePC, value_put_same _ _ (by decide : 7 < 31), hk12]
  by_cases hk : roomKeys m a < 2 ^ 31
  · rw [ite_eq_left hk]
    have hz : (value s16 7 != 0) = false := by
      rw [h7, (highKeyTest (k := roomKeys m a) (SeenSize.u64At_lt _ _)).mpr hk]
      rfl
    let s20 := s16.setPC (s16.pc + 4)
    let p20 : Point e a 20 [0, 4, 8, 12, 16] := p16.next ha (i := ⟨4, by decide⟩)
      (out := s20) (neutralFrame rfl rfl rfl (value_setPC _ _) rfl)
      (nextOff := 20) p16.pcAfter rfl rfl (zeroBranch e.prog s16 7 136 false hz)
      (eventPure p16 instrs[4]! rfl rfl (by decide))
    let s24 := (put s20 8 (value s20 2 <<< (1 : Nat))).advancePC
    let p24 : Point e a 24 [0, 4, 8, 12, 16, 20] := p20.next ha (i := ⟨5, by decide⟩) (writtenFrame s20 8 _ (by decide))
      (nextOff := 24) p20.pcAfter rfl rfl (lslStep e.prog s20 8 2 1 (by decide) (by decide))
      (eventPure p20 instrs[5]! rfl rfl (by decide))
    let s28 := (put s24 7 1).advancePC
    let p28 : Point e a 28 [0, 4, 8, 12, 16, 20, 24] := p24.next ha (i := ⟨6, by decide⟩) (writtenFrame s24 7 1 (by decide))
      (nextOff := 28) p24.pcAfter rfl rfl (moveStep e.prog s24 7 1)
      (eventPure p24 instrs[6]! rfl rfl (by decide))
    have h2 : value s20 2 = addr (roomKeys m a) := by
      simp only [s20, s16, value_setPC, value_advancePC,
        value_put_ne _ _ _ (by decide : 7 < 32) (by decide : 2 < 32) (by decide : 2 ≠ 7), hk12]
    have ht : value s28 8 = addr (2 * roomKeys m a) := by
      simp only [s28, s24, value_advancePC,
        value_put_ne _ _ _ (by decide : 7 < 32) (by decide : 8 < 32) (by decide : 8 ≠ 7),
        value_put_same _ _ (by decide : 8 < 31), h2, shiftLow]
      congr 1
      omega
    obtain ⟨hcount, hslots⟩ := loopCount_spec hk
    obtain ⟨endLoop, seg, fr, pc, slots, regs⟩ :=
      traverseLoop e a ha.1 (roomKeys m a) hk _ hcount hslots 0 (loopCount (roomKeys m a))
        (Nat.zero_add _) s28 p28.atPC p28.frame.sp (p28.frame.status.trans ha.2.running)
        (p28.frame.mem.symm ▸ ha.2.loaded)
        (by simp only [s28, value_advancePC, value_put_same _ _ (by decide : 7 < 31)]; rfl) ht
    let endPoint : Point e a 44 _ := ⟨endLoop, p28.seg.append seg, p28.frame.trans fr, pc⟩
    refine ⟨⟨endPoint, ?_, ?_, ?_, ?_, ?_, slots, ?_, ?_⟩⟩
    all_goals
      change value endLoop _ = _
      rw [regs]
      · simp (disch := decide) only [s28, s24, s20, s16, s12, s8, s4,
          value_setPC, value_advancePC, value_put_same, value_put_ne, hi, ho]
      all_goals decide
  · rw [ite_eq_right hk]
    have hn : (value s16 7 != 0) = true := by
      have hne : addr (roomKeys m a) >>> (31 : Nat) ≠ 0#64 :=
        fun h => hk ((highKeyTest (SeenSize.u64At_lt _ _)).mp h)
      simpa [h7, bne_iff_ne] using hne
    let s152 := s16.setPC (s16.pc + 136)
    have hp : s152.pc = e.base + addr 152 := by
      change p16.state.pc + 136#64 = _
      rw [p16.atPC, BitVec.add_assoc]
      rfl
    let first : Point e a 152 [0, 4, 8, 12, 16] := p16.next ha (i := ⟨4, by decide⟩)
      (out := s152) (neutralFrame rfl rfl rfl (value_setPC _ _) rfl) hp rfl rfl
      (zeroBranch e.prog s16 7 136 true hn) (eventPure p16 instrs[4]! rfl rfl (by decide))
    have he' : outcome true m a = .tooManyKeys := by
      simp [outcome, exitFor, Nat.le_of_not_gt hk]
    exact failAt e m a ha first (by rw [he']; decide) (by simp [offsets, he', prefixOffsets, suffixOffsets])

end Lantern.Proofs.ARM64.lantern_seen_size

import LanternProofs.ARM64.lantern_db_size.Execution

namespace Lantern.Proofs.ARM64.lantern_db_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_db_size
open Lantern.Reference Lantern.Reference.DbSize Lantern.Proofs.DbSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def prefixCount : Exit → Nat
  | .zeroRoots => 2
  | .invalidRoots => 5
  | .rootOverflow => 7
  | .slotOverflow => 12
  | .partsOverflow => 15
  | .fixedOverflow => 17
  | .success => 20

def readsSlots (exit : Exit) : Bool := prefixCount exit ≥ 12

def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.state.sp,
    match off with
    | 0 => [⟨false, addr (a.room + 8), 8⟩]
    | 32 => [⟨false, addr a.room, 8⟩]
    | 68 => [⟨true, addr a.size, 8⟩]
    | _ => [], none⟩

def events (e : Env) (a : Args) (exit : Exit) : List Event :=
  ((List.range (prefixCount exit)).map fun i => atOffset e a (4 * i)) ++
  if exit = .success then [] else [atOffset e a 80, atOffset e a 84]

private structure Prefix (e : Env) (s : State) (evs : List Event) : Prop where
  walk : ∀ {f tail}, DWalk e.prog e.mkEvent 0 s f tail → DWalk e.prog e.mkEvent 0 e.state f (evs ++ tail)

private theorem initial (e : Env) : Prefix e e.state [] := ⟨fun h => h⟩

private theorem advance {e : Env} {p : Preset} (hm : Match e p)
    {s t : State} {prior : List Event} {i : Fin 22}
    (pref : Prefix e s prior) (hmem : e.prog.CodeLoaded s.mem)
    (hp : s.pc = e.base + addr (4 * i.val)) (hlive : s.status = .Running)
    (hc : isReturn instrs[i.val]! = false) (hn : isCall instrs[i.val]! = false)
    (hstep : e.prog.evalInst instrs[i.val]! s = t)
    (hev : event instrs[i.val]! s = atOffset e a (4 * i.val)) :
    Prefix e t (prior ++ [atOffset e a (4 * i.val)]) := by
  constructor
  intro f tail rest
  have hwalk : DWalk e.prog e.mkEvent 0 s f (e.mkEvent instrs[i.val]! s :: tail) := by
    apply dwalk_flat_step hlive (fetch hm hmem hp) hc hn
    rwa [hstep]
  have stepEvent : e.mkEvent instrs[i.val]! s = atOffset e a (4 * i.val) := by
    rw [hm.event, hev]
  rw [stepEvent] at hwalk
  simpa only [List.append_assoc, List.singleton_append] using pref.walk hwalk

private theorem fetchLast {e : Env} {p : Preset} (hm : Match e p)
    {s f : State} {prior : List Event} {i : Fin 22}
    (pref : Prefix e s prior) (hmem : e.prog.CodeLoaded s.mem)
    (hp : s.pc = e.base + addr (4 * i.val)) (hlive : s.status = .Running)
    (hi : instrs[i.val]! = retInst) (hstep : e.prog.evalInst retInst s = f)
    (hev : event retInst s = atOffset e a (4 * i.val)) :
    DWalk e.prog e.mkEvent 0 e.state f (prior ++ [atOffset e a (4 * i.val)]) := by
  have hf := fetch hm hmem hp
  rw [hi] at hf
  have alive : (e.prog.evalInst retInst s).status = .Running := by rw [retStep]; exact hlive
  have h := DWalk.last hlive hf (by rfl : isReturn retInst = true) alive (mkEv := e.mkEvent)
  rw [hstep] at h
  have hEvent : e.mkEvent retInst s = atOffset e a (4 * i.val) := by
    rw [hm.event, hev]
  rw [hEvent] at h
  exact pref.walk h

theorem roomPermissions (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) {off : Nat} (hoff : off + 8 ≤ 16) :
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

private theorem imagePreserved (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ad : admitted e m a) (v : BitVec 64) :
    e.prog.CodeLoaded (e.state.mem.write64 (addr a.size) v) := by
  have old := ad.2.loaded
  unfold Arm64.Program.CodeLoaded at old ⊢
  obtain ⟨hal, hfit, hbytes⟩ := old
  refine ⟨hal, hfit, fun j hj => ?_⟩
  let p := e.prog.base + addr j
  have hlen : e.prog.code.length = 88 := by
    rw [ad.1.program, program, ofWords_code_length, Array.length_toList, wordsSize]
  have hb : e.prog.base = e.base := by rw [ad.1.program]; rfl
  have hbounds : e.base.toNat + 88 ≤ 2 ^ 64 := by simpa only [ad.1.size] using ad.2.placed
  have hj' : j < 88 := by rwa [hlen] at hj
  have hpc : p.toNat = e.base.toNat + j := by
    change (e.prog.base + addr j).toNat = _
    rw [hb, BitVec.toNat_add, addr_exact (by omega), Nat.mod_eq_of_lt (by omega)]
  have hi : image e p := by unfold image Within; rw [hpc, ad.1.size]; omega
  have outside : ¬Within a.size 8 p := fun h => ad.2.dataApart p h hi
  obtain ⟨rd, perm, lazy⟩ := hbytes j hj
  exact ⟨(read8_write64_outside e.state.mem a.size he.2.2.2.1 v p outside).trans rd,
    (perm_write64 e.state.mem (addr a.size) p v).trans perm,
    isLazyFree_write64_false e.state.mem (addr a.size) p v lazy⟩

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e a (outcome m a))
  memory : final.mem = if outcome m a = .success then
    e.state.mem.write64 (addr a.size) (addr (exactSize (u64At m a.room) (u64At m (a.room + 8))))
    else e.state.mem
  status : final.readReg64 (r 0) = if outcome m a = .success then 0 else 4
  returnAbi : Returned e final ∧ floatingState final = floatingState e.state

private theorem failAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    {s : State} {trace : List Event}
    (past : Prefix e s trace) (hpc : s.pc = e.base + addr 80)
    (htrace : events e a (outcome m a) = trace ++ [atOffset e a 80, atOffset e a 84])
    (hexit : outcome m a ≠ .success)
    (hmem : s.mem = e.state.mem) (hsp : s.sp = e.state.sp)
    (hreg : ∀ k, 18 ≤ k → k ≤ 30 → s.readReg64 (r k) = e.state.readReg64 (r k))
    (hfp : floatingState s = floatingState e.state) (hlive : s.status = .Running) :
    Nonempty (Replay e m a) := by
  have hcode : e.prog.CodeLoaded s.mem := hmem ▸ ha.2.loaded
  let q := (put s 0 4).advancePC
  have hq : e.prog.evalInst instrs[20]! s = q := moveStep e.prog s 0 4
  have hpq : q.pc = e.base + addr 84 := by change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hev : event instrs[20]! s = atOffset e a 80 := by
    change Event.mk s.pc s.sp [] none = _
    rw [hpc, hsp]
    rfl
  have pv := advance (a := a) ha.1 (i := ⟨20, by decide⟩) past hcode hpc hlive rfl rfl hq hev
  let out := q.setPC (q.readReg64 (r 30))
  have hlast : event retInst q = atOffset e a 84 := by
    change Event.mk q.pc q.sp [] none = _
    rw [hpq, show q.sp = e.state.sp from hsp]
    rfl
  have pr := fetchLast (a := a) ha.1 (i := ⟨21, by decide⟩) pv hcode hpq hlive rfl
    (retStep e.prog q) hlast
  refine ⟨⟨out, ?_, ?_, ?_, ?_⟩⟩
  · rw [htrace]
    simpa only [List.append_assoc, List.singleton_append] using pr
  · rw [ite_eq_right hexit]
    exact hmem
  · rw [ite_eq_right hexit]
    rfl
  · refine ⟨⟨?_, hsp, ?_, ?_⟩, hfp⟩
    · change q.readReg64 (r 30) = _
      rw [show q.readReg64 (r 30) = s.readReg64 (r 30) by rfl]
      exact hreg 30 (by decide) (by decide)
    · intro k hk hmax
      change (s.writeReg64 (.gpr 0) 4).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff s 0 (BitVec.ofNat 5 k) 4 (by
        intro h
        have hd := congrArg BitVec.toNat h
        change k % 32 = 0 at hd
        omega)]
      exact hreg k (by omega) (by omega)
    · exact hreg 18 (by decide) (by decide)

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨hm, hav⟩ := ha
  let b := e.state
  let slots := u64At m a.room
  let roots := u64At m (a.room + 8)
  have hs : slots < 2 ^ 64 := DbSize.u64At_lt _ _
  have hr : roots < 2 ^ 64 := DbSize.u64At_lt _ _
  let rootWord := addr roots
  let slotWord := addr slots
  have hin : b.readReg64 (r 0) = addr a.room := hav.argRegs 0 (by simp [argsList])
  have hout : b.readReg64 (r 1) = addr a.size := hav.argRegs 1 (by simp [argsList])
  have hadd : b.readReg64 (r 0) + 8#64 = addr (a.room + 8) := by
    rw [hin, ← show addr 8 = 8#64 by rfl, ← BitVec.ofNat_add]
  have hRootRead : b.mem.read64 (addr (a.room + 8)) = rootWord := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ hav.memory, addr_exact hr]
  have hSlotRead : b.mem.read64 (addr a.room) = slotWord := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ hav.memory, addr_exact hs]
  have hRootPerm : b.mem.canRead (b.readReg64 (r 0) + 8#64) 8 = true := by
    rw [hadd]
    exact roomPermissions e m a he ⟨hm, hav⟩ (by decide)
  have hSlotPerm : b.mem.canRead (b.readReg64 (r 0) + 0#64) 8 = true := by
    rw [BitVec.add_zero, hin, ← Nat.add_zero a.room]
    exact roomPermissions e m a he ⟨hm, hav⟩ (by decide)
  have hcode := hav.loaded
  let s0 := b
  have p0 : Prefix e s0 [] := initial e
  have pc0 : s0.pc = e.base + addr 0 := by rw [hav.pc, hm.offset]

  let s4 := (put s0 9 rootWord).advancePC
  have st0 : e.prog.evalInst loadRoots s0 = s4 := by
    rw [loadStep e.prog s0 9 8 hRootPerm]
    change (put s0 9 (b.mem.read64 (b.readReg64 (r 0) + 8#64))).advancePC = s4
    rw [hadd, hRootRead]
  have pc4 : s4.pc = e.base + addr 4 := by
    change s0.pc + 4#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have ev0 : event loadRoots s0 = atOffset e a 0 := by
    change Event.mk s0.pc b.sp [⟨false, b.readReg64 (r 0) + 8#64, 8⟩] none = _
    rw [pc0, hadd]; rfl
  have p4 := advance (a := a) hm (i := ⟨0, by decide⟩) p0 hcode pc0
    hav.running rfl rfl st0 ev0
  have ev4 : event zeroRoots s4 = atOffset e a 4 := by
    change Event.mk s4.pc b.sp [] none = _
    rw [pc4]; rfl
  by_cases hz : roots = 0
  · let f := s4.setPC (e.base + addr 80)
    have hb : ((s4.readReg64 (r 9) != 0#64) == false) = true := by
      change ((rootWord != 0#64) == false) = _
      simp [rootWord, addr_zero_iff hr, hz]
    have hst : e.prog.evalInst zeroRoots s4 = f := by
      rw [zeroBranch e.prog s4 false 9 76 true hb]
      change s4.setPC (s4.pc + 76#64) = _
      rw [pc4, BitVec.add_assoc]; rfl
    have pf := advance (a := a) hm (i := ⟨1, by decide⟩) p4 hcode pc4
      hav.running rfl rfl hst ev4
    have hexit : outcome m a = .zeroRoots := by
      change exitFor slots roots = _
      simp [exitFor, hz]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ rfl rfl ?_ rfl hav.running
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let s8 := s4.setPC (e.base + addr 8)
  have hb4 : ((s4.readReg64 (r 9) != 0#64) == false) = false := by
    change ((rootWord != 0#64) == false) = _
    simp [rootWord, addr_zero_iff hr, hz]
  have st4 : e.prog.evalInst zeroRoots s4 = s8 := by
    rw [zeroBranch e.prog s4 false 9 76 false hb4]
    change s4.setPC (s4.pc + 4#64) = _
    rw [pc4, BitVec.add_assoc]; rfl
  have pc8 : s8.pc = e.base + addr 8 := rfl
  have p8 := advance (a := a) hm (i := ⟨1, by decide⟩) p4 hcode pc4
    hav.running rfl rfl st4 ev4
  let s12 := (put s8 10 (rootWord - 1#64)).advancePC
  have st8 : e.prog.evalInst priorRoot s8 = s12 := priorRootStep e.prog s8
  have pc12 : s12.pc = e.base + addr 12 := by
    change s8.pc + 4#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have ev8 : event priorRoot s8 = atOffset e a 8 := by
    change Event.mk s8.pc b.sp [] none = _
    rw [pc8]; rfl
  have p12 := advance (a := a) hm (i := ⟨2, by decide⟩) p8 hcode pc8
    hav.running rfl rfl st8 ev8
  let s16 := (s12.setPState ((evalLogical .W64 .ANDS rootWord (rootWord - 1#64) s12.pstate).2.getD s12.pstate)).advancePC
  have st12 : e.prog.evalInst testAnd s12 = s16 := testAndStep e.prog s12
  have pc16 : s16.pc = e.base + addr 16 := by
    change s12.pc + 4#64 = _
    rw [pc12, BitVec.add_assoc]
    rfl
  have ev12 : event testAnd s12 = atOffset e a 12 := by
    change Event.mk s12.pc b.sp [] none = _
    rw [pc12]; rfl
  have p16 := advance (a := a) hm (i := ⟨3, by decide⟩) p12 hcode pc12
    hav.running rfl rfl st12 ev12
  have ev16 : event invalidRoots s16 = atOffset e a 16 := by
    change Event.mk s16.pc b.sp [] none = _
    rw [pc16]; rfl
  by_cases hp : ¬roots.isPowerOfTwo
  · let f := s16.setPC (e.base + addr 80)
    have hb : ConditionHolds .NE s16.pstate = true := by
      change (!((evalLogical .W64 .ANDS rootWord (rootWord - 1#64) s12.pstate).2.getD s12.pstate).z) = _
      rw [testZero]
      simp [rootWord, rootsTest hr hz, hp]
    have hst : e.prog.evalInst invalidRoots s16 = f := by
      rw [condBranch e.prog s16 .NE 64 true hb]
      change s16.setPC (s16.pc + 64#64) = _
      rw [pc16, BitVec.add_assoc]; rfl
    have pf := advance (a := a) hm (i := ⟨4, by decide⟩) p16 hcode pc16
      hav.running rfl rfl hst ev16
    have hexit : outcome m a = .invalidRoots := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ rfl rfl ?_ rfl hav.running
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hp : roots.isPowerOfTwo := Classical.not_not.mp hp
  let s20 := s16.setPC (e.base + addr 20)
  have hb16 : ConditionHolds .NE s16.pstate = false := by
    change (!((evalLogical .W64 .ANDS rootWord (rootWord - 1#64) s12.pstate).2.getD s12.pstate).z) = _
    rw [testZero]
    simp [rootWord, rootsTest hr hz, hp]
  have st16 : e.prog.evalInst invalidRoots s16 = s20 := by
    rw [condBranch e.prog s16 .NE 64 false hb16]
    change s16.setPC (s16.pc + 4#64) = _
    rw [pc16, BitVec.add_assoc]; rfl
  have pc20 : s20.pc = e.base + addr 20 := rfl
  have p20 := advance (a := a) hm (i := ⟨4, by decide⟩) p16 hcode pc16
    hav.running rfl rfl st16 ev16
  let s24 := (put s20 10 (rootWord >>> 61)).advancePC
  have st20 : e.prog.evalInst shiftHigh s20 = s24 := shiftHighStep e.prog s20
  have pc24 : s24.pc = e.base + addr 24 := by
    change s20.pc + 4#64 = _
    rw [pc20, BitVec.add_assoc]
    rfl
  have ev20 : event shiftHigh s20 = atOffset e a 20 := by
    change Event.mk s20.pc b.sp [] none = _
    rw [pc20]; rfl
  have p24 := advance (a := a) hm (i := ⟨5, by decide⟩) p20 hcode pc20
    hav.running rfl rfl st20 ev20
  have ev24 : event highRoots s24 = atOffset e a 24 := by
    change Event.mk s24.pc b.sp [] none = _
    rw [pc24]; rfl
  by_cases hbRoot : 2 ^ 64 ≤ roots * 8
  · let f := s24.setPC (e.base + addr 80)
    have hb : ((s24.readReg64 (r 10) != 0#64) == true) = true := by
      change ((rootWord >>> 61 != 0#64) == true) = _
      simp [rootWord, rootBytesHigh hr, Nat.not_lt.mpr hbRoot]
    have hst : e.prog.evalInst highRoots s24 = f := by
      rw [zeroBranch e.prog s24 true 10 56 true hb]
      change s24.setPC (s24.pc + 56#64) = _
      rw [pc24, BitVec.add_assoc]; rfl
    have pf := advance (a := a) hm (i := ⟨6, by decide⟩) p24 hcode pc24
      hav.running rfl rfl hst ev24
    have hexit : outcome m a = .rootOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ rfl rfl ?_ rfl hav.running
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let s28 := s24.setPC (e.base + addr 28)
  have hb24 : ((s24.readReg64 (r 10) != 0#64) == true) = false := by
    change ((rootWord >>> 61 != 0#64) == true) = _
    simp [rootWord, rootBytesHigh hr, Nat.lt_of_not_ge hbRoot]
  have st24 : e.prog.evalInst highRoots s24 = s28 := by
    rw [zeroBranch e.prog s24 true 10 56 false hb24]
    change s24.setPC (s24.pc + 4#64) = _
    rw [pc24, BitVec.add_assoc]; rfl
  have pc28 : s28.pc = e.base + addr 28 := rfl
  have p28 := advance (a := a) hm (i := ⟨6, by decide⟩) p24 hcode pc24
    hav.running rfl rfl st24 ev24
  let s32 := (put s28 12 (addr (roots * 8))).advancePC
  have st28 : e.prog.evalInst shiftLow s28 = s32 := by
    rw [shiftLowStep e.prog s28]
    change (put s28 12 (rootWord <<< 3)).advancePC = _
    rw [rootBytesLow]
  have pc32 : s32.pc = e.base + addr 32 := by
    change s28.pc + 4#64 = _
    rw [pc28, BitVec.add_assoc]
    rfl
  have ev28 : event shiftLow s28 = atOffset e a 28 := by
    change Event.mk s28.pc b.sp [] none = _
    rw [pc28]; rfl
  have p32 := advance (a := a) hm (i := ⟨7, by decide⟩) p28 hcode pc28
    hav.running rfl rfl st28 ev28
  let s36 := (put s32 10 slotWord).advancePC
  have st32 : e.prog.evalInst loadSlots s32 = s36 := by
    rw [loadStep e.prog s32 10 0 hSlotPerm]
    change (put s32 10 (b.mem.read64 (b.readReg64 (r 0) + 0#64))).advancePC = _
    rw [BitVec.add_zero, hin, hSlotRead]
  have pc36 : s36.pc = e.base + addr 36 := by
    change s32.pc + 4#64 = _
    rw [pc32, BitVec.add_assoc]
    rfl
  have ev32 : event loadSlots s32 = atOffset e a 32 := by
    change Event.mk s32.pc b.sp [⟨false, b.readReg64 (r 0) + 0#64, 8⟩] none = _
    rw [pc32, BitVec.add_zero, hin]; rfl
  have p36 := advance (a := a) hm (i := ⟨8, by decide⟩) p32 hcode pc32
    hav.running rfl rfl st32 ev32
  let s40 := (put s36 11 104#64).advancePC
  have st36 : e.prog.evalInst loadStride s36 = s40 := moveStep e.prog s36 11 104
  have pc40 : s40.pc = e.base + addr 40 := by
    change s36.pc + 4#64 = _
    rw [pc36, BitVec.add_assoc]
    rfl
  have ev36 : event loadStride s36 = atOffset e a 36 := by
    change Event.mk s36.pc b.sp [] none = _
    rw [pc36]; rfl
  have p40 := advance (a := a) hm (i := ⟨9, by decide⟩) p36 hcode pc36
    hav.running rfl rfl st36 ev36
  let slotHigh := (((slotWord.zeroExtend 128 * 104#128) >>> 64).truncate 64)
  let s44 := (put s40 13 slotHigh).advancePC
  have st40 : e.prog.evalInst mulHigh s40 = s44 := highStep e.prog s40
  have pc44 : s44.pc = e.base + addr 44 := by
    change s40.pc + 4#64 = _
    rw [pc40, BitVec.add_assoc]
    rfl
  have ev40 : event mulHigh s40 = atOffset e a 40 := by
    change Event.mk s40.pc b.sp [] none = _
    rw [pc40]; rfl
  have p44 := advance (a := a) hm (i := ⟨10, by decide⟩) p40 hcode pc40
    hav.running rfl rfl st40 ev40
  have ev44 : event highSlots s44 = atOffset e a 44 := by
    change Event.mk s44.pc b.sp [] none = _
    rw [pc44]; rfl
  by_cases hbSlot : 2 ^ 64 ≤ slots * 104
  · let f := s44.setPC (e.base + addr 80)
    have hb : ((s44.readReg64 (r 13) != 0#64) == true) = true := by
      change ((slotHigh != 0#64) == true) = _
      simp [slotHigh, slotWord, highProductTest hs, Nat.not_lt.mpr hbSlot]
    have hst : e.prog.evalInst highSlots s44 = f := by
      rw [zeroBranch e.prog s44 true 13 36 true hb]
      change s44.setPC (s44.pc + 36#64) = _
      rw [pc44, BitVec.add_assoc]; rfl
    have pf := advance (a := a) hm (i := ⟨11, by decide⟩) p44 hcode pc44
      hav.running rfl rfl hst ev44
    have hexit : outcome m a = .slotOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot, hbSlot]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ rfl rfl ?_ rfl hav.running
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let s48 := s44.setPC (e.base + addr 48)
  have hb44 : ((s44.readReg64 (r 13) != 0#64) == true) = false := by
    change ((slotHigh != 0#64) == true) = _
    simp [slotHigh, slotWord, highProductTest hs, Nat.lt_of_not_ge hbSlot]
  have st44 : e.prog.evalInst highSlots s44 = s48 := by
    rw [zeroBranch e.prog s44 true 13 36 false hb44]
    change s44.setPC (s44.pc + 4#64) = _
    rw [pc44, BitVec.add_assoc]; rfl
  have pc48 : s48.pc = e.base + addr 48 := rfl
  have p48 := advance (a := a) hm (i := ⟨11, by decide⟩) p44 hcode pc44
    hav.running rfl rfl st44 ev44
  let s52 := (put s48 10 (addr (slots * 104))).advancePC
  have st48 : e.prog.evalInst mulLow s48 = s52 := by
    rw [lowStep e.prog s48]
    change (put s48 10 (slotWord * addr 104)).advancePC = _
    rw [← BitVec.ofNat_mul]
  have pc52 : s52.pc = e.base + addr 52 := by
    change s48.pc + 4#64 = _
    rw [pc48, BitVec.add_assoc]
    rfl
  have ev48 : event mulLow s48 = atOffset e a 48 := by
    change Event.mk s48.pc b.sp [] none = _
    rw [pc48]; rfl
  have p52 := advance (a := a) hm (i := ⟨12, by decide⟩) p48 hcode pc48
    hav.running rfl rfl st48 ev48
  let prWord := addr (roots * 8)
  let psWord := addr (slots * 104)
  let parts := roots * 8 + slots * 104
  let partsWord := addr parts
  let s56 := ((put s52 12 partsWord).setPState (AddWithCarry64 prWord psWord false).2).advancePC
  have st52 : e.prog.evalInst addParts s52 = s56 := by
    rw [addPartsStep e.prog s52]
    change ((put s52 12 (prWord + psWord)).setPState (AddWithCarry64 prWord psWord false).2).advancePC = _
    rw [← BitVec.ofNat_add]
  have pc56 : s56.pc = e.base + addr 56 := by
    change s52.pc + 4#64 = _
    rw [pc52, BitVec.add_assoc]
    rfl
  have ev52 : event addParts s52 = atOffset e a 52 := by
    change Event.mk s52.pc b.sp [] none = _
    rw [pc52]; rfl
  have p56 := advance (a := a) hm (i := ⟨13, by decide⟩) p52 hcode pc52
    hav.running rfl rfl st52 ev52
  have ev56 : event highParts s56 = atOffset e a 56 := by
    change Event.mk s56.pc b.sp [] none = _
    rw [pc56]; rfl
  by_cases hbParts : 2 ^ 64 ≤ parts
  · let f := s56.setPC (e.base + addr 80)
    have hb : ConditionHolds .CS s56.pstate = true := by
      change (AddWithCarry64 prWord psWord false).2.c = _
      rw [addWithCarry64_false_c, addr_exact (Nat.lt_of_not_ge hbRoot), addr_exact (Nat.lt_of_not_ge hbSlot)]
      change decide (2 ^ 64 ≤ parts) = _
      simp [hbParts]
    have hst : e.prog.evalInst highParts s56 = f := by
      rw [condBranch e.prog s56 .CS 24 true hb]
      change s56.setPC (s56.pc + 24#64) = _
      rw [pc56, BitVec.add_assoc]; rfl
    have pf := advance (a := a) hm (i := ⟨14, by decide⟩) p56 hcode pc56
      hav.running rfl rfl hst ev56
    have hexit : outcome m a = .partsOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot, hbSlot, parts, hbParts]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ rfl rfl ?_ rfl hav.running
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let s60 := s56.setPC (e.base + addr 60)
  have hb56 : ConditionHolds .CS s56.pstate = false := by
    change (AddWithCarry64 prWord psWord false).2.c = _
    rw [addWithCarry64_false_c, addr_exact (Nat.lt_of_not_ge hbRoot), addr_exact (Nat.lt_of_not_ge hbSlot)]
    change decide (2 ^ 64 ≤ parts) = _
    simp [hbParts]
  have st56 : e.prog.evalInst highParts s56 = s60 := by
    rw [condBranch e.prog s56 .CS 24 false hb56]
    change s56.setPC (s56.pc + 4#64) = _
    rw [pc56, BitVec.add_assoc]; rfl
  have pc60 : s60.pc = e.base + addr 60 := rfl
  have p60 := advance (a := a) hm (i := ⟨14, by decide⟩) p56 hcode pc56
    hav.running rfl rfl st56 ev56
  let sizeWord := addr (exactSize slots roots)
  let s64 := ((put s60 12 sizeWord).setPState (AddWithCarry64 partsWord 64 false).2).advancePC
  have st60 : e.prog.evalInst addFixed s60 = s64 := by
    rw [addFixedStep e.prog s60]
    change ((put s60 12 (partsWord + addr 64)).setPState (AddWithCarry64 partsWord 64 false).2).advancePC = _
    rw [← BitVec.ofNat_add]
    rfl
  have pc64 : s64.pc = e.base + addr 64 := by
    change s60.pc + 4#64 = _
    rw [pc60, BitVec.add_assoc]
    rfl
  have ev60 : event addFixed s60 = atOffset e a 60 := by
    change Event.mk s60.pc b.sp [] none = _
    rw [pc60]; rfl
  have p64 := advance (a := a) hm (i := ⟨15, by decide⟩) p60 hcode pc60
    hav.running rfl rfl st60 ev60
  have ev64 : event highFixed s64 = atOffset e a 64 := by
    change Event.mk s64.pc b.sp [] none = _
    rw [pc64]; rfl
  by_cases hbFixed : 2 ^ 64 ≤ exactSize slots roots
  · let f := s64.setPC (e.base + addr 80)
    have hb : ConditionHolds .CS s64.pstate = true := by
      change (AddWithCarry64 partsWord 64 false).2.c = _
      rw [addWithCarry64_false_c, addr_exact (Nat.lt_of_not_ge hbParts)]
      change decide (2 ^ 64 ≤ exactSize slots roots) = _
      simp [hbFixed]
    have hst : e.prog.evalInst highFixed s64 = f := by
      rw [condBranch e.prog s64 .CS 16 true hb]
      change s64.setPC (s64.pc + 16#64) = _
      rw [pc64, BitVec.add_assoc]; rfl
    have pf := advance (a := a) hm (i := ⟨16, by decide⟩) p64 hcode pc64
      hav.running rfl rfl hst ev64
    have hexit : outcome m a = .fixedOverflow := by
      change exitFor slots roots = _
      simp [exitFor, hz, hp, hbRoot, hbSlot, parts, hbParts, hbFixed]
    apply failAt e m a ⟨hm, hav⟩ pf rfl ?_ ?_ rfl rfl ?_ rfl hav.running
    · rw [hexit]; rfl
    · rw [hexit]; decide
    · intro k hmin hmax
      have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let s68 := s64.setPC (e.base + addr 68)
  have hb64 : ConditionHolds .CS s64.pstate = false := by
    change (AddWithCarry64 partsWord 64 false).2.c = _
    rw [addWithCarry64_false_c, addr_exact (Nat.lt_of_not_ge hbParts)]
    change decide (2 ^ 64 ≤ exactSize slots roots) = _
    simp [hbFixed]
  have st64 : e.prog.evalInst highFixed s64 = s68 := by
    rw [condBranch e.prog s64 .CS 16 false hb64]
    change s64.setPC (s64.pc + 4#64) = _
    rw [pc64, BitVec.add_assoc]; rfl
  have pc68 : s68.pc = e.base + addr 68 := rfl
  have p68 := advance (a := a) hm (i := ⟨16, by decide⟩) p64 hcode pc64
    hav.running rfl rfl st64 ev64
  have hOutputPerm : s68.mem.canWrite (s68.readReg64 (r 1)) 8 = true := by
    change b.mem.canWrite (b.readReg64 (r 1)) 8 = true
    rw [hout]
    exact sizePermissions e m a he ⟨hm, hav⟩
  let s72 := (s68.setMem (b.mem.write64 (addr a.size) sizeWord)).advancePC
  have st68 : e.prog.evalInst storeSize s68 = s72 := by
    rw [storeStep e.prog s68 hOutputPerm]
    change (s68.setMem (b.mem.write64 (b.readReg64 (r 1)) sizeWord)).advancePC = _
    rw [hout]
  have pc72 : s72.pc = e.base + addr 72 := by
    change s68.pc + 4#64 = _
    rw [pc68, BitVec.add_assoc]
    rfl
  have ev68 : event storeSize s68 = atOffset e a 68 := by
    change Event.mk s68.pc b.sp [⟨true, b.readReg64 (r 1) + 0#64, 8⟩] none = _
    rw [pc68, BitVec.add_zero, hout]; rfl
  have p72 := advance (a := a) hm (i := ⟨17, by decide⟩) p68 hcode pc68
    hav.running rfl rfl st68 ev68
  have hstored : e.prog.CodeLoaded s72.mem := imagePreserved e m a he ⟨hm, hav⟩ sizeWord
  let s76 := (put s72 0 0).advancePC
  have st72 : e.prog.evalInst (movZ 0 0) s72 = s76 := moveStep e.prog s72 0 0
  have pc76 : s76.pc = e.base + addr 76 := by
    change s72.pc + 4#64 = _
    rw [pc72, BitVec.add_assoc]
    rfl
  have ev72 : event (movZ 0 0) s72 = atOffset e a 72 := by
    change Event.mk s72.pc b.sp [] none = _
    rw [pc72]; rfl
  have p76 := advance (a := a) hm (i := ⟨18, by decide⟩) p72 hstored pc72
    hav.running rfl rfl st72 ev72
  have ev76 : event retInst s76 = atOffset e a 76 := by
    change Event.mk s76.pc b.sp [] none = _
    rw [pc76]; rfl
  let final := s76.setPC (s76.readReg64 (r 30))
  have pf := fetchLast (a := a) hm (i := ⟨19, by decide⟩) p76 hstored pc76 hav.running rfl
    (retStep e.prog s76) ev76
  have hexit : outcome m a = .success := by
    change exitFor slots roots = _
    simp [exitFor, hz, hp, hbRoot, hbSlot, parts, hbParts, hbFixed]
  refine ⟨⟨final, ?_, ?_, ?_, ?_⟩⟩
  · rw [hexit]; exact pf
  · rw [hexit]; rfl
  · rw [hexit]; rfl
  · refine ⟨⟨rfl, rfl, ?_, rfl⟩, rfl⟩
    intro k hmin hmax
    have hk : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Lantern.Proofs.ARM64.lantern_db_size

import LanternProofs.ARM64.lantern_finalized_slot.Execution

namespace Lantern.Proofs.ARM64.lantern_finalized_slot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_finalized_slot
open Lantern.Reference Lantern.Reference.FinalizedSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.state.sp, match off with
    | 0 => [⟨false, addr a.epoch, 8⟩]
    | 20 => [⟨true, addr a.out, 8⟩]
    | _ => [], none⟩

def prefixOffsets (m : Lantern.Reference.Memory) (a : Args) : List Nat :=
  [0, 4, 8, 12] ++ (if high m a = 0#64 then [] else [16])

def offsets (m : Lantern.Reference.Memory) (a : Args) : List Nat :=
  prefixOffsets m a ++ [20, 24, 28]

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  (offsets m a).map (atOffset e a)

theorem eventBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).length ≤ 8 := by
  simp only [events, offsets, List.length_map, List.length_append]
  unfold prefixOffsets
  split <;> decide

private structure Prefix (e : Env) (s : State) (evs : List Event) : Prop where
  walk : ∀ {f tail}, DWalk e.prog e.mkEvent 0 s f tail →
    DWalk e.prog e.mkEvent 0 e.state f (evs ++ tail)

private theorem initial (e : Env) : Prefix e e.state [] := ⟨fun h => h⟩

private theorem advance {e : Env} {p : Preset} (hm : Match e p)
    {s t : State} {prior : List Event} {i : Fin 8}
    (pref : Prefix e s prior) (hmem : e.prog.CodeLoaded s.mem)
    (hp : s.pc = e.base + addr (4 * i.val)) (hlive : s.status = .Running)
    (hc : isReturn (instrs p)[i.val]! = false) (hn : isCall (instrs p)[i.val]! = false)
    (hstep : e.prog.evalInst (instrs p)[i.val]! s = t)
    (hev : event (instrs p)[i.val]! s = atOffset e a (4 * i.val)) :
    Prefix e t (prior ++ [atOffset e a (4 * i.val)]) := by
  constructor
  intro f tail rest
  have hwalk : DWalk e.prog e.mkEvent 0 s f (e.mkEvent (instrs p)[i.val]! s :: tail) := by
    apply dwalk_flat_step hlive (fetch hm hmem hp) hc hn
    rwa [hstep]
  have stepEvent : e.mkEvent (instrs p)[i.val]! s = atOffset e a (4 * i.val) := by
    rw [hm.event, hev]
  rw [stepEvent] at hwalk
  simpa only [List.append_assoc, List.singleton_append] using pref.walk hwalk

private theorem finish {e : Env} {p : Preset} (hm : Match e p)
    {s f : State} {prior : List Event}
    (pref : Prefix e s prior) (hmem : e.prog.CodeLoaded s.mem)
    (hp : s.pc = e.base + addr 28) (hlive : s.status = .Running)
    (hstep : e.prog.evalInst retInst s = f)
    (hev : event retInst s = atOffset e a 28) :
    DWalk e.prog e.mkEvent 0 e.state f (prior ++ [atOffset e a 28]) := by
  have hf : e.prog.fetchMem s.mem s.pc = some retInst :=
    fetch hm (i := ⟨7, by decide⟩) hmem hp
  have alive : (e.prog.evalInst retInst s).status = .Running := by
    rw [lantern_db_size.retStep]
    exact hlive
  have h := DWalk.last hlive hf (by rfl : isReturn retInst = true) alive (mkEv := e.mkEvent)
  rw [hstep] at h
  have hEvent : e.mkEvent retInst s = atOffset e a 28 := by rw [hm.event, hev]
  rw [hEvent] at h
  exact pref.walk h

private theorem keepCode (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (word : BitVec 64)
    (h : ∀ p, ¬writable m a p → (e.state.mem.write64 (addr a.out) word).read8 p = e.state.mem.read8 p) :
    e.prog.CodeLoaded (e.state.mem.write64 (addr a.out) word) := by
  have hs := ha.2.loaded
  unfold Program.CodeLoaded at hs ⊢
  obtain ⟨hal, hfit, hbytes⟩ := hs
  refine ⟨hal, hfit, fun j hj => ?_⟩
  let q := e.prog.base + addr j
  have hlen : e.prog.code.length = 32 := by
    rw [ha.1.program, program, ofWords_code_length, Array.length_toList, wordsSize]
  have hb : e.prog.base = e.base := by rw [ha.1.program]; rfl
  have hbounds : e.base.toNat + 32 ≤ 2 ^ 64 := by simpa only [ha.1.size] using ha.2.placed
  have hj' : j < 32 := by rwa [hlen] at hj
  have hpc : q.toNat = e.base.toNat + j := by
    change (e.prog.base + addr j).toNat = _
    rw [hb, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hi : image e q := by unfold image Within; rw [hpc, ha.1.size]; omega
  obtain ⟨rd, perm, lazy⟩ := hbytes j hj
  exact ⟨(h _ (fun hw => ha.2.dataApart _ hw hi)).trans rd,
    (perm_write64 _ _ q _).trans perm, isLazyFree_write64_false _ _ q _ lazy⟩

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  preReturn : State
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e m a)
  beforeSP : preReturn.sp = e.state.sp
  beforeMem : preReturn.mem = final.mem
  written : result m a (final.readReg64 (r 0)).toNat final.mem.read8
  frame : ∀ p, ¬writable m a p → final.mem.read8 p = m p
  returnAbi : Returned e final ∧ floatingState final = floatingState e.state

private theorem pcNext {e : Env} {b : BitVec 64} {n : Nat} (h : b = e.base + addr n)
    (delta : Nat) : b + addr delta = e.base + addr (n + delta) := by
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem wordByte {a : Nat} (h : Fits a 8) {j : Nat} (hj : j < 8) :
    Within a 8 (addr a + addr j) := by
  simpa only [Nat.add_zero] using AppStoreSlot.inside (off := 0) h (by decide) hj

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Nonempty (Replay e m a) := by
  let s := e.state
  let p := a.preset
  let epoch := addr (u64At m a.epoch)
  have hi := ha.2
  have hin : s.readReg64 (r 0) = addr a.epoch := hi.argRegs 0 (by simp [argsList])
  have hout : s.readReg64 (r 1) = addr a.out := hi.argRegs 1 (by simp [argsList])
  have hp0 : s.pc = e.base + addr 0 := by rw [hi.pc, ha.1.offset]
  have hread : s.mem.canRead (addr a.epoch) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact hi.readPerm _ (wordByte he.epochFits hj)
  have hwrite : s.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    exact (hi.writePerm _ (wordByte he.outFits hj)).2
  have hv : s.mem.read64 (addr a.epoch) = epoch := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ hi.memory, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)]
  let s1 := (put s 2 epoch).advancePC
  let s2 := (put s1 3 (epoch <<< shift p)).advancePC
  let s3 := (put s2 2 (high m a)).advancePC
  let atStore := if high m a = 0#64 then s3.setPC (s3.pc + 8)
                 else (put s3.advancePC 3 (-1)).advancePC
  have st0 : e.prog.evalInst load s = s1 := by rw [loadStep _ _ _ hin hread, hv]
  have st1 : e.prog.evalInst (scale p) s1 = s2 := by
    rw [scaleStep, show s1.readReg64 (r 2) = epoch from writeReg64_readReg64_same _ _ (by decide) _]
  have st2 : e.prog.evalInst (limit p) s2 = s3 := by
    rw [limitStep, show s2.readReg64 (r 2) = epoch by
      exact (writeReg64_readReg64_diff _ _ _ _ (by decide : (2#5) ≠ 3#5)).trans
        (writeReg64_readReg64_same _ _ (by decide) _)]
    rfl
  have hhi : s3.readReg64 (r 2) = high m a := writeReg64_readReg64_same _ _ (by decide) _
  have hp1 : s1.pc = e.base + addr 4 := pcNext hp0 4
  have hp2 : s2.pc = e.base + addr 8 := pcNext hp1 4
  have hp3 : s3.pc = e.base + addr 12 := pcNext hp2 4
  have hp4 : s3.advancePC.pc = e.base + addr 16 := pcNext hp3 4
  have hs : atStore.pc = e.base + addr 20 := by
    unfold atStore
    split
    · exact pcNext hp3 8
    · exact pcNext hp4 4
  have hStoreWord : atStore.readReg64 (r 3) = outputWord m a := by
    by_cases h : high m a = 0#64
    · dsimp only [atStore]
      rw [outputWord, ite_eq_left h, ite_eq_left (show high m a = (0 : BitVec 64) from h)]
      exact (writeReg64_readReg64_diff s2 2 3 _ (by decide)).trans
        (writeReg64_readReg64_same s1 3 (by decide) _)
    · dsimp only [atStore]
      rw [outputWord, ite_eq_right h, ite_eq_right (show high m a ≠ (0 : BitVec 64) from h)]
      exact writeReg64_readReg64_same s3.advancePC 3 (by decide) _
  have keepReg (k : Nat) (h2 : BitVec.ofNat 5 k ≠ 2#5) (h3 : BitVec.ofNat 5 k ≠ 3#5) :
      atStore.readReg64 (r k) = s.readReg64 (r k) := by
    have hPrefix : s3.readReg64 (r k) = s.readReg64 (r k) :=
      (writeReg64_readReg64_diff _ _ _ _ h2).trans
        ((writeReg64_readReg64_diff _ _ _ _ h3).trans (writeReg64_readReg64_diff _ _ _ _ h2))
    unfold atStore
    split
    · exact hPrefix
    · exact (writeReg64_readReg64_diff _ _ _ _ h3).trans hPrefix
  have storeMem : atStore.mem = s.mem := by unfold atStore; split <;> rfl
  have storeStatus : atStore.status = s.status := by unfold atStore; split <;> rfl
  have storeSP : atStore.sp = s.sp := by unfold atStore; split <;> rfl
  have storeFP : floatingState atStore = floatingState s := by unfold atStore; split <;> rfl
  have ev0 : event load s = atOffset e a 0 := by
    change Event.mk s.pc s.sp [⟨false, s.readReg64 (r 0) + (0 : BitVec 64), 8⟩] none = _
    rw [hp0, hin]
    have hz : addr a.epoch + (0 : BitVec 64) = addr a.epoch := by bv_omega
    rw [hz]
    rfl
  have pr1 := advance (a := a) ha.1 (i := ⟨0, by decide⟩) (initial e)
    hi.loaded hp0 hi.running rfl rfl st0 ev0
  have pr2 := advance (a := a) ha.1 (i := ⟨1, by decide⟩) pr1 hi.loaded hp1 hi.running
    rfl rfl st1 (by change Event.mk s1.pc s.sp [] none = _; rw [hp1]; rfl)
  have pr3 := advance (a := a) ha.1 (i := ⟨2, by decide⟩) pr2 hi.loaded hp2 hi.running
    rfl rfl st2 (by change Event.mk s2.pc s.sp [] none = _; rw [hp2]; rfl)
  have prStore : Prefix e atStore ((prefixOffsets m a).map (atOffset e a)) := by
    by_cases h : high m a = 0#64
    · have st3 : e.prog.evalInst fits s3 = atStore := by
        dsimp only [atStore]
        rw [branchStep, hhi, ite_eq_left (show high m a = (0 : BitVec 64) from h), ite_eq_left h]
      have pr4 := advance (a := a) ha.1 (i := ⟨3, by decide⟩) pr3 hi.loaded hp3 hi.running
        rfl rfl st3 (by change Event.mk s3.pc s.sp [] none = _; rw [hp3]; rfl)
      rw [prefixOffsets, ite_eq_left h]
      exact pr4
    · have st3 : e.prog.evalInst fits s3 = s3.advancePC := by rw [branchStep, hhi, ite_eq_right (show high m a ≠ (0 : BitVec 64) from h)]
      have st4 : e.prog.evalInst setMax s3.advancePC = atStore := by
        dsimp only [atStore]
        rw [maxStep, ite_eq_right h]
      have pr4 := advance (a := a) ha.1 (i := ⟨3, by decide⟩) pr3 hi.loaded hp3 hi.running
        rfl rfl st3 (by change Event.mk s3.pc s.sp [] none = _; rw [hp3]; rfl)
      have pr5 := advance (a := a) ha.1 (i := ⟨4, by decide⟩) pr4 hi.loaded hp4 hi.running
        rfl rfl st4 (by change Event.mk s3.advancePC.pc s.sp [] none = _; rw [hp4]; rfl)
      rw [prefixOffsets, ite_eq_right h]
      exact pr5
  let newMem := s.mem.write64 (addr a.out) (outputWord m a)
  let s5 := (atStore.setMem newMem).advancePC
  let s6 := (put s5 0 0).advancePC
  let final := s6.setPC (s.readReg64 (r 30))
  have hptr : atStore.readReg64 (r 1) = addr a.out :=
    (keepReg 1 (by decide) (by decide)).trans hout
  have st5 : e.prog.evalInst store atStore = s5 := by
    rw [storeStep _ _ _ _ hptr hStoreWord (by rw [storeMem]; exact hwrite), storeMem]
  have frame (q) (h : ¬writable m a q) : newMem.read8 q = s.mem.read8 q :=
    read8_write64_outside _ _ he.outFits _ q h
  have code1 := keepCode e m a ha (outputWord m a) frame
  have hp5 : s5.pc = e.base + addr 24 := pcNext hs 4
  have hp6 : s6.pc = e.base + addr 28 := pcNext hp5 4
  have pr5 := advance (a := a) ha.1 (i := ⟨5, by decide⟩) prStore
    (storeMem.symm ▸ hi.loaded) hs (storeStatus.trans hi.running) rfl rfl st5
    (by change Event.mk atStore.pc atStore.sp [⟨true, atStore.readReg64 (r 1) + (0 : BitVec 64), 8⟩] none = _
        rw [hs, storeSP, hptr]
        have hz : addr a.out + (0 : BitVec 64) = addr a.out := by bv_omega
        rw [hz]
        rfl)
  have pr6 := advance (a := a) ha.1 (i := ⟨6, by decide⟩) pr5 code1 hp5
    (storeStatus.trans hi.running) rfl rfl (lantern_db_size.moveStep _ _ _ _)
    (by change Event.mk s5.pc atStore.sp [] none = _; rw [hp5, storeSP]; rfl)
  have hret : e.prog.evalInst retInst s6 = final := by
    rw [lantern_db_size.retStep]
    have h : s6.readReg64 (r 30) = s.readReg64 (r 30) :=
      (writeReg64_readReg64_diff _ _ _ _ (by decide : (30#5) ≠ 0#5)).trans
        (keepReg 30 (by decide) (by decide))
    rw [h]
  have evRet : event retInst s6 = atOffset e a 28 := by
    change Event.mk s6.pc atStore.sp [] none = _
    rw [hp6, storeSP]
    rfl
  have all := finish ha.1 pr6 code1 hp6 (storeStatus.trans hi.running) hret evRet
  have eventsEq : (prefixOffsets m a).map (atOffset e a) ++
      [atOffset e a 20] ++ [atOffset e a 24] ++ [atOffset e a 28] = events e m a := by
    simp only [events, offsets, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rfl
  have all' : DWalk e.prog e.mkEvent 0 e.state final (events e m a) := eventsEq ▸ all
  have wrote : u64At final.mem.read8 a.out = slot m a :=
    (readLE_write64 _ _ _ he.outFits).trans (outputWord_correct m a)
  have hz : final.readReg64 (r 0) = 0 := writeReg64_readReg64_same _ _ (by decide) _
  refine ⟨⟨s6, final, all', storeSP, rfl, ?_, fun q h => (frame q h).trans (hi.memory q),
    ⟨⟨rfl, storeSP, ?_, ?_⟩, storeFP⟩⟩⟩
  · exact ⟨by rw [hz]; rfl, ⟨(outputWord_correct m a) ▸ (outputWord m a).isLt, wrote⟩⟩
  · intro k hlo hhi'
    have nk (j : Nat) (hj : j ≤ 3) : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
      intro heq
      have h := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at h
      omega
    exact (writeReg64_readReg64_diff _ _ _ _ (nk 0 (by decide))).trans
      (keepReg k (nk 2 (by decide)) (nk 3 (by decide)))
  · exact (writeReg64_readReg64_diff _ _ _ _ (by decide : (18#5) ≠ 0#5)).trans
      (keepReg 18 (by decide) (by decide))

end Lantern.Proofs.ARM64.lantern_finalized_slot

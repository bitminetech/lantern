import LanternProofs.ARM64.lantern_api_builder_status.Execution

namespace Lantern.Proofs.ARM64.lantern_api_builder_status

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

def atOffset (e : Env) (a : Args) (off : Nat) : Event :=
  ⟨e.base + addr off, e.state.sp,
    match off with
    | 0 => [⟨false, addr (a.builder + withdrawableOffset), 8⟩]
    | 4 => [⟨false, addr (a.builder + depositOffset), 8⟩]
    | 8 => [⟨false, addr a.epoch, 8⟩]
    | 32 => [⟨true, addr a.out, 8⟩]
    | _ => [], none⟩

def events (e : Env) (a : Args) : List Event :=
  (List.range 11).map fun i => atOffset e a (4 * i)

private structure Prefix (e : Env) (s : State) (evs : List Event) : Prop where
  walk : ∀ {f tail}, DWalk e.prog e.mkEvent 0 s f tail → DWalk e.prog e.mkEvent 0 e.state f (evs ++ tail)

private theorem advance {e : Env} (hm : Match e)
    {s t : State} {prior : List Event} {i : Fin 11}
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

private theorem dataRead {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {base len off : Nat} (fits : Fits base len)
    (within : off + 8 ≤ len) (allow : ∀ p, Within base len p → readable m a p) :
    e.state.mem.canRead (addr (base + off)) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  exact ha.2.readPerm _ (allow _ (addr_within_sub fits within hj))

private theorem outPermission {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) : e.state.mem.canWrite (addr a.out) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  apply (ha.2.writePerm _ ?_).2
  change Within a.out wordBytes (addr a.out + addr j)
  simpa only [Nat.add_zero] using
    (addr_within_sub (off := 0) he.outFits (by decide : 0 + 8 ≤ wordBytes) hj)

private theorem addr_exact {x : Nat} (h : x < 2 ^ 64) : (addr x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem imagePreserved {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (v : BitVec 64) :
    e.prog.CodeLoaded (e.state.mem.write64 (addr a.out) v) := by
  have old := ha.2.loaded
  unfold Program.CodeLoaded at old ⊢
  obtain ⟨hal, hfit, hbytes⟩ := old
  refine ⟨hal, hfit, fun j hj => ?_⟩
  let p := e.prog.base + addr j
  have hlen : e.prog.code.length = 44 := by
    rw [ha.1.program]; rfl
  have hb : e.prog.base = e.base := by rw [ha.1.program]; rfl
  have hbounds : e.base.toNat + 44 ≤ 2 ^ 64 := by simpa only [ha.1.size] using ha.2.placed
  have hj' : j < 44 := by rwa [hlen] at hj
  have hpc : p.toNat = e.base.toNat + j := by
    change (e.prog.base + addr j).toNat = _
    rw [hb, BitVec.toNat_add, addr_exact (by omega), Nat.mod_eq_of_lt (by omega)]
  have hi : image e p := by unfold image Within; rw [hpc, ha.1.size]; omega
  have outside : ¬Within a.out 8 p := fun hw => ha.2.dataApart p hw hi
  obtain ⟨rd, perm, lazy⟩ := hbytes j hj
  exact ⟨(read8_write64_outside e.state.mem a.out he.outFits v p outside).trans rd,
    (perm_write64 e.state.mem (addr a.out) p v).trans perm,
    isLazyFree_write64_false e.state.mem (addr a.out) p v lazy⟩

private theorem wordValue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (p : Nat) :
    e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, addr_exact (SaturatingSub.u64At_lt m p)]

private theorem outputWord (m : Lantern.Reference.Memory) (a : Args) :
    (if addr (u64At m (a.builder + withdrawableOffset)) = 18446744073709551615#64 then
      if u64At m (a.builder + depositOffset) < u64At m a.epoch then 1 else 0
     else 2) = addr (output m a) := by
  have hw : addr (u64At m (a.builder + withdrawableOffset)) = 18446744073709551615#64 ↔
      u64At m (a.builder + withdrawableOffset) = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_eq, addr_exact (SaturatingSub.u64At_lt m _)]
    rfl
  rw [output_eq_words]
  by_cases ht : u64At m (a.builder + withdrawableOffset) = 2 ^ 64 - 1 <;>
    by_cases hd : u64At m (a.builder + depositOffset) < u64At m a.epoch <;>
    simp [hw, ht, hd]

private theorem regNe {k j : Nat} (low : 18 ≤ k) (high : k ≤ 30) (hj : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro h
  have eq := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 5),
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 5)] at eq
  omega

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  beforeReturn : State
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e a)
  stackBeforeReturn : beforeReturn.sp = e.state.sp
  linkBeforeReturn : beforeReturn.readReg64 (r 30) = ret e
  after : final.mem = e.state.mem.write64 (addr a.out) (addr (output m a))
  status : final.readReg64 (r 0) = 0
  abi : machine.returned e final

private structure Phase3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) : Prop where
  previous : Prefix e s [atOffset e a 0, atOffset e a 4, atOffset e a 8]
  pc : s.pc = e.base + addr 12
  mem : s.mem = e.state.mem
  sp : s.sp = e.state.sp
  live : s.status = .Running
  float : floatingState s = floatingState e.state
  saved : ∀ k, 18 ≤ k → k ≤ 30 → s.readReg64 (r k) = e.state.readReg64 (r k)
  builder : s.readReg64 (r 0) = e.state.readReg64 (r 0)
  epoch : s.readReg64 (r 1) = e.state.readReg64 (r 1)
  out : s.readReg64 (r 2) = e.state.readReg64 (r 2)
  r9 : s.readReg64 (r 9) = addr (u64At m (a.builder + withdrawableOffset))
  r10 : s.readReg64 (r 10) = addr (u64At m (a.builder + depositOffset))
  r11 : s.readReg64 (r 11) = addr (u64At m a.epoch)

private structure Phase8 (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) : Prop where
  previous : Prefix e s [atOffset e a 0, atOffset e a 4, atOffset e a 8, atOffset e a 12, atOffset e a 16, atOffset e a 20, atOffset e a 24, atOffset e a 28]
  pc : s.pc = e.base + addr 32
  mem : s.mem = e.state.mem
  sp : s.sp = e.state.sp
  live : s.status = .Running
  float : floatingState s = floatingState e.state
  saved : ∀ k, 18 ≤ k → k ≤ 30 → s.readReg64 (r k) = e.state.readReg64 (r k)
  builder : s.readReg64 (r 0) = e.state.readReg64 (r 0)
  epoch : s.readReg64 (r 1) = e.state.readReg64 (r 1)
  out : s.readReg64 (r 2) = e.state.readReg64 (r 2)
  r10 : s.readReg64 (r 10) = addr (output m a)

private theorem loadPhase (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    ∃ s : State, Phase3 e m a s := by
  have hbuilder : e.state.readReg64 (r 0) = addr a.builder := ha.2.argRegs 0 (by simp [argsList])
  have hepoch : e.state.readReg64 (r 1) = addr a.epoch := ha.2.argRegs 1 (by simp [argsList])
  have hout : e.state.readReg64 (r 2) = addr a.out := ha.2.argRegs 2 (by simp [argsList])
  have start : e.state.pc = e.base + addr 0 := ha.1.offset ▸ ha.2.pc
  let w := addr (u64At m (a.builder + withdrawableOffset))
  let d := addr (u64At m (a.builder + depositOffset))
  let f := addr (u64At m a.epoch)
  have addrW : e.state.readReg64 (r 0) + 88 = addr (a.builder + withdrawableOffset) := by
    rw [hbuilder]; exact (BitVec.ofNat_add a.builder _).symm
  have addrD : e.state.readReg64 (r 0) + 80 = addr (a.builder + depositOffset) := by
    rw [hbuilder]; exact (BitVec.ofNat_add a.builder _).symm
  have addrE : e.state.readReg64 (r 1) + 0 = addr a.epoch := by rw [show (0 : BitVec 64) = 0#64 by rfl, BitVec.add_zero, hepoch]
  let liveWord : BitVec 64 :=
    if u64At m (a.builder + depositOffset) < u64At m a.epoch then 1 else 0
  let s0 := e.state
  have prior0 : Prefix e s0 [] := ⟨fun h => h⟩
  have pc0 : s0.pc = e.base + addr 0 := start
  have s0SP : s0.sp = e.state.sp := rfl
  have s0Mem : s0.mem = e.state.mem := rfl
  have s0Live : s0.status = .Running := ha.2.running
  have s0Saved : ∀ k, 18 ≤ k → k ≤ 30 → s0.readReg64 (r k) = e.state.readReg64 (r k) :=
    fun _ _ _ => rfl
  have s0Float : floatingState s0 = floatingState e.state := rfl
  have s0Builder : s0.readReg64 (r 0) = e.state.readReg64 (r 0) := rfl
  have s0Epoch : s0.readReg64 (r 1) = e.state.readReg64 (r 1) := rfl
  have s0Out : s0.readReg64 (r 2) = e.state.readReg64 (r 2) := rfl
  have present := ha.2.loaded
  have changed := imagePreserved he ha (addr (output m a))

  let s1 := (put s0 9 w).advancePC
  have permW : s0.mem.canRead (s0.readReg64 (r 0) + 88) 8 = true := by
    rw [s0Mem, s0Builder, addrW]
    exact dataRead ha he.builderFits (by decide) (fun _ h => Or.inl h)
  have step0 : e.prog.evalInst instrs[0]! s0 = s1 := by
    rw [show instrs[0]! = withdraw from rfl, loadStep _ _ 9 0 88 permW, s0Mem, s0Builder, addrW, wordValue e m a ha]
  have ev0 : event instrs[0]! s0 = atOffset e a 0 := by
    change Event.mk s0.pc s0.sp [⟨false, s0.readReg64 (r 0) + 88, 8⟩] none = _
    rw [pc0, s0SP, s0Builder, addrW]
    rfl
  have loaded0 : e.prog.CodeLoaded s0.mem := s0Mem.symm ▸ present
  have prior1 := advance (a := a) ha.1 (i := ⟨0, by decide⟩) prior0
    loaded0 pc0 s0Live rfl rfl step0 ev0
  have pc1 : s1.pc = e.base + addr 4 := by
    change s0.pc + 4#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have s1Mem : s1.mem = e.state.mem := s0Mem
  have s1SP : s1.sp = e.state.sp := s0SP
  have s1Live : s1.status = .Running := s0Live
  have s1Float : floatingState s1 = floatingState e.state := s0Float
  have s1Saved : ∀ k, 18 ≤ k → k ≤ 30 → s1.readReg64 (r k) = e.state.readReg64 (r k) := by
    intro k low high
    change (put s0 9 (w)).readReg64 (r k) = _
    exact (writeReg64_readReg64_diff s0 (BitVec.ofNat 5 9) (BitVec.ofNat 5 k) _
      (regNe low high (by decide : 9 < 18))).trans (s0Saved k low high)
  have s1Builder : s1.readReg64 (r 0) = e.state.readReg64 (r 0) := s0Builder
  have s1Epoch : s1.readReg64 (r 1) = e.state.readReg64 (r 1) := s0Epoch
  have s1Out : s1.readReg64 (r 2) = e.state.readReg64 (r 2) := s0Out
  have s1R9 : s1.readReg64 (r 9) = w := by
    change (put s0 9 (w)).readReg64 (r 9) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  clear_value s1

  let s2 := (put s1 10 d).advancePC
  have permD : s1.mem.canRead (s1.readReg64 (r 0) + 80) 8 = true := by
    rw [s1Mem, s1Builder, addrD]
    exact dataRead ha he.builderFits (by decide) (fun _ h => Or.inl h)
  have step1 : e.prog.evalInst instrs[1]! s1 = s2 := by
    rw [show instrs[1]! = deposit from rfl, loadStep _ _ 10 0 80 permD, s1Mem, s1Builder, addrD, wordValue e m a ha]
  have ev1 : event instrs[1]! s1 = atOffset e a 4 := by
    change Event.mk s1.pc s1.sp [⟨false, s1.readReg64 (r 0) + 80, 8⟩] none = _
    rw [pc1, s1SP, s1Builder, addrD]
    rfl
  have loaded1 : e.prog.CodeLoaded s1.mem := s1Mem.symm ▸ present
  have prior2 := advance (a := a) ha.1 (i := ⟨1, by decide⟩) prior1
    loaded1 pc1 s1Live rfl rfl step1 ev1
  have pc2 : s2.pc = e.base + addr 8 := by
    change s1.pc + 4#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have s2Mem : s2.mem = e.state.mem := s1Mem
  have s2SP : s2.sp = e.state.sp := s1SP
  have s2Live : s2.status = .Running := s1Live
  have s2Float : floatingState s2 = floatingState e.state := s1Float
  have s2Saved : ∀ k, 18 ≤ k → k ≤ 30 → s2.readReg64 (r k) = e.state.readReg64 (r k) := by
    intro k low high
    change (put s1 10 (d)).readReg64 (r k) = _
    exact (writeReg64_readReg64_diff s1 (BitVec.ofNat 5 10) (BitVec.ofNat 5 k) _
      (regNe low high (by decide : 10 < 18))).trans (s1Saved k low high)
  have s2Builder : s2.readReg64 (r 0) = e.state.readReg64 (r 0) := s1Builder
  have s2Epoch : s2.readReg64 (r 1) = e.state.readReg64 (r 1) := s1Epoch
  have s2Out : s2.readReg64 (r 2) = e.state.readReg64 (r 2) := s1Out
  have s2R9 : s2.readReg64 (r 9) = w := s1R9
  have s2R10 : s2.readReg64 (r 10) = d := by
    change (put s1 10 (d)).readReg64 (r 10) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  clear_value s2

  let s3 := (put s2 11 f).advancePC
  have permE : s2.mem.canRead (s2.readReg64 (r 1) + 0) 8 = true := by
    rw [s2Mem, s2Epoch, addrE]
    simpa only [Nat.add_zero] using
      (dataRead ha he.epochFits (off := 0) (by decide) (fun _ h => Or.inr h))
  have step2 : e.prog.evalInst instrs[2]! s2 = s3 := by
    rw [show instrs[2]! = finalized from rfl, loadStep _ _ 11 1 0 permE, s2Mem, s2Epoch, addrE, wordValue e m a ha]
  have ev2 : event instrs[2]! s2 = atOffset e a 8 := by
    change Event.mk s2.pc s2.sp [⟨false, s2.readReg64 (r 1) + 0, 8⟩] none = _
    rw [pc2, s2SP, s2Epoch, addrE]
    rfl
  have loaded2 : e.prog.CodeLoaded s2.mem := s2Mem.symm ▸ present
  have prior3 := advance (a := a) ha.1 (i := ⟨2, by decide⟩) prior2
    loaded2 pc2 s2Live rfl rfl step2 ev2
  have pc3 : s3.pc = e.base + addr 12 := by
    change s2.pc + 4#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have s3Mem : s3.mem = e.state.mem := s2Mem
  have s3SP : s3.sp = e.state.sp := s2SP
  have s3Live : s3.status = .Running := s2Live
  have s3Float : floatingState s3 = floatingState e.state := s2Float
  have s3Saved : ∀ k, 18 ≤ k → k ≤ 30 → s3.readReg64 (r k) = e.state.readReg64 (r k) := by
    intro k low high
    change (put s2 11 (f)).readReg64 (r k) = _
    exact (writeReg64_readReg64_diff s2 (BitVec.ofNat 5 11) (BitVec.ofNat 5 k) _
      (regNe low high (by decide : 11 < 18))).trans (s2Saved k low high)
  have s3Builder : s3.readReg64 (r 0) = e.state.readReg64 (r 0) := s2Builder
  have s3Epoch : s3.readReg64 (r 1) = e.state.readReg64 (r 1) := s2Epoch
  have s3Out : s3.readReg64 (r 2) = e.state.readReg64 (r 2) := s2Out
  have s3R9 : s3.readReg64 (r 9) = w := s2R9
  have s3R10 : s3.readReg64 (r 10) = d := s2R10
  have s3R11 : s3.readReg64 (r 11) = f := by
    change (put s2 11 (f)).readReg64 (r 11) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  exact ⟨s3, prior3, pc3, s3Mem, s3SP, s3Live, s3Float, s3Saved, s3Builder, s3Epoch, s3Out, s3R9, s3R10, s3R11⟩

private theorem classifyPhase (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) (ha : admitted e m a) (s3 : State) (h3 : Phase3 e m a s3) :
    ∃ s : State, Phase8 e m a s := by
  have present := ha.2.loaded
  let w := addr (u64At m (a.builder + withdrawableOffset))
  let d := addr (u64At m (a.builder + depositOffset))
  let f := addr (u64At m a.epoch)
  let liveWord : BitVec 64 :=
    if u64At m (a.builder + depositOffset) < u64At m a.epoch then 1 else 0
  have prior3 := h3.previous
  have pc3 := h3.pc
  have s3Mem := h3.mem
  have s3SP := h3.sp
  have s3Live := h3.live
  have s3Float := h3.float
  have s3Saved := h3.saved
  have s3Builder := h3.builder
  have s3Epoch := h3.epoch
  have s3Out := h3.out
  have s3R9 := h3.r9
  have s3R10 := h3.r10
  have s3R11 := h3.r11

  let s4 := (s3.setPState (AddWithCarry64 d (~~~f) true).2).advancePC
  have step3 : e.prog.evalInst instrs[3]! s3 = s4 := by
    rw [show instrs[3]! = compareEpoch from rfl, compareEpochStep, s3R10, s3R11]
  have ev3 : event instrs[3]! s3 = atOffset e a 12 := by
    change Event.mk s3.pc s3.sp [] none = _
    rw [pc3, s3SP]
    rfl
  have loaded3 : e.prog.CodeLoaded s3.mem := s3Mem.symm ▸ present
  have prior4 := advance (a := a) ha.1 (i := ⟨3, by decide⟩) prior3
    loaded3 pc3 s3Live rfl rfl step3 ev3
  have pc4 : s4.pc = e.base + addr 16 := by
    change s3.pc + 4#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have s4Mem : s4.mem = e.state.mem := s3Mem
  have s4SP : s4.sp = e.state.sp := s3SP
  have s4Live : s4.status = .Running := s3Live
  have s4Float : floatingState s4 = floatingState e.state := s3Float
  have s4Saved : ∀ k, 18 ≤ k → k ≤ 30 → s4.readReg64 (r k) = e.state.readReg64 (r k) := s3Saved
  have s4Builder : s4.readReg64 (r 0) = e.state.readReg64 (r 0) := s3Builder
  have s4Epoch : s4.readReg64 (r 1) = e.state.readReg64 (r 1) := s3Epoch
  have s4Out : s4.readReg64 (r 2) = e.state.readReg64 (r 2) := s3Out
  have s4R9 : s4.readReg64 (r 9) = w := s3R9
  have s4Carry : ConditionHolds .CS s4.pstate =
      decide (u64At m a.epoch ≤ u64At m (a.builder + depositOffset)) := by
    change ConditionHolds .CS (AddWithCarry64 d (~~~f) true).2 = _
    rw [activeFlag, addr_exact (SaturatingSub.u64At_lt m _),
      addr_exact (SaturatingSub.u64At_lt m _)]
  clear_value s4

  let s5 := (put s4 10 liveWord).advancePC
  have step4 : e.prog.evalInst instrs[4]! s4 = s5 := by
    rw [show instrs[4]! = markActive from rfl, activeStep, s4Carry]
    have hh : (if decide (u64At m a.epoch ≤ u64At m (a.builder + depositOffset)) then 0 else 1) = liveWord := by
      by_cases hd : u64At m (a.builder + depositOffset) < u64At m a.epoch
      · simp [liveWord, hd, Nat.not_le.mpr hd]
      · simp [liveWord, hd, Nat.le_of_not_gt hd]
    rw [hh]
  have ev4 : event instrs[4]! s4 = atOffset e a 16 := by
    change Event.mk s4.pc s4.sp [] none = _
    rw [pc4, s4SP]
    rfl
  have loaded4 : e.prog.CodeLoaded s4.mem := s4Mem.symm ▸ present
  have prior5 := advance (a := a) ha.1 (i := ⟨4, by decide⟩) prior4
    loaded4 pc4 s4Live rfl rfl step4 ev4
  have pc5 : s5.pc = e.base + addr 20 := by
    change s4.pc + 4#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have s5Mem : s5.mem = e.state.mem := s4Mem
  have s5SP : s5.sp = e.state.sp := s4SP
  have s5Live : s5.status = .Running := s4Live
  have s5Float : floatingState s5 = floatingState e.state := s4Float
  have s5Saved : ∀ k, 18 ≤ k → k ≤ 30 → s5.readReg64 (r k) = e.state.readReg64 (r k) := by
    intro k low high
    change (put s4 10 (liveWord)).readReg64 (r k) = _
    exact (writeReg64_readReg64_diff s4 (BitVec.ofNat 5 10) (BitVec.ofNat 5 k) _
      (regNe low high (by decide : 10 < 18))).trans (s4Saved k low high)
  have s5Builder : s5.readReg64 (r 0) = e.state.readReg64 (r 0) := s4Builder
  have s5Epoch : s5.readReg64 (r 1) = e.state.readReg64 (r 1) := s4Epoch
  have s5Out : s5.readReg64 (r 2) = e.state.readReg64 (r 2) := s4Out
  have s5R9 : s5.readReg64 (r 9) = w := s4R9
  have s5R10 : s5.readReg64 (r 10) = liveWord := by
    change (put s4 10 (liveWord)).readReg64 (r 10) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  clear_value s5

  let s6 := (put s5 11 2).advancePC
  have step5 : e.prog.evalInst instrs[5]! s5 = s6 := by
    exact moveStep _ _ 11 2
  have ev5 : event instrs[5]! s5 = atOffset e a 20 := by
    change Event.mk s5.pc s5.sp [] none = _
    rw [pc5, s5SP]
    rfl
  have loaded5 : e.prog.CodeLoaded s5.mem := s5Mem.symm ▸ present
  have prior6 := advance (a := a) ha.1 (i := ⟨5, by decide⟩) prior5
    loaded5 pc5 s5Live rfl rfl step5 ev5
  have pc6 : s6.pc = e.base + addr 24 := by
    change s5.pc + 4#64 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have s6Mem : s6.mem = e.state.mem := s5Mem
  have s6SP : s6.sp = e.state.sp := s5SP
  have s6Live : s6.status = .Running := s5Live
  have s6Float : floatingState s6 = floatingState e.state := s5Float
  have s6Saved : ∀ k, 18 ≤ k → k ≤ 30 → s6.readReg64 (r k) = e.state.readReg64 (r k) := by
    intro k low high
    change (put s5 11 (2)).readReg64 (r k) = _
    exact (writeReg64_readReg64_diff s5 (BitVec.ofNat 5 11) (BitVec.ofNat 5 k) _
      (regNe low high (by decide : 11 < 18))).trans (s5Saved k low high)
  have s6Builder : s6.readReg64 (r 0) = e.state.readReg64 (r 0) := s5Builder
  have s6Epoch : s6.readReg64 (r 1) = e.state.readReg64 (r 1) := s5Epoch
  have s6Out : s6.readReg64 (r 2) = e.state.readReg64 (r 2) := s5Out
  have s6R9 : s6.readReg64 (r 9) = w := s5R9
  have s6R10 : s6.readReg64 (r 10) = liveWord := s5R10
  have s6R11 : s6.readReg64 (r 11) = 2 := by
    change (put s5 11 (2)).readReg64 (r 11) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  clear_value s6

  let s7 := (s6.setPState (AddWithCarry64 w 1 false).2).advancePC
  have step6 : e.prog.evalInst instrs[6]! s6 = s7 := by
    rw [show instrs[6]! = compareExit from rfl, compareExitStep, s6R9]
  have ev6 : event instrs[6]! s6 = atOffset e a 24 := by
    change Event.mk s6.pc s6.sp [] none = _
    rw [pc6, s6SP]
    rfl
  have loaded6 : e.prog.CodeLoaded s6.mem := s6Mem.symm ▸ present
  have prior7 := advance (a := a) ha.1 (i := ⟨6, by decide⟩) prior6
    loaded6 pc6 s6Live rfl rfl step6 ev6
  have pc7 : s7.pc = e.base + addr 28 := by
    change s6.pc + 4#64 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have s7Mem : s7.mem = e.state.mem := s6Mem
  have s7SP : s7.sp = e.state.sp := s6SP
  have s7Live : s7.status = .Running := s6Live
  have s7Float : floatingState s7 = floatingState e.state := s6Float
  have s7Saved : ∀ k, 18 ≤ k → k ≤ 30 → s7.readReg64 (r k) = e.state.readReg64 (r k) := s6Saved
  have s7Builder : s7.readReg64 (r 0) = e.state.readReg64 (r 0) := s6Builder
  have s7Epoch : s7.readReg64 (r 1) = e.state.readReg64 (r 1) := s6Epoch
  have s7Out : s7.readReg64 (r 2) = e.state.readReg64 (r 2) := s6Out
  have s7R10 : s7.readReg64 (r 10) = liveWord := s6R10
  have s7R11 : s7.readReg64 (r 11) = 2 := s6R11
  have s7Exit : ConditionHolds .EQ s7.pstate = decide (w = (-1 : BitVec 64)) := exitFlag _
  clear_value s7

  let s8 := (put s7 10 (addr (output m a))).advancePC
  have step7 : e.prog.evalInst instrs[7]! s7 = s8 := by
    rw [show instrs[7]! = chooseStatus from rfl, chooseStep, s7Exit, s7R10, s7R11]
    have hh := outputWord m a
    change (if w = 18446744073709551615#64 then liveWord else 2) = addr (output m a) at hh
    have equiv : (if decide (w = (-1 : BitVec 64)) then liveWord else 2) = addr (output m a) := by
      simpa only [decide_eq_true_eq, show (-1 : BitVec 64) = 18446744073709551615#64 by decide] using hh
    rw [equiv]
  have ev7 : event instrs[7]! s7 = atOffset e a 28 := by
    change Event.mk s7.pc s7.sp [] none = _
    rw [pc7, s7SP]
    rfl
  have loaded7 : e.prog.CodeLoaded s7.mem := s7Mem.symm ▸ present
  have prior8 := advance (a := a) ha.1 (i := ⟨7, by decide⟩) prior7
    loaded7 pc7 s7Live rfl rfl step7 ev7
  have pc8 : s8.pc = e.base + addr 32 := by
    change s7.pc + 4#64 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have s8Mem : s8.mem = e.state.mem := s7Mem
  have s8SP : s8.sp = e.state.sp := s7SP
  have s8Live : s8.status = .Running := s7Live
  have s8Float : floatingState s8 = floatingState e.state := s7Float
  have s8Saved : ∀ k, 18 ≤ k → k ≤ 30 → s8.readReg64 (r k) = e.state.readReg64 (r k) := by
    intro k low high
    change (put s7 10 (addr (output m a))).readReg64 (r k) = _
    exact (writeReg64_readReg64_diff s7 (BitVec.ofNat 5 10) (BitVec.ofNat 5 k) _
      (regNe low high (by decide : 10 < 18))).trans (s7Saved k low high)
  have s8Builder : s8.readReg64 (r 0) = e.state.readReg64 (r 0) := s7Builder
  have s8Epoch : s8.readReg64 (r 1) = e.state.readReg64 (r 1) := s7Epoch
  have s8Out : s8.readReg64 (r 2) = e.state.readReg64 (r 2) := s7Out
  have s8R10 : s8.readReg64 (r 10) = addr (output m a) := by
    change (put s7 10 (addr (output m a))).readReg64 (r 10) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  exact ⟨s8, prior8, pc8, s8Mem, s8SP, s8Live, s8Float, s8Saved, s8Builder, s8Epoch, s8Out, s8R10⟩

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨s3, h3⟩ := loadPhase e m a he ha
  obtain ⟨s8, h8⟩ := classifyPhase e m a he ha s3 h3
  have present := ha.2.loaded
  have changed := imagePreserved he ha (addr (output m a))
  have hout : e.state.readReg64 (r 2) = addr a.out := ha.2.argRegs 2 (by simp [argsList])
  have prior8 := h8.previous
  have pc8 := h8.pc
  have s8Mem := h8.mem
  have s8SP := h8.sp
  have s8Live := h8.live
  have s8Float := h8.float
  have s8Saved := h8.saved
  have s8Builder := h8.builder
  have s8Epoch := h8.epoch
  have s8Out := h8.out
  have s8R10 := h8.r10

  let s9 := (s8.setMem (e.state.mem.write64 (addr a.out) (addr (output m a)))).advancePC
  have permOut : s8.mem.canWrite (s8.readReg64 (r 2)) 8 = true := by
    rw [s8Mem, s8Out, hout]
    exact outPermission he ha
  have step8 : e.prog.evalInst instrs[8]! s8 = s9 := by
    rw [show instrs[8]! = publish from rfl, publishStep _ _ permOut, s8Mem, s8Out, hout, s8R10]
  have ev8 : event instrs[8]! s8 = atOffset e a 32 := by
    change Event.mk s8.pc s8.sp [⟨true, s8.readReg64 (r 2) + 0, 8⟩] none = _
    rw [pc8, s8SP, s8Out, show (0 : BitVec 64) = 0#64 by rfl, BitVec.add_zero, hout]
    rfl
  have loaded8 : e.prog.CodeLoaded s8.mem := s8Mem.symm ▸ present
  have prior9 := advance (a := a) ha.1 (i := ⟨8, by decide⟩) prior8
    loaded8 pc8 s8Live rfl rfl step8 ev8
  have pc9 : s9.pc = e.base + addr 36 := by
    change s8.pc + 4#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have s9Mem : s9.mem = e.state.mem.write64 (addr a.out) (addr (output m a)) := rfl
  have s9SP : s9.sp = e.state.sp := s8SP
  have s9Live : s9.status = .Running := s8Live
  have s9Float : floatingState s9 = floatingState e.state := s8Float
  have s9Saved : ∀ k, 18 ≤ k → k ≤ 30 → s9.readReg64 (r k) = e.state.readReg64 (r k) := s8Saved
  have s9Builder : s9.readReg64 (r 0) = e.state.readReg64 (r 0) := s8Builder
  have s9Epoch : s9.readReg64 (r 1) = e.state.readReg64 (r 1) := s8Epoch
  have s9Out : s9.readReg64 (r 2) = e.state.readReg64 (r 2) := s8Out
  clear_value s9

  let s10 := (put s9 0 0).advancePC
  have step9 : e.prog.evalInst instrs[9]! s9 = s10 := by
    exact moveStep _ _ 0 0
  have ev9 : event instrs[9]! s9 = atOffset e a 36 := by
    change Event.mk s9.pc s9.sp [] none = _
    rw [pc9, s9SP]
    rfl
  have loaded9 : e.prog.CodeLoaded s9.mem := s9Mem.symm ▸ changed
  have prior10 := advance (a := a) ha.1 (i := ⟨9, by decide⟩) prior9
    loaded9 pc9 s9Live rfl rfl step9 ev9
  have pc10 : s10.pc = e.base + addr 40 := by
    change s9.pc + 4#64 = _
    rw [pc9, BitVec.add_assoc]
    rfl
  have s10Mem : s10.mem = e.state.mem.write64 (addr a.out) (addr (output m a)) := s9Mem
  have s10SP : s10.sp = e.state.sp := s9SP
  have s10Live : s10.status = .Running := s9Live
  have s10Float : floatingState s10 = floatingState e.state := s9Float
  have s10Saved : ∀ k, 18 ≤ k → k ≤ 30 → s10.readReg64 (r k) = e.state.readReg64 (r k) := by
    intro k low high
    change (put s9 0 (0)).readReg64 (r k) = _
    exact (writeReg64_readReg64_diff s9 (BitVec.ofNat 5 0) (BitVec.ofNat 5 k) _
      (regNe low high (by decide : 0 < 18))).trans (s9Saved k low high)
  have s10R0 : s10.readReg64 (r 0) = 0 := by
    change (put s9 0 (0)).readReg64 (r 0) = _
    exact writeReg64_readReg64_same _ _ (by decide) _
  clear_value s10

  let s11 := s10.setPC (ret e)
  have link : s10.readReg64 (r 30) = ret e := s10Saved 30 (by decide) (by decide)
  have step10 : e.prog.evalInst instrs[10]! s10 = s11 := by
    rw [show instrs[10]! = returnInst from rfl, returnStep, link]
  have ev10 : event instrs[10]! s10 = atOffset e a 40 := by
    change Event.mk s10.pc s10.sp [] none = _
    rw [pc10, s10SP]
    rfl
  have loaded10 : e.prog.CodeLoaded s10.mem := s10Mem.symm ▸ changed
  have endFetch := fetch ha.1 loaded10 (i := ⟨10, by decide⟩) pc10
  have endWalk := DWalk.last (mkEv := e.mkEvent) s10Live endFetch
    (show isReturn instrs[10]! = true from rfl)
    (show (e.prog.evalInst instrs[10]! s10).status = .Running from step10.symm ▸ s10Live)
  have eventLast : e.mkEvent instrs[10]! s10 = atOffset e a 40 := ha.1.event ▸ ev10
  rw [step10, eventLast] at endWalk
  have walked : DWalk e.prog e.mkEvent 0 e.state s11 (events e a) := prior10.walk endWalk
  refine ⟨⟨s10, s11, walked, s10SP, link, s10Mem, s10R0, ⟨⟨rfl, s10SP, ?_, ?_⟩, s10Float⟩⟩⟩
  · intro k kl kh
    exact s10Saved k (by omega) (by omega)
  · exact s10Saved 18 (by decide) (by decide)

end Lantern.Proofs.ARM64.lantern_api_builder_status

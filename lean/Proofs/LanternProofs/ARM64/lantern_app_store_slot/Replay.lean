import LanternProofs.ARM64.lantern_app_store_slot.Body

namespace Lantern.Proofs.ARM64.lantern_app_store_slot

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppStoreSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def events (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  bodyTrace e m a ++ [writtenEvent e a, quietEvent e 21, quietEvent e 22]

private theorem outPermission {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) : e.state.mem.canWrite (addr a.out) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  apply (ha.2.writePerm _ ?_).2
  change Within a.out 8 (addr a.out + addr j)
  simpa only [Nat.add_zero] using
    (addr_within_sub (off := 0) he.outFits (by decide : 0 + 8 ≤ 8) hj)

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
  have hlen : e.prog.code.length = 92 := by
    rw [ha.1.program]; rfl
  have hb : e.prog.base = e.base := by rw [ha.1.program]; rfl
  have hbounds : e.base.toNat + 92 ≤ 2 ^ 64 := by simpa only [ha.1.size] using ha.2.placed
  have hj' : j < 92 := by rwa [hlen] at hj
  have hpc : p.toNat = e.base.toNat + j := by
    change (e.prog.base + addr j).toNat = _
    rw [hb, BitVec.toNat_add, addr_exact (by omega), Nat.mod_eq_of_lt (by omega)]
  have hi : image e p := by unfold image Within; rw [hpc, ha.1.size]; omega
  have outside : ¬Within a.out 8 p := fun hw => ha.2.dataApart p hw hi
  obtain ⟨rd, perm, lazy⟩ := hbytes j hj
  exact ⟨(read8_write64_outside e.state.mem a.out he.outFits v p outside).trans rd,
    (perm_write64 e.state.mem (addr a.out) p v).trans perm,
    isLazyFree_write64_false e.state.mem (addr a.out) p v lazy⟩

structure Completed (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  beforeReturn : State
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e m a)
  stackBeforeReturn : beforeReturn.sp = e.state.sp
  linkBeforeReturn : get beforeReturn 30 = ret e
  after : final.mem = e.state.mem.write64 (addr a.out) (addr (slot m a))
  status : get final 0 = 0
  abi : machine.returned e final

theorem execute (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Nonempty (Completed e m a) := by
  obtain ⟨s, pos, value, bodyPath⟩ := executeBody e m a he ha
  have hout : get s 1 = addr a.out := (pos.frame.regs 1 (by decide)).trans (ha.2.argRegs 1 (by simp [argsList]))
  have hperm : s.mem.canWrite (get s 1) 8 = true := by
    rw [hout, pos.frame.memory]
    exact outPermission he ha
  let changed := e.state.mem.write64 (addr a.out) (addr (slot m a))
  let first := (s.setMem changed).advancePC
  have firstPC : first.pc = pcAt e 21 := advancePcAt pos.pc
  have firstSP : first.sp = e.state.sp := pos.frame.stack
  have firstRunning : first.status = .Running := pos.frame.running.trans ha.2.running
  have present : e.prog.CodeLoaded changed := imagePreserved he ha _
  have stepStore : eval e.prog 20 s = first := by
    change e.prog.evalInst publish s = first
    rw [storeStep _ _ hperm, hout, value, pos.frame.memory]
  have access : (event instrs[20]! s).accesses = [⟨true, addr a.out, 8⟩] := by
    change [DataAccess.mk true (get s 1 + 0#64) 8] = _
    rw [hout, BitVec.add_zero]
  have storeEvent : event instrs[20]! s = writtenEvent e a :=
    Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.frame.stack, access, rfl⟩
  have storePath := fragmentStep (i := ⟨20, by decide⟩) ha.1
    (pos.frame.memory.symm ▸ ha.2.loaded) (pos.frame.running.trans ha.2.running)
    pos.pc rfl rfl stepStore storeEvent
  let before := (put first 0 0).advancePC
  have beforePC : before.pc = pcAt e 22 := advancePcAt firstPC
  have beforeSP : before.sp = e.state.sp := firstSP
  have beforeRunning : before.status = .Running := firstRunning
  have status : get before 0 = 0 := getPutSame _ _ _ (by decide)
  have beforeSaved (k : Nat) (lo : 18 ≤ k) (hi : k ≤ 30) :
      get before k = get e.state k := by
    have different : BitVec.ofNat 5 k ≠ (0 : BitVec 5) := by
      intro same
      have hk := congrArg BitVec.toNat same
      change k % 32 = 0 at hk
      rw [Nat.mod_eq_of_lt (by omega)] at hk
      omega
    exact (getPutOther first k 0 0 different).trans (pos.frame.regs k (Or.inr ⟨lo, hi⟩))
  have statusPath := fragmentStep (i := ⟨21, by decide⟩) ha.1 present firstRunning firstPC
    (by rfl) (by rfl) (show eval e.prog 21 first = before from movZStep ..)
    (show event instrs[21]! first = quietEvent e 21 from
      Event.mk.injEq .. |>.mpr ⟨firstPC, firstSP, rfl, rfl⟩)
  have link : get before 30 = ret e := beforeSaved 30 (by decide) (by decide)
  let final := before.setPC (ret e)
  have move : eval e.prog 22 before = final := by
    change e.prog.evalInst retInst before = final
    rw [retStep, link]
  have finalEvent : e.mkEvent instrs[22]! before = quietEvent e 22 := by
    rw [ha.1.event]
    exact Event.mk.injEq .. |>.mpr ⟨beforePC, beforeSP, rfl, rfl⟩
  have endWalk := DWalk.last (mkEv := e.mkEvent) beforeRunning
    (fetch ha.1 present (i := ⟨22, by decide⟩) beforePC)
    (show isReturn instrs[22]! = true from rfl)
    (show (eval e.prog 22 before).status = .Running from move.symm ▸ beforeRunning)
  change DWalk e.prog e.mkEvent 0 before (eval e.prog 22 before) [e.mkEvent instrs[22]! before] at endWalk
  rw [move, finalEvent] at endWalk
  have hpath := bodyPath _ _ (storePath _ _ (statusPath _ _ endWalk))
  refine ⟨⟨before, final, hpath, beforeSP, link, rfl, status,
    ⟨⟨rfl, beforeSP, fun k lo hi => beforeSaved k (by omega) (by omega),
      beforeSaved 18 (by decide) (by decide)⟩, pos.frame.float⟩⟩⟩

end Lantern.Proofs.ARM64.lantern_app_store_slot

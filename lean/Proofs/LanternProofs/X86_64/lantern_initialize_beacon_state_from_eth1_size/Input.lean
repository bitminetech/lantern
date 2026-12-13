import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Term

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 12000000

theorem readCursor {e : Env} {m : Memory} {a : Args} {s : Cpu} {off : Nat}
    (ha : admitted e m a) (h : FrameReady e s) (c : Cursor e a.preset s off)
    {b : Nat} (hb : Fits b 8) (hr : ∀ q, Within b 8 q → readable m a q) :
    c.state.mem.readSize .q (addr b) = addr (u64At m b) := by
  rw [c.mem]
  exact readAdmitted ha h.outside hb hr

abbrev inputMoveRoom : Instr := move64 .rbp (.reg .rsi) 3
abbrev inputMoveOut : Instr := move64 .r12 (.reg .rdx) 3
abbrev inputFixed (p : Preset) : Instr := move64 .r15 (.imm (addr (fixedBytes p))) 7
abbrev inputDeposits : Instr := move64 .rax (deref .rdi) 3
abbrev inputCount : Instr := add64 .rax (deref .rbp) 4

def inputPath (e : Env) (p : Preset) : List (Val × Instr) :=
  [(e.base + 14, inputMoveRoom), (e.base + 17, inputMoveOut), (e.base + 20, inputFixed p),
   (e.base + 27, inputDeposits), (e.base + 30, inputCount), (e.base + 34, carryJump 80)]

def inputObservations (a : Args) : List Observation :=
  [(112,[]), (112,[]), (112,[]), (112,[⟨false,addr a.depositCount,8⟩]),
   (112,[⟨false,addr a.room,8⟩]), (112,[])]

theorem replayInput {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (he : entry m a) (h : FrameReady e s) :
    let x := Counts.fromMemory m a
    ∃ q : Cursor e a.preset s (if 2 ^ 64 ≤ validatorCount x then 116 else 36),
      Traced e s (inputPath e a.preset) q.state (inputObservations a) ∧
      q.state.regs.get .rax = addr (validatorCount x) ∧
      q.state.regs.get .rbp = addr a.room ∧ q.state.regs.get .r12 = addr a.size ∧
      q.state.regs.get .r15 = addr (fixedBytes a.preset) := by
  dsimp only
  let c := Cursor.start ha h
  have hf0 : instrAt a.preset 14 = some inputMoveRoom := by cases a.preset <;> decide
  obtain ⟨r, hr⟩ := retireWriteReg ha.1 c hf0 (by decide) .rbp _ (by decide) (nextStepMove s _ _ h.live)
  have hrs : s.regs.get .rsi = addr a.room :=
    (h.regs _ (by decide)).trans (ha.2.argValues 1 (by change 1 < 3; decide))
  have hrr : r.next.state.regs.get .rbp = addr a.room := by
    rw [hr]
    change (s.regs.set .rbp _).get .rbp = _
    rw [regs_set_same, hrs]
  have hrd : r.next.state.regs.get .rdx = addr a.size := by
    rw [hr]
    change (s.regs.set .rbp _).get .rdx = _
    rw [regs_set_ne _ .rbp .rdx (by decide), h.regs _ (by decide)]
    exact ha.2.argValues 2 (by change 2 < 3; decide)
  have hf1 : instrAt a.preset 17 = some inputMoveOut := by cases a.preset <;> decide
  obtain ⟨o, ho⟩ := retireWriteReg ha.1 r.next hf1 (by decide) .r12 _ (by decide)
    (nextStepMove r.next.state _ _ r.next.live)
  have hor : o.next.state.regs.get .rbp = addr a.room := by
    rw [ho]
    change (r.next.state.regs.set .r12 _).get .rbp = _
    rw [regs_set_ne _ .r12 .rbp (by decide), hrr]
  have hoo : o.next.state.regs.get .r12 = addr a.size := by
    rw [ho]
    change (r.next.state.regs.set .r12 _).get .r12 = _
    rw [regs_set_same, hrd]
  have hoi : o.next.state.regs.get .rdi = addr a.depositCount := by
    rw [ho]
    change (r.next.state.regs.set .r12 _).get .rdi = _
    rw [regs_set_ne _ .r12 .rdi (by decide), hr]
    change (s.regs.set .rbp _).get .rdi = _
    rw [regs_set_ne _ .rbp .rdi (by decide), h.regs _ (by decide)]
    exact ha.2.argValues 0 (by change 0 < 3; decide)
  have hf2 : instrAt a.preset 20 = some (inputFixed a.preset) := by cases a.preset <;> decide
  obtain ⟨fx, hfx⟩ := retireWriteReg ha.1 o.next hf2 (by change 20 + 7 ≤ 136; decide) .r15 _ (by decide)
    (nextStepImm o.next.state _ _ o.next.live)
  have hfa : fx.next.state.regs.get .r15 = addr (fixedBytes a.preset) := by
    rw [hfx]
    change (o.next.state.regs.set .r15 _).get .r15 = _
    exact regs_set_same _ _ _
  have hfr : fx.next.state.regs.get .rbp = addr a.room := by
    rw [hfx]
    change (o.next.state.regs.set .r15 _).get .rbp = _
    rw [regs_set_ne _ .r15 .rbp (by decide), hor]
  have hfo : fx.next.state.regs.get .r12 = addr a.size := by
    rw [hfx]
    change (o.next.state.regs.set .r15 _).get .r12 = _
    rw [regs_set_ne _ .r15 .r12 (by decide), hoo]
  have hfi : fx.next.state.regs.get .rdi = addr a.depositCount := by
    rw [hfx]
    change (o.next.state.regs.set .r15 _).get .rdi = _
    rw [regs_set_ne _ .r15 .rdi (by decide), hoi]
  have hf3 : instrAt a.preset 27 = some inputDeposits := by cases a.preset <;> decide
  have hread : fx.next.state.mem.readSize .q (addr a.depositCount) = addr (u64At m a.depositCount) :=
    readCursor ha h fx.next he.2.1 (fun _ hw => Or.inl hw)
  have hs3 : step inputDeposits fx.next.state =
      next (put fx.next.state .rax (addr (u64At m a.depositCount))) 3 := by
    rw [nextStepRead fx.next.state _ _ _ _ fx.next.live, hfi]
    change next (put fx.next.state .rax (fx.next.state.mem.readSize .q (addr a.depositCount + 0#64))) 3 = _
    rw [BitVec.add_zero, hread]
  obtain ⟨d, hd⟩ := retireWriteReg ha.1 fx.next hf3 (by decide) .rax _ (by decide) hs3
  have hda : d.next.state.regs.get .rax = addr (u64At m a.depositCount) := by
    rw [hd]
    change (fx.next.state.regs.set .rax _).get .rax = _
    exact regs_set_same _ _ _
  have hdr : d.next.state.regs.get .rbp = addr a.room := by
    rw [hd]
    change (fx.next.state.regs.set .rax _).get .rbp = _
    rw [regs_set_ne _ .rax .rbp (by decide), hfr]
  have hdo : d.next.state.regs.get .r12 = addr a.size := by
    rw [hd]
    change (fx.next.state.regs.set .rax _).get .r12 = _
    rw [regs_set_ne _ .rax .r12 (by decide), hfo]
  have hdf : d.next.state.regs.get .r15 = addr (fixedBytes a.preset) := by
    rw [hd]
    change (fx.next.state.regs.set .rax _).get .r15 = _
    rw [regs_set_ne _ .rax .r15 (by decide), hfa]
  have hf4 : instrAt a.preset 30 = some inputCount := by cases a.preset <;> decide
  have hroom := readRoomFits he (off := 0) (by decide)
  simp only [Nat.add_zero] at hroom
  have hread2 := readCursor ha h d.next hroom.1 hroom.2
  have hs4 : step inputCount d.next.state = afterSum d.next.state .rax (addr (u64At m a.room)) 4 := by
    rw [nextStepAddMem d.next.state d.next.live, hdr, hread2]
  obtain ⟨v, hv⟩ := retireSum ha.1 d.next hf4 (by decide) .rax _ (by decide) hs4
  have hvc : v.next.state.flags.cf = decide (2 ^ 64 ≤ validatorCount (Counts.fromMemory m a)) := by
    rw [hv]
    change (Flags.add .q (d.next.state.regs.get .rax) (addr (u64At m a.room)) _).cf = _
    rw [hda, sumCarry (GenesisSize.u64At_lt m a.depositCount) (GenesisSize.u64At_lt m a.room)]
    rfl
  have hf5 : instrAt a.preset 34 = some (carryJump 80) := by cases a.preset <;> decide
  obtain ⟨j, hj⟩ := retireCarry ha.1 v.next hf5 (by decide) _ hvc
  have hidx : (if decide (2 ^ 64 ≤ validatorCount (Counts.fromMemory m a)) = true then 116
      else 34+2) = (if 2 ^ 64 ≤ validatorCount (Counts.fromMemory m a) then 116 else 36) := by
    simp only [decide_eq_true_eq]
  refine ⟨j.next.reindex hidx, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [Cursor.reindex]
  · have hdep : accessOf inputDeposits fx.next.state = [⟨false,addr a.depositCount,8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,hfi]
    have hcnt : accessOf inputCount d.next.state = [⟨false,addr a.room,8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,hdr]
    exact (((((r.traced h rfl).append (o.traced h rfl)).append (fx.traced h rfl)).append
      (d.traced h hdep)).append (v.traced h hcnt)).append (j.traced h rfl)
  · rw [hj, hv]
    change (d.next.state.regs.set .rax _).get .rax = _
    rw [regs_set_same, hda, addrPlus]
    rfl
  · rw [hj, hv]
    change (d.next.state.regs.set .rax _).get .rbp = _
    rw [regs_set_ne _ .rax .rbp (by decide), hdr]
  · rw [hj, hv]
    change (d.next.state.regs.set .rax _).get .r12 = _
    rw [regs_set_ne _ .rax .r12 (by decide), hdo]
  · rw [hj, hv]
    change (d.next.state.regs.set .rax _).get .r15 = _
    rw [regs_set_ne _ .rax .r15 (by decide), hdf]

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

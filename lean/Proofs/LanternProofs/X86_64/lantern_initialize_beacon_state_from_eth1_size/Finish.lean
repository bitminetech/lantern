import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Input

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 10000000

abbrev failure : Instr := move32Imm .rax 4
abbrev doneJump : Instr := ⟨.jmp (.rel 5), 2⟩

def tailPath (e : Env) (success : Bool) : List (Val × Instr) :=
  (if success then
    [(e.base + 108, writeSize), (e.base + 112, clearStatus), (e.base + 114, doneJump)]
   else [(e.base + 116, failure)]) ++ epiloguePath e

def tailObservations (e : Env) (a : Args) (success : Bool) : List Observation :=
  (if success then [(112,[⟨true,addr a.size,8⟩]), (112,[]), (112,[])]
   else [(112,[])]) ++ epilogueObservations e

def finalSizeMem (s : Cpu) (a : Args) (result : Option Nat) : Mem :=
  match result with
  | none => s.mem
  | some n => s.mem.writeSize .q (addr a.size) (addr n)

theorem finishFailure {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (h : FrameReady e s) (c : Cursor e a.preset s 116) :
    ∃ f, Traced e c.state (tailPath e false) f (tailObservations e a false) ∧ machine.returned e f ∧
      f.mem = s.mem ∧ f.regs.get .rax = 4 := by
  have hf : instrAt a.preset 116 = some failure := by cases a.preset <;> decide
  have hs : step failure c.state = next (put c.state .rax 4) 5 := by
    rw [nextStepMove32 c.state .rax 4 c.live]
    rfl
  obtain ⟨r, hr⟩ := retireWriteReg ha.1 c hf (by decide) .rax _ (by decide) hs
  have hnext : EpilogueReady e a.preset r.next.state :=
    ⟨r.next.rsp.trans h.rsp, r.next.pc, r.next.loaded, fun k hk => r.next.mem ▸ h.slots k hk,
      r.next.mem ▸ h.retSlot, r.next.live, r.next.direction.trans h.direction,
      r.next.floating.trans h.fp⟩
  obtain ⟨f, run, hreturn, hmem, hstatus⟩ := restoreFrame ha hnext
  refine ⟨f, (r.traced h rfl).append run, hreturn, hmem.trans r.next.mem, hstatus.trans ?_⟩
  rw [hr]
  change (c.state.regs.set .rax 4).get .rax = 4
  exact regs_set_same _ _ _

theorem loadedAfterWrite {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {mem : Mem} (hl : bytesLoaded (linkedBytes a.preset) e.base mem) (hf : Fits a.size 8) (x : Val) :
    bytesLoaded (linkedBytes a.preset) e.base (mem.writeSize .q (addr a.size) x) := by
  refine ⟨hl.1, fun k => ⟨(hl.2 k).1, ?_⟩⟩
  have hcode : code e (e.base + addr k.val) := by
    unfold code
    rw [show e.base + addr k.val - e.base = addr k.val by bv_omega, ha.1.size]
    have hk : k.val < 136 := by simpa only [imageSize] using k.isLt
    rw [addrToNat (by omega)]
    exact hk
  exact (writeSize_q_unchanged mem a.size x hf _ (fun h => ha.2.dataApart _ h hcode)).trans (hl.2 k).2

theorem returnSlotInStack (e : Env) (hb : e.bound = 112) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [hb, show e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - addr 112) =
    addr (104 + j) by bv_omega, addrToNat (by omega)]
  omega

theorem finishSuccess {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (he : entry m a) (h : FrameReady e s) (c : Cursor e a.preset s 108)
    (n : Nat) (hout : c.state.regs.get .r12 = addr a.size) (hn : c.state.regs.get .r15 = addr n) :
    ∃ f, Traced e c.state (tailPath e true) f (tailObservations e a true) ∧ machine.returned e f ∧
      f.mem = finalSizeMem s a (some n) ∧ f.regs.get .rax = 0 := by
  let t := next { c.state with mem := s.mem.writeSize .q (addr a.size) (addr n) } 4
  have hst : step writeSize c.state = t := by
    rw [nextStepStore c.state c.live, hout, hn, c.mem]
  have hf0 : instrAt a.preset 108 = some writeSize := by cases a.preset <;> decide
  have hfetch := fetch ha.1 c.loaded c.pc hf0 (by decide)
  have hrun0 : Run e.fetch c.state [(e.base + 108, writeSize)] t := by
    change Run e.fetch c.state [(e.base + addr 108, writeSize)] t
    rw [← c.pc, ← hst]
    exact .step c.live hfetch (.nil _)
  have hloaded := loadedAfterWrite ha c.loaded he.2.2.2.2.2.1 (addr n)
  rw [c.mem] at hloaded
  have hsp : t.regs.get .rsp = e.cpu.regs.get .rsp - 104 := c.rsp.trans h.rsp
  have htpc : t.rip = e.base + addr 112 := advancePC c 4
  have hf1 : instrAt a.preset 112 = some clearStatus := by cases a.preset <;> decide
  have htload : bytesLoaded (linkedBytes a.preset) e.base t.mem := hloaded
  have hfet1 := fetch ha.1 htload htpc hf1 (by decide)
  let u := step clearStatus t
  have hu : u = next { put t .rax 0 with
      flags := Flags.logic .d 0 (t.oracle.bits t.oracle.cursor) t.flags
      oracle := { t.oracle with cursor := t.oracle.cursor + 1 } } 2 :=
    nextStepZero t c.live
  have hrun1 : Run e.fetch t [(e.base + 112, clearStatus)] u := by
    change Run e.fetch t [(e.base + addr 112, clearStatus)] u
    rw [← htpc]
    exact .step c.live hfet1 (.nil _)
  have hupc : u.rip = e.base + addr 114 := by
    rw [hu]
    change t.rip + addr 2 = _
    rw [htpc, BitVec.add_assoc, addrPlus 112 2]
  have hum : u.mem = t.mem := by rw [hu]
  have hul : Live u := by rw [hu]; exact c.live
  have hf2 : instrAt a.preset 114 = some doneJump := by cases a.preset <;> decide
  have hfetch2 := fetch ha.1 (hum.symm ▸ htload) hupc hf2 (by decide)
  let v := step doneJump u
  have hj : u.rip + 2#64 + (5 : Val) = e.base + 121 := by rw [hupc]; bv_omega
  have hcanon := bytesLoaded_canonical_at htload 121 (by rw [imageSize]; decide)
  have hv : v = { u with rip := e.base + 121 } := by
    have hz : canonical (u.rip + 2#64 + (5 : Val)) := by rwa [hj]
    change step ⟨.jmp (.rel 5), 2⟩ u = _
    rw [step_jmp_rel 5 hul hz, hj]
  have hrun2 : Run e.fetch u [(e.base + 114, doneJump)] v := by
    change Run e.fetch u [(e.base + addr 114, doneJump)] v
    rw [← hupc]
    exact .step hul hfetch2 (.nil _)
  have hslots : ∀ k < 6, t.mem.readSize .q (frameSlot e.cpu k) = e.cpu.regs.get registers[k]! := by
    intro k hk
    rw [← h.slots k hk]
    apply readQwordCongr
    intro j hj'
    exact writeSize_q_unchanged s.mem a.size (addr n) he.2.2.2.2.2.1 _
      (ha.2.stackApart _ (slotInStack ha.1.bound hk hj')).2.2
  have hretSlot : t.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [← h.retSlot]
    apply readQwordCongr
    intro j hj'
    exact writeSize_q_unchanged s.mem a.size (addr n) he.2.2.2.2.2.1 _
      (ha.2.stackApart _ (returnSlotInStack e ha.1.bound j hj')).2.2
  have hnext : EpilogueReady e a.preset v := by
    rw [hv]
    constructor
    · rw [hu]
      change (t.regs.set .rax 0).get .rsp = _
      rw [regs_set_ne _ .rax .rsp (by decide), hsp]
    · rfl
    · change bytesLoaded (linkedBytes a.preset) e.base u.mem
      rw [hum]
      exact htload
    · change ∀ k < 6, u.mem.readSize .q _ = _
      rw [hum]
      exact hslots
    · change u.mem.readSize .q _ = _
      rw [hum]
      exact hretSlot
    · exact hul
    · change u.flags.df = _
      rw [hu]
      exact c.direction.trans h.direction
    · change floatingState u = _
      rw [hu]
      exact c.floating.trans h.fp
  obtain ⟨f, run, hreturn, hmem, hstatus⟩ := restoreFrame ha hnext
  have hwrite : accessOf writeSize c.state = [⟨true,addr a.size,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,hout]
  have husp : u.regs.get .rsp = e.cpu.regs.get .rsp-104 := by
    rw [hu]
    exact (regs_set_ne _ .rax .rsp (by decide) _).trans hsp
  have ho0 := Traced.single hrun0 (fullDepth (c.rsp.trans h.rsp)) hwrite
  have ho1 := Traced.single hrun1 (fullDepth hsp) (show accessOf clearStatus t = [] from rfl)
  have ho2 := Traced.single hrun2 (fullDepth husp) (show accessOf doneJump u = [] from rfl)
  refine ⟨f, ((ho0.append ho1).append ho2).append run, hreturn, ?_, ?_⟩
  · rw [hmem, hv]
    exact hum
  · rw [hstatus, hv, hu]
    change (t.regs.set .rax 0).get .rax = 0
    exact regs_set_same _ _ _

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 6000000

structure RegisterRow (p : Preset) (off next : Nat) (i : instruction) (width : Nat) where
  row : Decoded
  present : row ∈ program p
  offset : row.offset = off
  ins : row.ins = i
  len : row.width = width
  nextOffset : row.offset + row.width = next

theorem RegisterRow.replay {e : Env} {p : Preset} {off next width : Nat} {i : instruction}
    (r : RegisterRow p off next i width) (s : BodyState e p off) (hn : isRetIns i = false)
    (hr : Retired e.canRead s.cursor.sail s.cursor.cpu width i) (d : Reg) (v : Addr)
    (hd : workingReg d) (h0 : d ≠ 0)
    (he : cpuStep s.cursor.cpu i = cpuPut (cpuAdvance s.cursor.cpu width) d v)
    {ac : List DataAccess} (ha : accesses s.cursor.cpu i = ac) :
    ∃ z : BodyState e p next, ∃ ev,
      Chunk e.canRead s.cursor.sail s.cursor.cpu z.cursor.sail z.cursor.cpu ev ∧
      ev = [instructionEvent e off (frameBase e) ac] ∧ z.cursor.cpu.reg d = v ∧
      ∀ q, q ≠ d → z.cursor.cpu.reg q = s.cursor.cpu.reg q := by
  let x := s.reindex r.offset.symm
  have hr' : Retired e.canRead x.cursor.sail x.cursor.cpu r.row.width r.row.ins := by
    rw [r.ins, r.len]
    exact hr
  have he' : cpuStep x.cursor.cpu r.row.ins = cpuPut (cpuAdvance x.cursor.cpu r.row.width) d v := by
    rw [r.ins,r.len]
    exact he
  obtain ⟨z, hrun, hv, hreg⟩ := x.retireReg r.present (r.ins.symm ▸ hn) hr' d v hd he' r.nextOffset
  refine ⟨z, _, hrun, ?_, hv h0, hreg⟩
  have hd : accesses x.cursor.cpu r.row.ins = ac := by rw [r.ins]; exact ha
  rw [x.cursor.event s.frame.sp hd, r.offset]

def roomMove (p : Preset) : RegisterRow p 24 26 (cMove 18 11) 2 :=
  ⟨prologue[12], List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem (l := prologue) rfl)),
    rfl, rfl, rfl, rfl⟩
def outMove (p : Preset) : RegisterRow p 26 28 (cMove 19 12) 2 :=
  ⟨prologue[13], List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem (l := prologue) rfl)),
    rfl, rfl, rfl, rfl⟩

theorem argValue {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (j : Fin 3) :
    e.cpu.reg (BitVec.ofNat 5 (10+j.val)) = addr ((argsList a)[j.val]'(by unfold argsList; exact j.isLt)) :=
  ha.2.argRegs j.val (by unfold argsList; exact j.isLt)

def constantWidth : Preset → Nat | .mainnet => 4 | .minimal => 2
def constantHigh : Preset → Nat | .mainnet => 0x290000 | .minimal => 8192
def constantInsn : Preset → instruction
  | .mainnet => .Make_instruction_U (.UTYPE (0x290, .Regidx 22, .LUI))
  | .minimal => .Make_instruction_C (.C_LUI (2, .Regidx 22))
def fixedImm : Preset → BitVec 12 | .mainnet => 0x1e8 | .minimal => 0xbe8

def fixedLoad0 (p : Preset) : RegisterRow p 28 (28+constantWidth p) (constantInsn p) (constantWidth p) := by
  let r := (constantLoad p)[0]'(by cases p <;> decide)
  refine ⟨r, List.mem_append_left _ (List.mem_append_right prologue
    (List.mem_of_getElem (l := constantLoad p) rfl)), ?_, ?_, ?_, ?_⟩
  all_goals cases p <;> rfl

def fixedLoad1 (p : Preset) : RegisterRow p (28+constantWidth p) (bodyOffset p 36) (addi 22 22 (fixedImm p)) 4 := by
  let r := (constantLoad p)[1]'(by cases p <;> decide)
  refine ⟨r, List.mem_append_left _ (List.mem_append_right prologue
    (List.mem_of_getElem (l := constantLoad p) rfl)), ?_, ?_, ?_, ?_⟩
  all_goals cases p <;> rfl

def fixedEvents (e : Env) (p : Preset) : List Event :=
  [instructionEvent e 28 (frameBase e) [], instructionEvent e (28+constantWidth p) (frameBase e) []]

def setupEvents (e : Env) (p : Preset) : List Event :=
  [instructionEvent e 24 (frameBase e) []] ++ [instructionEvent e 26 (frameBase e) []] ++ fixedEvents e p

theorem loadFixed {e : Env} {p : Preset} (s : BodyState e p 28) :
    ∃ d : BodyState e p (bodyOffset p 36), ∃ events,
      Chunk e.canRead s.cursor.sail s.cursor.cpu d.cursor.sail d.cursor.cpu events ∧
      events = fixedEvents e p ∧ d.cursor.cpu.reg 22 = addr (fixedBytes p) ∧
      ∀ q, q ≠ 22 → d.cursor.cpu.reg q = s.cursor.cpu.reg q := by
  have hr : Retired e.canRead s.cursor.sail s.cursor.cpu (constantWidth p) (constantInsn p) := by
    cases p
    · exact retireLui s.cursor.sail s.cursor.cpu s.cursor.view s.cursor.board 0x290 22
    · exact retireCLui s.cursor.sail s.cursor.cpu s.cursor.view s.cursor.board
  have hn : isRetIns (constantInsn p) = false := by cases p <;> rfl
  have he : cpuStep s.cursor.cpu (constantInsn p) =
      cpuPut (cpuAdvance s.cursor.cpu (constantWidth p)) 22 (addr (constantHigh p)) := by cases p <;> rfl
  obtain ⟨x, e0, h0, hlen0, hx, hregs⟩ := (fixedLoad0 p).replay s hn hr 22 _
    (by unfold workingReg keptReg; decide) (by decide) he (ac := []) (by cases p <;> rfl)
  have hv : addr (constantHigh p) + (fixedImm p).signExtend 64 = addr (fixedBytes p) := by cases p <;> decide
  have he1 : cpuStep x.cursor.cpu (addi 22 22 (fixedImm p)) =
      cpuPut (cpuAdvance x.cursor.cpu 4) 22 (addr (fixedBytes p)) := by
    change cpuPut (cpuAdvance x.cursor.cpu 4) 22 (x.cursor.cpu.reg 22 + _) = _
    rw [hx, hv]
  obtain ⟨d, e1, h1, hlen1, hval, hreg⟩ := (fixedLoad1 p).replay x rfl
    (retireAddi x.cursor.sail x.cursor.cpu x.cursor.view x.cursor.board 22 22 _) 22 _
    (by unfold workingReg keptReg; decide) (by decide) he1 (ac := []) rfl
  exact ⟨d, e0++e1, h0.append h1, by rw [hlen0, hlen1]; rfl,
    hval, fun q hq => (hreg q hq).trans (hregs q hq)⟩

theorem setupInput {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (f : FramePrefix e a.preset 11) :
    ∃ d : BodyState e a.preset (bodyOffset a.preset 36), ∃ events,
      Chunk e.canRead f.cursor.sail f.cursor.cpu d.cursor.sail d.cursor.cpu events ∧
      events = setupEvents e a.preset ∧ d.cursor.cpu.reg 10 = addr a.depositCount ∧
      d.cursor.cpu.reg 18 = addr a.room ∧ d.cursor.cpu.reg 19 = addr a.size ∧
      d.cursor.cpu.reg 22 = addr (fixedBytes a.preset) := by
  let s := BodyState.fromFrame f
  have hroom : s.cursor.cpu.reg 11 = addr a.room :=
    (f.regs 11 (by decide)).trans (argValue ha 1)
  have he0 : cpuStep s.cursor.cpu (cMove 18 11) = cpuPut (cpuAdvance s.cursor.cpu 2) 18 (addr a.room) := by
    change cpuPut (cpuAdvance s.cursor.cpu 2) 18 (s.cursor.cpu.reg 11) = _
    rw [hroom]
  obtain ⟨c, ev0, h0, hlen0, hc, hregs0⟩ := (roomMove a.preset).replay s rfl
    (retireCMove s.cursor.sail s.cursor.cpu s.cursor.view s.cursor.board 18 11) 18 _
    (by unfold workingReg keptReg; decide) (by decide) he0 (ac := []) rfl
  have hout : c.cursor.cpu.reg 12 = addr a.size :=
    (hregs0 12 (by decide)).trans ((f.regs 12 (by decide)).trans (argValue ha 2))
  have he1 : cpuStep c.cursor.cpu (cMove 19 12) = cpuPut (cpuAdvance c.cursor.cpu 2) 19 (addr a.size) := by
    change cpuPut (cpuAdvance c.cursor.cpu 2) 19 (c.cursor.cpu.reg 12) = _
    rw [hout]
  obtain ⟨v, ev1, h1, hlen1, hv, hregs1⟩ := (outMove a.preset).replay c rfl
    (retireCMove c.cursor.sail c.cursor.cpu c.cursor.view c.cursor.board 19 12) 19 _
    (by unfold workingReg keptReg; decide) (by decide) he1 (ac := []) rfl
  obtain ⟨d, ev2, h2, hlen2, hfix, hregs2⟩ := loadFixed v
  refine ⟨d, ev0++ev1++ev2, (h0.append h1).append h2, ?_, ?_, ?_, ?_, hfix⟩
  · rw [hlen0, hlen1, hlen2]; rfl
  · exact (hregs2 10 (by decide)).trans ((hregs1 10 (by decide)).trans ((hregs0 10 (by decide)).trans
      ((f.regs 10 (by decide)).trans (argValue ha 0))))
  · exact (hregs2 18 (by decide)).trans ((hregs1 18 (by decide)).trans hc)
  · exact (hregs2 19 (by decide)).trans hv

def fieldEvent (e : Env) (off q : Nat) : Event :=
  instructionEvent e off (frameBase e) [⟨false,addr q,8⟩]

theorem readField {e : Env} {m : Memory} {a : Args} {off next : Nat} {d b : Reg} {imm : BitVec 12}
    (ha : admitted e m a) (s : BodyState e a.preset off) (r : RegisterRow a.preset off next (load64 d b imm) 4)
    {q : Nat} (hf : Fits q 8) (hal : q % 8 = 0) (hp : ∀ z, Within q 8 z → readable m a z)
    (hd : workingReg d) (h0 : d ≠ 0) (haddr : s.cursor.cpu.reg b + imm.signExtend 64 = addr q) :
    ∃ c : BodyState e a.preset next, ∃ ev,
      Chunk e.canRead s.cursor.sail s.cursor.cpu c.cursor.sail c.cursor.cpu ev ∧
      ev = [fieldEvent e off q] ∧ c.cursor.cpu.reg d = addr (u64At m q) ∧
      ∀ z, z ≠ d → c.cursor.cpu.reg z = s.cursor.cpu.reg z := by
  obtain ⟨hwin, ha', hread, hv⟩ := usableArg ha s hf hal hp
  have hr := retireRead s.cursor.sail s.cursor.cpu s.cursor.view s.cursor.board d b imm
    (haddr.symm ▸ hwin) (haddr.symm ▸ ha') (haddr.symm ▸ hread)
  have he : cpuStep s.cursor.cpu (load64 d b imm) =
      cpuPut (cpuAdvance s.cursor.cpu 4) d (addr (u64At m q)) := by
    change cpuPut (cpuAdvance s.cursor.cpu 4) d (read64Mem s.cursor.cpu.mem (s.cursor.cpu.reg b + imm.signExtend 64)) = _
    rw [haddr, hv]
  apply r.replay s rfl hr d _ hd h0 he
  change [DataAccess.mk false (s.cursor.cpu.reg b + imm.signExtend 64) 8] = _
  rw [haddr]

theorem roomFieldFits {m : Memory} {a : Args} (he : entry m a) {off : Nat} (hb : off+8 ≤ 80) :
    Fits (a.room+off) 8 ∧ ∀ q, Within (a.room+off) 8 q → readable m a q := by
  have hf := he.2.2.2.1
  unfold Fits at *
  refine ⟨by omega, fun q hq => Or.inr ?_⟩
  unfold Within at *
  omega

theorem roomFieldAligned {m : Memory} {a : Args} (he : entry m a) {off : Nat} (hal : off % 8 = 0) :
    (a.room+off) % 8 = 0 := by
  rw [Nat.add_mod, he.2.2.1, hal]

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

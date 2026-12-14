import LanternProofs.X86_64.lantern_node_pending.Dispatch

namespace Lantern.Proofs.X86_64.lantern_node_pending

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem moveStep (s : Cpu) (r : GPR) (n : Nat) (h : Live s) (hn : n < 2 ^ 32) :
    step (move r n) s = put s r (addr n) 5 := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  have hfit : n < 2 ^ 64 := by omega
  have trunc : addr n &&& Size.d.mask = addr n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show Size.d.mask.toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit,
      Nat.mod_eq_of_lt hn]
  simp [step, stop, move, put, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView, Value.trunc, trunc, addr]


def immPoint (h : Match e a) (p : Point e a off tr acs) (r : GPR) (n : Nat)
    (hr : r = .rax ∨ r = .rcx ∨ r = .rsi ∨ r = .r8) (hn : n < 2 ^ 32)
    (eligible : admittedInstr a.preset a.fork off (move r n)) :
    Point e a (off + 5) (tr ++ [(e.base + addr off, move r n)]) acs := by
  let q := putPoint h p (move r n) eligible r (addr n) hr
    (moveStep p.state r n p.frame.live hn) (show accessOf (move r n) p.state = [] from rfl)
  exact q.reindex rfl rfl (List.append_nil _)

theorem readOffsetStep (s : Cpu) (h : Live s) :
    step readOffset s = put s .r8 (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax)) 4 := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, stop, readOffset, put, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, addr]

theorem readCountStep (s : Cpu) (h : Live s) :
    step readCount s = put s .rcx (s.mem.readSize .q (s.regs.get .rdi + s.regs.get .rax + 8)) 5 := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, stop, readCount, put, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, addr]

theorem copyStep (s : Cpu) (h : Live s) : step copyOffset s = put s .rax (s.regs.get .r8) 3 := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, stop, copyOffset, put, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, getReg_q, addr]

theorem storeStep (s : Cpu) (h : Live s) (r : GPR) (j len : Nat) :
    step (store r j len) s = putMem s (s.regs.get .rdx + addr j) (s.regs.get r) len := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, stop, store, putMem, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q, addr]

theorem okStep (s : Cpu) (h : Live s) : step okInst s = ok s := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, stop, okInst, ok, put, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView, Value.trunc]

theorem retStep (s : Cpu) (h : Live s) (target : Val)
    (hread : s.mem.readSize .q (s.regs.get .rsp) = target)
    (hcan : canonical target = true) : step retInst s = returned s target := by
  have stop : s.stopped = false := by simp [Cpu.stopped, h]
  simp [step, stop, retInst, returned, Cpu.readMem, hread, hcan, Cpu.setRip]

def storePoint (he : Entry m a) (ha : admitted e m a) (p : Point e a off tr acs)
    (r : GPR) (j len : Nat) (hj : j ≤ 16) (v : Val) (hv : p.state.regs.get r = v)
    (eligible : admittedInstr a.preset a.fork off (store r j len)) :
    Point e a (off + len) (tr ++ [(e.base + addr off, store r j len)])
      (acs ++ [⟨true, addr (a.out + j), 8⟩]) := by
  have haddr : p.state.regs.get .rdx + addr j = addr (a.out + j) := by
    rw [p.frame.outArg, outReg ha, ← BitVec.ofNat_add]
  have hs := storeStep p.state p.frame.live r j len
  rw [haddr, hv] at hs
  have hd : accessOf (store r j len) p.state = [⟨true, addr (a.out + j), 8⟩] := by
    simpa [accessOf, store, dataAccesses, operandAccess, Ea.addr, Ea.offset] using haddr
  exact p.advance ha.1 eligible hs hd (afterPC p len)
    ⟨⟨p.frame.saved.1, p.frame.saved.2.1, p.frame.saved.2.2.1, p.frame.saved.2.2.2⟩,
      p.frame.live, p.frame.stateArg, p.frame.outArg⟩
    (storeLoaded ha he p.loaded j hj v)
    ((storeRetAddr ha he _ j hj v).trans p.slot)

def okPoint (h : Match e a) (p : Point e a off tr acs)
    (eligible : admittedInstr a.preset a.fork off okInst) :
    Point e a (off + 2) (tr ++ [(e.base + addr off, okInst)]) acs := by
  let t := p.state.undefBit.2.setFlags (Flags.logic .d 0 p.state.undefBit.1 p.state.flags)
  have changed : Frame e t :=
    ⟨⟨p.frame.saved.1, p.frame.saved.2.1, p.frame.saved.2.2.1, p.frame.saved.2.2.2⟩,
      p.frame.live, p.frame.stateArg, p.frame.outArg⟩
  have fr : Frame e (ok p.state) := framePut changed .rax 0 2 (Or.inl rfl)
  let q := p.advance h eligible (okStep _ p.frame.live) (show accessOf okInst p.state = [] from rfl)
    (afterPC p 2) fr p.loaded p.slot
  exact q.reindex rfl rfl (List.append_nil _)

structure RetPoint (e : Env) (s : Cpu) (tr : List (Val × Instr)) (acs : List DataAccess) : Prop where
  exec : Prefix e (returned s (returnAddress e)) tr acs
  abi : machine.returned e (returned s (returnAddress e))

theorem completeRet (ha : admitted e m a) (p : Point e a off tr acs)
    (eligible : admittedInstr a.preset a.fork off retInst) :
    RetPoint e p.state (tr ++ [(e.base + addr off, retInst)]) (acs ++ [returnRead e]) := by
  have hread : p.state.mem.readSize .q (p.state.regs.get .rsp) = returnAddress e := by
    rw [p.frame.saved.1, p.slot]
  have hd : accessOf retInst p.state = [returnRead e] := by
    change [(⟨false, p.state.regs.get .rsp, 8⟩ : DataAccess)] = _
    rw [p.frame.saved.1]
    rfl
  exact ⟨p.walked.advance p.pc (fetch ha.1 p.loaded p.pc eligible) p.frame.live
    (retStep _ p.frame.live _ hread ha.2.returnCanonical) hd p.frame.saved.1,
    returnedFacts e _ p.frame.saved⟩

@[simp] theorem returnedRax (s : Cpu) (r : Val) :
    (returned s r).regs.get .rax = s.regs.get .rax := by
  rw [returned, Cpu.setRip_regs, setReg_q_ne _ .rsp .rax _ (by decide)]

end Lantern.Proofs.X86_64.lantern_node_pending

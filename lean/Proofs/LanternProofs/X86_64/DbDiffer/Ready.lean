import LanternProofs.X86_64.DbDiffer.Steps

namespace Lantern.X86_64.DbDiffer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDiffer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem i36Step {s : Cpu} (h : s.ms = none) :
    X86.step i36 s =
      (s.setReg .q .r11 ((s.mem.read (s.regs.get .rsi + s.regs.get .rdx)).setWidth 64)).setRip (s.rip + 5) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .r11
    { base := some .rsi, index := some .rdx } 5 rfl
  rw [i36,h']
  simp [Ea.addr,Ea.offset,Scale.toVal,Cpu.setReg,Cpu.setRip,Value.writeView_q]

variable {e : Env} {m : Memory} {a : Args} {s t : Cpu} {i : Nat}

theorem putStep (ha : admitted e m a) (h : At e s i e.cpu.mem) (op : Instr)
    (dec : instrAt i = some op) (fits : i + op.len ≤ 82)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    (rd : GPR) (v : Val) (data : List DataAccess)
    (exec : ∀ t, t = step op s → At e t (i+op.len) e.cpu.mem ∧ t.regs.get rd = v ∧
      (∀ r, r ≠ rd → t.regs.get r = s.regs.get r) ∧ accessOf op s = data)
    (log : Log) (acc : List DataAccess)
    (next : ∀ t, At e t (i+op.len) e.cpu.mem → t.regs.get rd = v →
      (∀ r, r ≠ rd → t.regs.get r = s.regs.get r) → Runs e a t (ref m a) log acc) :
    Runs e a s (ref m a) ((e.base+addr i,op)::log) (data ++ acc) := by
  obtain ⟨ht,rv,other,access⟩ := exec _ rfl
  exact prepend ha h (loaded ha h) dec fits rfl nr nc nm access (next _ ht rv other)

theorem back {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 32 e.cpu.mem) (ht : t = step i32 s) :
    At e t 67 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + 33 = e.base + addr 67 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 33) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨67,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i32,step_jmp_rel 33 live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp

end Lantern.X86_64.DbDiffer

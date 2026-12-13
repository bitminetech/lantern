import LanternProofs.X86_64.lantern_node_builders.Execution
import X86.Theorems

namespace Lantern.Proofs.X86_64.lantern_node_builders

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def returnAddress (e : Env) : Val := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)

private def wordFits (a : Args) (j : Nat) :=
  Fits (a.out + j) 8

private theorem outWordFits {a : Args} {m : Memory} (h : Entry m a) {j : Nat} (hj : j ≤ 16) :
    wordFits a j := by
  have ho := h.outFits
  unfold wordFits Fits outBytes at *
  omega

private theorem wordInOut {a : Args} {j : Nat} (hj : j ≤ 16) {x : Val}
    (hx : Within (a.out + j) 8 x) : Within a.out outBytes x := by
  unfold Within outBytes at *
  omega

theorem storeOutside {a : Args} {m : Memory} (he : Entry m a) (mem : Mem)
    (j : Nat) (hj : j ≤ 16) (v p : Val) (outside : ¬Within a.out outBytes p) :
    (mem.writeSize .q (addr (a.out + j)) v).read p = mem.read p :=
  writeSize_q_unchanged mem _ v (outWordFits he hj) p (fun h => outside (wordInOut hj h))

theorem storeLoaded {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (he : Entry m a) {mem : Mem} (loaded : bytesLoaded (image a.preset a.fork) e.base mem)
    (j : Nat) (hj : j ≤ 16) (v : Val) :
    bytesLoaded (image a.preset a.fork) e.base (mem.writeSize .q (addr (a.out + j)) v) := by
  refine ⟨loaded.1, fun k => ⟨(loaded.2 k).1, ?_⟩⟩
  rw [storeOutside he mem j hj v]
  · exact (loaded.2 k).2
  · intro hw
    apply ha.2.dataApart _ hw
    unfold code
    rw [ha.1.textSize]
    have hi := k.isLt
    have hfit := loaded.1
    simp only [BitVec.add_comm e.base, BitVec.add_sub_cancel]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi

theorem returnSlotStack {e : Env} {a : Args} (matched : Match e a) {j : Nat} (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [matched.bound]
  change (e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - 8)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

theorem readN_congr (m m' : Mem) (base : Val) (n : Nat)
    (h : ∀ j < n, m.read (base + addr j) = m'.read (base + addr j)) :
    m.readN base n = m'.readN base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.readN]
    have hh : m.read base = m'.read base := by simpa using h 0 (by omega)
    rw [hh, ih (base + 1)]
    intro j hj
    rw [BitVec.add_assoc, ← show addr 1 = (1 : Val) by rfl, ← BitVec.ofNat_add]
    exact h (1 + j) (by omega)
theorem storeRetAddr {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (he : Entry m a) (mem : Mem) (j : Nat) (hj : j ≤ 16) (v : Val) :
    (mem.writeSize .q (addr (a.out + j)) v).readSize .q (e.cpu.regs.get .rsp) =
      mem.readSize .q (e.cpu.regs.get .rsp) := by
  change (mem.writeSize .q (addr (a.out + j)) v).readN (e.cpu.regs.get .rsp) 8 =
    mem.readN (e.cpu.regs.get .rsp) 8
  apply readN_congr
  intro k hk
  apply storeOutside he mem j hj v
  exact (ha.2.stackApart _ (returnSlotStack ha.1 hk)).2.2

@[simp] theorem putRip (s : Cpu) (r : GPR) (v : Val) (len : Nat) :
    (put s r v len).rip = s.rip + addr len := rfl

@[simp] theorem storeRip (s : Cpu) (a v : Val) (len : Nat) :
    (putMem s a v len).rip = s.rip + addr len := rfl

@[simp] theorem okRip (s : Cpu) : (ok s).rip = s.rip + addr 2 := rfl

@[simp] theorem putSame (s : Cpu) (r : GPR) (v : Val) (len : Nat) :
    (put s r v len).regs.get r = v := setReg_q_same s r v

@[simp] theorem putOther (s : Cpu) (r g : GPR) (v : Val) (len : Nat) (h : g ≠ r) :
    (put s r v len).regs.get g = s.regs.get g := setReg_q_ne s r g v h

@[simp] theorem storeRegs (s : Cpu) (a v : Val) (len : Nat) (g : GPR) :
    (putMem s a v len).regs.get g = s.regs.get g := rfl

@[simp] theorem okResult (s : Cpu) : (ok s).regs.get .rax = 0 := by
  simp [ok]

@[simp] theorem okOther (s : Cpu) (g : GPR) (h : g ≠ .rax) :
    (ok s).regs.get g = s.regs.get g := by
  rw [ok, putOther _ _ _ _ _ h]
  rfl

@[simp] theorem putLive (s : Cpu) (r : GPR) (v : Val) (len : Nat) :
    (put s r v len).ms = s.ms := rfl

@[simp] theorem storeLive (s : Cpu) (a v : Val) (len : Nat) :
    (putMem s a v len).ms = s.ms := rfl

@[simp] theorem okLive (s : Cpu) : (ok s).ms = s.ms := rfl

@[simp] theorem putMemSame (s : Cpu) (r : GPR) (v : Val) (len : Nat) :
    (put s r v len).mem = s.mem := rfl

@[simp] theorem okMem (s : Cpu) : (ok s).mem = s.mem := rfl

@[simp] theorem storeMem (s : Cpu) (a v : Val) (len : Nat) :
    (putMem s a v len).mem = s.mem.writeSize .q a v := rfl

@[simp] theorem putDF (s : Cpu) (r : GPR) (v : Val) (len : Nat) :
    (put s r v len).flags.df = s.flags.df := rfl

@[simp] theorem storeDF (s : Cpu) (a v : Val) (len : Nat) :
    (putMem s a v len).flags.df = s.flags.df := rfl

@[simp] theorem okDF (s : Cpu) : (ok s).flags.df = s.flags.df := rfl

@[simp] theorem putFp (s : Cpu) (r : GPR) (v : Val) (len : Nat) :
    floatingState (put s r v len) = floatingState s := rfl

@[simp] theorem storeFp (s : Cpu) (a v : Val) (len : Nat) :
    floatingState (putMem s a v len) = floatingState s := rfl

@[simp] theorem okFp (s : Cpu) : floatingState (ok s) = floatingState s := rfl

theorem closesPath (e : Env) (a : Args) : closes 0 (path e a) = true := by
  cases h : hasBuilders a.fork <;> simp [path, program, h, closes, isCall, isReturn,
    loadInst, storeInst, absentInst, okInst, retInst]

theorem pathSteps (e : Env) (m : Memory) (a : Args) : (path e a).length = stepBound m a := by
  simp [path, stepBound]

theorem frameFromOutput {a : Args} {m after : Memory} (he : Entry m a)
    (untouched : ∀ p, ¬Within a.out outBytes p → after p = m p) :
    SameBytes m after a.state a.stateBytes := by
  intro i hi
  apply untouched
  have hstate := within_of_add he.stateFits hi
  rw [← BitVec.ofNat_add] at hstate
  have sep := he.apart
  intro out
  change Within a.out outBytes (BitVec.ofNat 64 (a.state + i)) at out
  unfold Apart Within at *
  omega

def returnFacts (e : Env) (s : Cpu) : Prop :=
  s.regs.get .rsp = e.cpu.regs.get .rsp ∧ s.flags.df = false ∧
  (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) ∧
  floatingState s = floatingState e.cpu

theorem returnedFacts (e : Env) (s : Cpu) (pre : returnFacts e s) :
    machine.returned e (returned s (returnAddress e)) := by
  obtain ⟨sp, df, regs, fp⟩ := pre
  refine ⟨⟨rfl, ?_, ?_, df⟩, fp⟩
  · rw [returned, Cpu.setRip_regs, setReg_q_same, sp]
  · intro g hg
    rw [returned, Cpu.setRip_regs, setReg_q_ne s .rsp g _ ?_, regs g hg]
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

structure Complete (e : Env) (m : Memory) (a : Args) where
  preReturn : Cpu
  final : Cpu
  walked : Lantern.Models.X86_64.Run e.fetch e.cpu (path e a) final
  returnPC : final.rip = returnAddress e
  beforeRet : returnFacts e preReturn
  retState : final = returned preReturn (returnAddress e)
  accesses : accessList (observe e.cpu ((path e a).map Prod.snd)) =
    reads a ++ writes a ++ [returnRead e]
  stackPeak : stackUse e (observe e.cpu ((path e a).map Prod.snd)) = 8
  output : result m a (final.regs.get .rax).toNat final.mem.read
  unchanged : ∀ p, ¬Within a.out outBytes p → final.mem.read p = m p

end Lantern.Proofs.X86_64.lantern_node_builders

import LanternProofs.X86_64.lantern_node_pending.Execution
import X86.Theorems

namespace Lantern.Proofs.X86_64.lantern_node_pending

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePending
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

theorem frameFromOutput {a : Args} {m after : Memory} (he : Entry m a)
    (untouched : ∀ p, ¬Within a.out outBytes p → after p = m p) :
    SameBytes m after a.state a.stateBytes := by
  intro i hi
  apply untouched
  have hstate := within_of_add he.stateFits hi
  rw [← BitVec.ofNat_add] at hstate
  have sep := he.apartState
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


theorem descriptorWordFits {m : Memory} {a : Args} (he : Entry m a) {k : Kind}
    (hk : available a.fork k = true) (hq : k ≠ .builderPayments) {j : Nat} (hj : j ≤ 8) :
    Fits (a.state + field a.preset a.fork k + j) 8 := by
  have hfield := descriptor_fits a.preset a.fork k hk hq
  have hfixed := he.fixedFits
  have hsize := he.sizeWithinExtent
  have hfit := he.stateFits
  unfold Fits at *
  omega

theorem slotFrame {a : Args} {m : Memory} (he : Entry m a) (mem : Mem)
    (i j : Nat) (hi : i ≤ 16) (hj : j ≤ 16) (apart : i + 8 ≤ j ∨ j + 8 ≤ i) (v : Val) :
    u64At (mem.writeSize .q (addr (a.out + j)) v).read (a.out + i) =
      u64At mem.read (a.out + i) := by
  have hf (k : Nat) (hk : k ≤ 16) : Fits (a.out + k) 8 := outWordFits he hk
  have hoc := readSize_q_u64At mem mem.read (a.out + i) (fun _ => rfl) (hf i hi)
  let stored := mem.writeSize .q (addr (a.out + j)) v
  have hnc := readSize_q_u64At stored stored.read (a.out + i) (fun _ => rfl) (hf i hi)
  rw [← hoc, ← hnc]
  congr 1
  change (mem.writeSize .q (addr (a.out + j)) v).readN (addr (a.out + i)) 8 =
    mem.readN (addr (a.out + i)) 8
  apply readN_congr
  intro k hk
  apply writeSize_q_unchanged _ _ _ (hf j hj)
  have fit := hf i hi
  unfold Fits at fit
  rw [addr_add_nat _ _ (by omega)]
  change ¬ ((a.out + j) ≤ (addr (a.out + i + k)).toNat ∧ _ )
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem writtenWords {a : Args} {m : Memory} (he : Entry m a) (mem : Mem)
    (first second third : Val) :
    let s₀ := mem.writeSize .q (addr a.out) first
    let s₁ := s₀.writeSize .q (addr (a.out + 8)) second
    let s₂ := s₁.writeSize .q (addr (a.out + 16)) third
    HoldsU64 s₂.read a.out first.toNat ∧
      HoldsU64 s₂.read (a.out + 8) second.toNat ∧
      HoldsU64 s₂.read (a.out + 16) third.toNat := by
  intro s₀ s₁ s₂
  refine ⟨⟨first.isLt, ?_⟩, ⟨second.isLt, ?_⟩, ⟨third.isLt, ?_⟩⟩
  · have last := slotFrame he s₁ 0 16 (by decide) (by decide) (Or.inl (by decide)) third
    have before := slotFrame he s₀ 0 8 (by decide) (by decide) (Or.inl (by decide)) second
    exact (last.trans before).trans (readLE_write8 mem _ first (outWordFits he (by decide : 0 ≤ 16)))
  · dsimp [s₂]
    rw [slotFrame he _ 8 16 (by decide) (by decide) (Or.inl (by decide))]
    exact readLE_write8 s₀ _ second (outWordFits he (by decide : 8 ≤ 16))
  · exact readLE_write8 s₁ _ third (outWordFits he (by decide : 16 ≤ 16))

theorem kindPreserved {a : Args} {m after : Memory} (he : Entry m a)
    (untouched : ∀ p, ¬Within a.out outBytes p → after p = m p) :
    SameBytes m after a.kind kindBytes := by
  intro i hi
  apply untouched
  have hk := within_of_add he.kindFits hi
  rw [← BitVec.ofNat_add] at hk
  have sep := he.apartKind
  intro out
  change Within a.out outBytes (BitVec.ofNat 64 (a.kind + i)) at out
  unfold Apart Within at *
  omega

end Lantern.Proofs.X86_64.lantern_node_pending

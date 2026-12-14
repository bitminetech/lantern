import LanternProofs.ARM64.lantern_node_eth1_check.Select

namespace Lantern.Proofs.ARM64.lantern_node_eth1_check

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false

theorem outputFits {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {n : Nat} (hn : n ≤ 8) : Fits (a.out+n) 8 := by
  have h := he.outFits
  unfold Fits outBytes at h
  unfold Fits
  omega

theorem outputByte {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {n j : Nat} (hn : n ≤ 8) (hj : j < 8) :
    writable m a (addr (a.out+n) + addr j) := by
  exact addr_within_sub he.outFits (by change n+8 ≤ 16; omega) hj

theorem stateApart {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) {q : Reference.Address}
    (hi : readable m a q) (ho : writable m a q) : False := by
  have h := he.apart
  unfold Apart readable writable Within outBytes at *
  omega

def outputMemory (mem : Arm64.Memory) (m : Lantern.Reference.Memory) (a : Args) : Arm64.Memory :=
  (mem.write64 (addr (a.out+0)) (addr (bridge m a))).write64 (addr (a.out+8)) (addr (index m a))

structure PublishedMem (e : Env) (m : Lantern.Reference.Memory) (a : Args) (mem : Arm64.Memory) : Prop where
  permissions : MemRel e mem
  outside : ∀ q, ¬stack e q → ¬writable m a q → mem.read8 q = m q
  saved : ∀ n k, Saved e n k → mem.read64 (slot e n) = value e.state k
  correct : result m a 0 mem.read8

theorem outputMemorySpec {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {mem : Arm64.Memory} (stackMem : StackMem e mem 96) :
    PublishedMem e m a (outputMemory mem m a) := by
  have within (n : Nat) (hn : n ≤ 8) {q : Reference.Address} (h : Within (a.out+n) 8 q) :
      writable m a q := by unfold Within writable at *; change _ ∧ q.toNat < a.out+16; omega
  have h0 := outputFits he (n := 0) (by decide)
  have h8 := outputFits he (n := 8) (by decide)
  have perm := stackMem.permissions.write ha h0 (addr (bridge m a))
    (fun q hi h => ha.2.dataApart q (within 0 (by decide) h) hi)
  have permissions := perm.write ha h8 (addr (index m a))
    (fun q hi h => ha.2.dataApart q (within 8 (by decide) h) hi)
  have outside (q : Reference.Address) (hs : ¬stack e q) (ho : ¬writable m a q) :
      (outputMemory mem m a).read8 q = m q := by
    unfold outputMemory
    rw [read8_write64_outside _ _ h8 _ _ (fun h => ho (within 8 (by decide) h)),
      read8_write64_outside _ _ h0 _ _ (fun h => ho (within 0 (by decide) h)),
      stackMem.outside _ hs, ha.2.memory]
  refine ⟨permissions, outside, ?_, ?_⟩
  · intro n k saved
    apply Eq.trans (read64_eq_of_read8_eq _ _ _ ?_) (stackMem.saved _ _ saved (savedBound saved))
    intro j hj
    have write : ¬writable m a (slot e n + addr j) :=
      (ha.2.stackApart _ (stackWordByte ha n j (savedBound saved) hj)).2.2
    unfold outputMemory
    rw [read8_write64_outside _ _ h8 _ _ (fun h => write (within 8 (by decide) h)),
      read8_write64_outside _ _ h0 _ _ (fun h => write (within 0 (by decide) h))]
  · have hold (mem : Arm64.Memory) (n v : Nat) (bound : v < 2^64)
        (h : mem.read64 (addr n) = addr v) : HoldsU64 mem.read8 n v := by
      refine ⟨bound, ?_⟩
      rw [← read64_toNat_eq_u64At mem _ (fun _ => rfl), h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    have goodFlag : bridge m a < 2^64 := by
      have b := bridgeFlag_bound a.fork (index m a) (requestsStart m a)
      unfold bridge
      omega
    have goodIndex : index m a < 2^64 := SaturatingSub.u64At_lt _ _
    have written (mem : Arm64.Memory) (n v : Nat) (hf : Fits n 8) :
        (mem.write64 (addr n) (addr v)).read64 (addr n) = addr v := by
      apply read64_write64
      have h : n < 2^64 := by unfold Fits at hf; omega
      simpa [addr, Nat.mod_eq_of_lt h] using hf
    refine ⟨?_, rfl, hold _ _ _ goodFlag ?_, hold _ _ _ goodIndex (written _ _ _ h8)⟩
    · intro j hj
      have readable : readable m a (addr (a.state+j)) := by
        have fit := he.stateFits
        unfold Fits at fit
        unfold NodeEth1Check.readable Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      exact (outside _ (fun hs => (ha.2.stackApart _ hs).2.1 readable)
        (stateApart he readable))
    · unfold outputMemory
      rw [Nat.add_zero, readElsewhere _ _ _ h8 (by simpa using h0) (Or.inr (by omega))]
      exact written _ _ _ (by simpa using h0)

abbrev publishEnd (a : Args) := flagEnd a.preset a.fork + 2

def writeAccess (a : Args) : List DataAccess :=
  [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out+8), 8⟩]

def publishEvents (e : Env) (a : Args) : List Event :=
  [frameEvent e (flagEnd a.preset a.fork) (writeAccess a),
   frameEvent e (flagEnd a.preset a.fork+1) []]

structure LeaveCursor (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (i : Nat) : Prop where
  pc : s.pc = e.base + addr (4*i)
  live : s.status = .Running
  sp : s.sp = low e
  fp : floatingState s = floatingState e.state
  kept : ∀ k, 18 ≤ k → k ≤ 30 → k ≠ 29 → value s k = value e.state k
  status : value s 0 = 0
  memory : PublishedMem e m a s.mem

theorem publishDecode (p : Preset) (f : Fork) :
    flagEnd p f + 1 < (words p f).size ∧
    (instructions p f)[flagEnd p f]! = storePair ∧
    (instructions p f)[flagEnd p f+1]! = movz 0 0 := by cases p <;> cases f <;> decide

theorem publish {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (he : Entry m a) (ha : admitted e m a) (h : BodyCursor e s (flagEnd a.preset a.fork))
    (deposit : value s 9 = addr (index m a)) (flag : value s 10 = addr (bridge m a)) :
    ∃ t, LeaveCursor e m a t (publishEnd a) ∧ Prefix e s t (publishEvents e a) := by
  let i := flagEnd a.preset a.fork
  let mid := putMem s (outputMemory s.mem m a)
  let t := put mid 0 0
  have ⟨bound, c₀, c₁⟩ := publishDecode a.preset a.fork
  have permissions := h.memory.permissions
  have can (n : Nat) (hn : n ≤ 8) : s.mem.canWrite (addr (a.out+n)) 8 = true :=
    wordCanWrite _ _ _ permissions.perm (fun j hj => (ha.2.writePerm _ (outputByte he hn hj)).2)
  have out0 := h.arg1 ha
  have out8 : value s 1 + 8 = addr (a.out+8) := by
    rw [out0, ← show addr 8 = (8 : BitVec 64) from rfl, ← BitVec.ofNat_add]
  have check₀ : s.mem.canWrite (value s 1) 8 = true := by rw [out0]; simpa using can 0 (by decide)
  have check₁ : s.mem.canWrite (value s 1+8) 8 = true := by rw [out8]; exact can 8 (by decide)
  have step : e.prog.evalInst storePair s = mid := by
    rw [pairStep _ _ check₀ check₁]
    change putMem s ((s.mem.write64 (value s 1) (value s 10)).write64 (value s 1+8) (value s 9)) = _
    rw [out8, out0, flag, deposit]
    rfl
  have mw := outputMemorySpec he ha h.memory
  have mp : mid.pc = e.base + addr (4*(i+1)) := pcNext h.pc
  have one : Prefix e s mid [frameEvent e i (writeAccess a)] := by
    refine stepAt ha.1 h.live permissions.loaded h.pc (by omega) c₀ rfl rfl ?_ step
    change Event.mk s.pc s.sp [⟨true, value s 1 + 0, 8⟩, ⟨true, value s 1 + 0 + 8, 8⟩] none = _
    change Event.mk s.pc s.sp [⟨true, value s 1 + 0#64, 8⟩, ⟨true, value s 1 + 0#64 + 8, 8⟩] none = _
    rw [BitVec.add_zero, out8, out0, h.pc, h.sp]
    rfl
  have two : Prefix e mid t [frameEvent e (i+1) []] := by
    refine stepAt (s := mid) ha.1 h.live mw.permissions.loaded mp bound c₁ rfl rfl ?_ (moveZero _ _ _ _)
    have ms : mid.sp = low e := h.sp
    simp [event, dataAccesses, frameEvent, mp, ms]
  refine ⟨t, ⟨pcNext mp, h.live, h.sp, h.fp, ?_, putValue _ _ _ (by decide), mw⟩, Prefix.append one two⟩
  intro k lo hi ne
  exact (putOther _ _ _ _ (by decide) (by omega) (by omega)).trans
    (h.kept k (by omega) (by simp; omega))

end Lantern.Proofs.ARM64.lantern_node_eth1_check

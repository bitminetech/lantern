import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Semantics

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 6000000

def registers : Array GPR := #[.rbx, .rbp, .r12, .r13, .r14, .r15]
def pushOffset (k : Nat) : Nat := if k ≤ 1 then k else 2 * k - 2
def pushLength (k : Nat) : Nat := if k ≤ 1 then 1 else 2
def frameSlot (s : Cpu) (i : Nat) : Val := s.regs.get .rsp - addr (8 * (i + 1))

/-- Saving registers preserves every non-stack byte, including argument and image bytes. -/
structure SavedPrefix (e : Env) (n : Nat) (s : Cpu) : Prop where
  regs : ∀ q, q ≠ .rsp → s.regs.get q = e.cpu.regs.get q
  rsp : s.regs.get .rsp = e.cpu.regs.get .rsp - addr (8 * n)
  pc : s.rip = e.base + addr (pushOffset n)
  outside : ∀ q, ¬stack e q → s.mem.read q = e.cpu.mem.read q
  slots : ∀ k < n, s.mem.readSize .q (frameSlot e.cpu k) = e.cpu.regs.get registers[k]!
  retSlot : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)
  live : Live s
  direction : s.flags.df = e.cpu.flags.df
  fp : floatingState s = floatingState e.cpu

def prologuePath (e : Env) (n : Nat) : List (Val × Instr) :=
  (List.range n).map fun k => (e.base + addr (pushOffset k),
    ⟨.push .q (.reg registers[k]!), pushLength k⟩)


abbrev Observation := Nat × List DataAccess

def stackDepth (e : Env) (s : Cpu) : Nat :=
  (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat

def decodedObservations (e : Env) (s : Cpu) (tr : List (Val × Instr)) : List Observation :=
  (observe s (tr.map Prod.snd)).map fun (c,i) => (stackDepth e c, accessOf i c)

structure Traced (e : Env) (s : Cpu) (tr : List (Val × Instr)) (f : Cpu)
    (events : List Observation) : Prop where
  run : Run e.fetch s tr f
  observations : decodedObservations e s tr = events

theorem Traced.append {e : Env} {s t f : Cpu} {x y : List (Val × Instr)} {o p : List Observation}
    (h : Traced e s x t o) (k : Traced e t y f p) : Traced e s (x++y) f (o++p) := by
  refine ⟨h.run.append k.run, ?_⟩
  change decodedObservations e s (x++y) = _
  unfold decodedObservations
  rw [List.map_append, observe_append, run_foldl_eq h.run, List.map_append]
  change decodedObservations e s x ++ decodedObservations e t y = _
  rw [h.observations, k.observations]

theorem Traced.single {e : Env} {s f : Cpu} {pc : Val} {i : Instr}
    (hr : Run e.fetch s [(pc,i)] f) {depth : Nat} {a : List DataAccess}
    (hs : stackDepth e s = depth) (ha : accessOf i s = a) : Traced e s [(pc,i)] f [(depth,a)] := by
  refine ⟨hr, ?_⟩
  change [(stackDepth e s, accessOf i s)] = _
  rw [hs,ha]

theorem stackDepthOf {e : Env} {s : Cpu} {n : Nat} (hn : n+8 < 2^64)
    (hs : s.regs.get .rsp = e.cpu.regs.get .rsp - addr n) : stackDepth e s = n+8 := by
  unfold stackDepth
  rw [hs, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - addr n) = addr (n+8) by
    change _ = BitVec.ofNat 64 (n+8)
    rw [BitVec.ofNat_add]
    bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem fullDepth {e : Env} {s : Cpu} (h : s.regs.get .rsp = e.cpu.regs.get .rsp - 104) :
    stackDepth e s = 112 := stackDepthOf (n := 104) (by decide) h

def pushObservations (e : Env) (n : Nat) : List Observation :=
  (List.range n).map fun k => (8*(k+1), [⟨true, frameSlot e.cpu k, 8⟩])

theorem slotInStack {e : Env} (hb : e.bound = 112) {k j : Nat} (hk : k < 6) (hj : j < 8) :
    stack e (frameSlot e.cpu k + addr j) := by
  unfold stack stackLow frameSlot
  rw [hb]
  have h : e.cpu.regs.get .rsp - addr (8 * (k + 1)) + addr j -
      (e.cpu.regs.get .rsp + 8 - addr 112) = addr (104 - 8 * (k + 1) + j) := by bv_omega
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem slotToNat {e : Env} {k : Nat} (hk : k < 6) (hs : 104 ≤ (e.cpu.regs.get .rsp).toNat) :
    (frameSlot e.cpu k).toNat = (e.cpu.regs.get .rsp).toNat - 8 * (k + 1) := by
  unfold frameSlot
  bv_omega

theorem slotFits {e : Env} {k : Nat} (hk : k < 6)
    (hs : 104 ≤ (e.cpu.regs.get .rsp).toNat) :
    Fits (frameSlot e.cpu k).toNat 8 := by
  unfold Fits
  rw [slotToNat hk hs]
  have := (e.cpu.regs.get .rsp).isLt
  omega

theorem slotApart {e : Env} {k n : Nat} (hkn : k < n) (hn : n < 6)
    (hs : 104 ≤ (e.cpu.regs.get .rsp).toNat) :
    Apart (frameSlot e.cpu k).toNat 8 (frameSlot e.cpu n).toNat 8 := by
  unfold Apart
  rw [slotToNat (by omega : k < 6) hs, slotToNat hn hs]
  omega

private theorem textByteIsCode (e : Env) (hm : Match e p) {i : Nat} (hi : i < 136) :
    code e (e.base + addr i) := by
  unfold code
  rw [show e.base + addr i - e.base = addr i by bv_omega, hm.size, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact hi

theorem loadedOfOutside {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cpu} (hmem : ∀ q, ¬stack e q → s.mem.read q = e.cpu.mem.read q) :
    bytesLoaded (linkedBytes a.preset) e.base s.mem := by
  have hload := ha.2.loaded
  rw [ha.1.loaded] at hload
  refine ⟨hload.1, fun i => ⟨(hload.2 i).1, ?_⟩⟩
  have hi : i.val < 136 := by simpa only [imageSize] using i.isLt
  have hn : ¬stack e (e.base + addr i.val) :=
    fun h => (ha.2.stackApart _ h).1 (textByteIsCode e ha.1 hi)
  exact (hmem _ hn).trans (hload.2 i).2

private theorem pushFetchOffset (p : Preset) (k : Fin 6) :
    instrAt p (pushOffset k) = some ⟨.push .q (.reg registers[k.val]!), pushLength k⟩ := by
  cases p <;> decide +revert

private theorem readLE_congr (m1 m2 : Lantern.Reference.Memory) (a w : Nat)
    (h : ∀ j < w, byteAt m1 (a + j) = byteAt m2 (a + j)) :
    readLE m1 a w = readLE m2 a w := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    unfold readLE
    have h0 := h 0 (Nat.zero_lt_succ w)
    rw [Nat.add_zero] at h0
    have htl := ih (a + 1) (fun j hj => by
      rw [show a + 1 + j = a + (j + 1) by omega]
      exact h (j + 1) (by omega))
    rw [h0, htl]

theorem readQwordCongr {m₁ m₂ : Mem} (b : Val)
    (h : ∀ j < 8, m₁.read (b + addr j) = m₂.read (b + addr j)) :
    m₁.readSize .q b = m₂.readSize .q b := by
  suffices eq : ∀ n (p : Val), (∀ j < n, m₁.read (p + addr j) = m₂.read (p + addr j)) →
      m₁.readN p n = m₂.readN p n from eq 8 b h
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro p hp
    have h0 : m₁.read p = m₂.read p := by
      simpa using hp 0 (by omega)
    have htl := ih (p + 1) (fun j hj => by
      have heq : p + 1 + addr j = p + addr (j + 1) := by bv_omega
      rw [heq]
      exact hp (j + 1) (by omega))
    simp only [Mem.readN, h0, htl]

private theorem saveStep {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {n : Nat} {s : Cpu} (hn : n < 6) (h : SavedPrefix e n s) :
    ∃ t, Run e.fetch s [(s.rip, ⟨.push .q (.reg registers[n]!), pushLength n⟩)] t ∧
      SavedPrefix e (n + 1) t := by
  let i : Instr := ⟨.push .q (.reg registers[n]!), pushLength n⟩
  let t := step i s
  have hc := pushFetchOffset a.preset ⟨n, hn⟩
  have hf := fetch ha.1 (loadedOfOutside ha h.outside) h.pc hc (by
    by_cases hn1 : n ≤ 1 <;> simp [pushOffset, pushLength, hn1] <;> omega)
  refine ⟨t, .step h.live hf (.nil _), ?_⟩
  have hstep : t = next { put s .rsp (frameSlot e.cpu n) with
      mem := s.mem.writeSize .q (frameSlot e.cpu n) (e.cpu.regs.get registers[n]!) } (pushLength n) := by
    dsimp only [t, i]
    rw [nextStepPush s _ _ h.live, h.rsp, frameSlot,
      h.regs _ ((show ∀ k : Fin 6, registers[k.val]! ≠ .rsp by decide) ⟨n, hn⟩)]
    have eq : e.cpu.regs.get .rsp - addr (8 * n) - 8 = e.cpu.regs.get .rsp - addr (8 * (n + 1)) := by
      bv_omega
    rw [eq]
  rw [hstep]
  have hsp : 104 ≤ (e.cpu.regs.get .rsp).toNat := by have := ha.2.stackFits.1; rw [ha.1.bound] at this; omega
  have hfit := slotFits hn hsp
  have hword : addr (frameSlot e.cpu n).toNat = frameSlot e.cpu n := by simp [addr]
  have hSlotOutside : ∀ q, Within (frameSlot e.cpu n).toNat 8 q → stack e q := by
    intro q hq
    let j := q.toNat - (frameSlot e.cpu n).toNat
    have hj : j < 8 := by unfold j; unfold Within at hq; omega
    have hqeq : q = frameSlot e.cpu n + addr j := by unfold j; unfold Within at hq; bv_omega
    rw [hqeq]
    exact slotInStack ha.1.bound hn hj
  constructor
  · intro g hg
    change (s.regs.set .rsp _).get g = _
    rw [regs_set_ne _ .rsp g hg.symm]
    exact h.regs _ hg
  · change (s.regs.set .rsp (frameSlot e.cpu n)).get .rsp = frameSlot e.cpu n
    exact regs_set_same s.regs _ _
  · change s.rip + addr (pushLength n) = _
    rw [h.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hnext : pushOffset n + pushLength n = pushOffset (n + 1) := by
      by_cases hn1 : n ≤ 1 <;> by_cases hn2 : n + 1 ≤ 1 <;>
        simp only [pushOffset, pushLength, hn1, hn2, ite_true, ite_false] <;> omega
    rw [hnext]
  · intro q hq
    change (s.mem.writeSize .q _ _).read q = _
    have hout : ¬Within (frameSlot e.cpu n).toNat 8 q := fun hi => hq (hSlotOutside q hi)
    rw [← hword]
    exact (writeSize_q_unchanged _ _ _ hfit _ hout).trans (h.outside _ hq)
  · intro k hk
    change (s.mem.writeSize .q _ _).readSize .q _ = _
    by_cases eq : k = n
    · subst k
      rw [← hword]
      rw [show ∀ (mem : Mem) (v : Val), (mem.writeSize .q (addr (frameSlot e.cpu n).toNat) v).readSize
          .q (addr (frameSlot e.cpu n).toNat) = v from ?_]
      intro mem v
      apply BitVec.eq_of_toNat_eq
      rw [readSize_q_u64At _ _ _ (fun _ => rfl) hfit]
      change readLE (fun q => (mem.writeN (addr (frameSlot e.cpu n).toNat) v 8).read q) _ 8 = _
      exact readLE_write8 mem (frameSlot e.cpu n).toNat v hfit
    · have hlt : k < n := by omega
      have hap := slotApart hlt hn hsp
      have hkfit := slotFits (by omega : k < 6) hsp
      have heq : (s.mem.writeSize .q (frameSlot e.cpu n) (e.cpu.regs.get registers[n]!)).readSize
          .q (frameSlot e.cpu k) = s.mem.readSize .q (frameSlot e.cpu k) := by
        apply BitVec.eq_of_toNat_eq
        have hkword : addr (frameSlot e.cpu k).toNat = frameSlot e.cpu k := by simp [addr]
        rw [← hkword]
        rw [readSize_q_u64At _ _ _ (fun _ => rfl) hkfit,
          readSize_q_u64At _ _ _ (fun _ => rfl) hkfit]
        unfold u64At
        apply readLE_congr
        intro j hj
        have hq : addr ((frameSlot e.cpu k).toNat + j) =
            addr (frameSlot e.cpu k).toNat + addr j := BitVec.ofNat_add _ _
        have hwithin := within_of_add hkfit hj
        rw [← hq] at hwithin
        have hout : ¬Within (frameSlot e.cpu n).toNat 8 (addr ((frameSlot e.cpu k).toNat + j)) := by
          unfold Apart at hap
          unfold Within at hwithin ⊢
          omega
        unfold byteAt
        rw [← hword]
        exact congrArg UInt8.ofBitVec (writeSize_q_unchanged s.mem _ (e.cpu.regs.get registers[n]!) hfit _ hout)
      rw [heq]
      exact h.slots k hlt
  · change (s.mem.writeSize .q _ _).readSize .q (e.cpu.regs.get .rsp) = _
    rw [← h.retSlot]
    apply readQwordCongr
    intro j hj
    have hout : ¬Within (frameSlot e.cpu n).toNat 8 (e.cpu.regs.get .rsp + addr j) := by
      unfold Within
      rw [slotToNat hn hsp]
      have htop := ha.2.stackFits.2
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [← hword]
    exact writeSize_q_unchanged _ _ _ hfit _ hout
  · exact h.live
  · exact h.direction
  · exact h.fp

theorem saveRegisters {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (n : Nat) (hn : n ≤ 6) :
    ∃ s, Traced e e.cpu (prologuePath e n) s (pushObservations e n) ∧ SavedPrefix e n s := by
  induction n with
  | zero =>
    refine ⟨e.cpu, ⟨.nil _, rfl⟩, ⟨fun _ _ => rfl, by simp, ?_, fun _ _ => rfl, ?_, rfl, ha.2.live, rfl, rfl⟩⟩
    · simpa [ha.1.offset, pushOffset] using ha.2.pc
    · intro k hk
      omega
  | succ n ih =>
    obtain ⟨s, hrun, hsave⟩ := ih (by omega)
    obtain ⟨t, nextRun, ht⟩ := saveStep ha (by omega) hsave
    refine ⟨t, ?_, ht⟩
    simp only [prologuePath, pushObservations, List.range_succ, List.map_append, List.map_singleton] at hrun ⊢
    rw [← hsave.pc]
    have hdepth : stackDepth e s = 8*(n+1) := by
      rw [stackDepthOf (by omega) hsave.rsp]
      omega
    have haccess : accessOf ⟨.push .q (.reg registers[n]!), pushLength n⟩ s =
        [⟨true, frameSlot e.cpu n, 8⟩] := by
      change [DataAccess.mk true (s.regs.get .rsp - 8) 8] = _
      rw [hsave.rsp]
      have he : e.cpu.regs.get .rsp - addr (8*n) - 8 = frameSlot e.cpu n := by
        unfold frameSlot
        rw [show 8*(n+1) = 8*n+8 by omega]
        change _ = e.cpu.regs.get .rsp - BitVec.ofNat 64 (8*n+8)
        rw [BitVec.ofNat_add]
        bv_omega
      rw [he]
    exact hrun.append (Traced.single nextRun hdepth haccess)

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Frame

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 6000000

abbrev reserve : Instr := sub64 .rsp (.imm 56) 4
abbrev release : Instr := add64 .rsp (.imm 56) 4

structure FrameReady (e : Env) (s : Cpu) : Prop where
  regs : ∀ q, q ≠ .rsp → s.regs.get q = e.cpu.regs.get q
  rsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 104
  pc : s.rip = e.base + 14
  outside : ∀ q, ¬stack e q → s.mem.read q = e.cpu.mem.read q
  slots : ∀ k < 6, s.mem.readSize .q (frameSlot e.cpu k) = e.cpu.regs.get registers[k]!
  retSlot : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)
  live : Live s
  direction : s.flags.df = e.cpu.flags.df
  fp : floatingState s = floatingState e.cpu

def prologueObservations (e : Env) : List Observation :=
  pushObservations e 6 ++ [(56,[])]

theorem allocateFrame {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) :
    ∃ s, Traced e e.cpu (prologuePath e 6 ++ [(e.base + 10, reserve)]) s (prologueObservations e) ∧ FrameReady e s := by
  obtain ⟨q, hr, hs⟩ := saveRegisters ha 6 (by decide)
  have hpc : q.rip = e.base + 10 := hs.pc
  have hc : instrAt a.preset 10 = some reserve := by cases a.preset <;> decide
  have hf := fetch ha.1 (loadedOfOutside ha hs.outside) hpc hc (by decide)
  have hn : Run e.fetch q [(q.rip, reserve)] (step reserve q) := .step hs.live hf (.nil _)
  have hobs : Traced e q [(e.base+10,reserve)] (step reserve q) [(56,[])] :=
    Traced.single (hpc ▸ hn) (stackDepthOf (by decide) hs.rsp) rfl
  refine ⟨step reserve q, hr.append hobs, ?_⟩
  rw [nextStepReserve q hs.live]
  constructor
  · intro g hg
    change (q.regs.set .rsp _).get g = _
    rw [regs_set_ne _ .rsp g hg.symm]
    exact hs.regs g hg
  · change (q.regs.set .rsp _).get .rsp = _
    rw [regs_set_same, hs.rsp]
    bv_omega
  · change q.rip + 4 = _
    rw [hpc]
    bv_omega
  · exact hs.outside
  · exact hs.slots
  · exact hs.retSlot
  · exact hs.live
  · exact hs.direction
  · exact hs.fp

def popOffset (n : Nat) : Nat := if n ≤ 4 then 125 + 2 * n else 129 + n
def popLength (n : Nat) : Nat := if n < 4 then 2 else 1
def popInst (n : Nat) : Instr := ⟨.pop .q (.reg registers[5 - n]!), popLength n⟩

structure Restoring (e : Env) (p : Preset) (n : Nat) (s : Cpu) : Prop where
  preserved : ∀ k < n, s.regs.get registers[5 - k]! = e.cpu.regs.get registers[5 - k]!
  rsp : s.regs.get .rsp = e.cpu.regs.get .rsp - addr (8 * (6 - n))
  pc : s.rip = e.base + addr (popOffset n)
  loaded : bytesLoaded (linkedBytes p) e.base s.mem
  slots : ∀ k < 6, s.mem.readSize .q (frameSlot e.cpu k) = e.cpu.regs.get registers[k]!
  retSlot : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)
  live : Live s
  direction : s.flags.df = e.cpu.flags.df
  fp : floatingState s = floatingState e.cpu

theorem popSame {n : Nat} (hn : n < 6) : registers[5 - n]! ≠ .rsp ∧ registers[5 - n]! ≠ .rax := by
  exact (show ∀ j : Fin 6, registers[5 - j.val]! ≠ .rsp ∧ registers[5 - j.val]! ≠ .rax by decide) ⟨n, hn⟩

theorem popDistinct {n k : Nat} (hn : n < 6) (hk : k < n) :
    registers[5 - n]! ≠ registers[5 - k]! := by
  exact (show ∀ u v : Fin 6, v < u → registers[5 - u.val]! ≠ registers[5 - v.val]! by decide)
    ⟨n, hn⟩ ⟨k, by omega⟩ hk

theorem popWidth {n : Nat} (hn : n < 6) : popOffset n + popLength n = popOffset (n + 1) := by
  exact (show ∀ j : Fin 6, popOffset j + popLength j = popOffset (j.val + 1) by decide) ⟨n, hn⟩

theorem popSlot {e : Env} {s : Cpu} {p : Preset} {n : Nat} (hn : n < 6) (h : Restoring e p n s) :
    s.regs.get .rsp = frameSlot e.cpu (5 - n) := by
  rw [h.rsp, frameSlot, show 6 - n = 5 - n + 1 by omega]

theorem popStep {e : Env} {s : Cpu} {p : Preset} {n : Nat} (hm : Match e p) (hn : n < 6)
    (h : Restoring e p n s) :
    ∃ t, Run e.fetch s [(e.base + addr (popOffset n), popInst n)] t ∧ Restoring e p (n+1) t ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax := by
  have hc : ∀ j : Fin 6, instrAt p (popOffset j) = some (popInst j) := by cases p <;> decide
  have hw : ∀ j : Fin 6, popOffset j + (popInst j).len ≤ 136 := by decide
  have hf := fetch hm h.loaded h.pc (hc ⟨n, hn⟩) (hw ⟨n, hn⟩)
  let t := step (popInst n) s
  have he : t = next
      (put (put s .rsp (s.regs.get .rsp + 8)) registers[5 - n]! (e.cpu.regs.get registers[5 - n]!))
      (popLength n) := by
    dsimp only [t, popInst]
    rw [nextStepPop s _ _ h.live, popSlot hn h, h.slots _ (by omega)]
  have hr : Run e.fetch s [(s.rip, popInst n)] t := .step h.live hf (.nil _)
  refine ⟨t, h.pc ▸ hr, ?_, ?_, ?_⟩
  · rw [he]
    constructor
    · intro k hk
      change ((s.regs.set .rsp _).set registers[5 - n]! _).get registers[5 - k]! = _
      by_cases hkn : k = n
      · subst k
        exact regs_set_same _ _ _
      · have hk' : k < n := by omega
        rw [regs_set_ne _ _ _ (popDistinct hn hk'), regs_set_ne _ .rsp _ (popSame (by omega : k < 6)).1.symm]
        exact h.preserved _ hk'
    · change ((s.regs.set .rsp _).set registers[5 - n]! _).get .rsp = _
      rw [regs_set_ne _ _ _ (popSame hn).1, regs_set_same, h.rsp]
      have hsub : 6 - n = 6 - (n + 1) + 1 := by omega
      rw [hsub]
      bv_omega
    · change s.rip + addr (popLength n) = _
      rw [h.pc, BitVec.add_assoc, ← BitVec.ofNat_add, popWidth hn]
    · exact h.loaded
    · exact h.slots
    · exact h.retSlot
    · exact h.live
    · exact h.direction
    · exact h.fp
  · rw [he]
  · rw [he]
    change ((s.regs.set .rsp _).set registers[5 - n]! _).get .rax = _
    rw [regs_set_ne _ _ _ (popSame hn).2, regs_set_ne _ .rsp _ (by decide)]

def popPath (e : Env) (n k : Nat) : List (Val × Instr) :=
  (List.range k).map fun j => (e.base + addr (popOffset (n + j)), popInst (n + j))

def popObservations (e : Env) (n k : Nat) : List Observation :=
  (List.range k).map fun j => (8*(6-(n+j))+8, [⟨false, frameSlot e.cpu (5-(n+j)), 8⟩])

theorem restoreNext {e : Env} {s : Cpu} {p : Preset} {n : Nat} (hm : Match e p)
    (k : Nat) (hcount : n + k ≤ 6) (h : Restoring e p n s) :
    ∃ t, Traced e s (popPath e n k) t (popObservations e n k) ∧ Restoring e p (n+k) t ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax := by
  induction k with
  | zero => exact ⟨s, ⟨.nil _, rfl⟩, by simpa only [Nat.add_zero] using h, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨t, hr, ht, hmem, hstat⟩ := ih (by omega)
    obtain ⟨q, hp, hq, hmq, hsq⟩ := popStep hm (by omega) ht
    refine ⟨q, ?_, hq, hmq.trans hmem, hsq.trans hstat⟩
    simp only [popPath, popObservations, List.range_succ, List.map_append, List.map_singleton]
    have hdepth := stackDepthOf (by omega) ht.rsp
    have haccess : accessOf (popInst (n+k)) t = [⟨false, frameSlot e.cpu (5-(n+k)),8⟩] := by
      change [DataAccess.mk false (t.regs.get .rsp) 8] = _
      rw [popSlot (by omega) ht]
    exact hr.append (Traced.single hp hdepth haccess)

theorem finishReturn {e : Env} {s : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : Restoring e a.preset 6 s) :
    ∃ f, Run e.fetch s [(e.base + 135, sizeReturn)] f ∧
      machine.returned e f ∧ f.mem = s.mem ∧ f.regs.get .rax = s.regs.get .rax := by
  have hc : instrAt a.preset 135 = some sizeReturn := by cases a.preset <;> decide
  have hpc : s.rip = e.base + 135 := h.pc
  have hf := fetch ha.1 h.loaded hpc hc (by decide)
  have hsp : s.regs.get .rsp = e.cpu.regs.get .rsp := by simpa using h.rsp
  have hm := ha.2.returnCanonical
  have hf_canonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by
    rwa [hsp, h.retSlot]
  let f := step sizeReturn s
  have hr : Run e.fetch s [(s.rip, sizeReturn)] f := .step h.live hf (.nil _)
  refine ⟨f, hpc ▸ hr, ?_⟩
  dsimp only [f]
  rw [nextStepReturn s h.live hf_canonical]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, h.fp⟩, rfl, ?_⟩
  · change s.mem.readSize .q (s.regs.get .rsp) = _
    rw [hsp, h.retSlot]
  · change (s.regs.set .rsp _).get .rsp = _
    rw [regs_set_same, hsp]
  · intro g hg
    have hreg : ∀ g ∈ sysvCalleeSaved, ∃ k : Fin 6, g = registers[5 - k.val]! := by decide
    obtain ⟨k, rfl⟩ := hreg g hg
    change (s.regs.set .rsp _).get registers[5 - k.val]! = _
    rw [regs_set_ne _ .rsp _ (popSame k.isLt).1.symm]
    exact h.preserved k.val k.isLt
  · exact h.direction.trans ha.2.direction
  · exact regs_set_ne _ .rsp _ (by decide) _

structure EpilogueReady (e : Env) (p : Preset) (s : Cpu) : Prop where
  rsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 104
  pc : s.rip = e.base + 121
  loaded : bytesLoaded (linkedBytes p) e.base s.mem
  slots : ∀ k < 6, s.mem.readSize .q (frameSlot e.cpu k) = e.cpu.regs.get registers[k]!
  retSlot : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)
  live : Live s
  direction : s.flags.df = e.cpu.flags.df
  fp : floatingState s = floatingState e.cpu

def epiloguePath (e : Env) : List (Val × Instr) :=
  [(e.base + 121, release)] ++ popPath e 0 6 ++ [(e.base + 135, sizeReturn)]

def epilogueObservations (e : Env) : List Observation :=
  [(112,[])] ++ popObservations e 0 6 ++ [(8,[⟨false,e.cpu.regs.get .rsp,8⟩])]

theorem restoreFrame {e : Env} {s : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : EpilogueReady e a.preset s) :
    ∃ f, Traced e s (epiloguePath e) f (epilogueObservations e) ∧
      machine.returned e f ∧ f.mem = s.mem ∧ f.regs.get .rax = s.regs.get .rax := by
  have hc : instrAt a.preset 121 = some release := by cases a.preset <;> decide
  have hf := fetch ha.1 h.loaded h.pc hc (by decide)
  let t := step release s
  have hstep : t = afterSum s .rsp 56 4 := nextStepRelease s h.live
  have hr : Run e.fetch s [(s.rip, release)] t := .step h.live hf (.nil _)
  have ht : Restoring e a.preset 0 t := by
    rw [hstep]
    constructor
    · omega
    · change (s.regs.set .rsp _).get .rsp = _
      rw [regs_set_same, h.rsp]
      bv_omega
    · change s.rip + 4 = e.base + 125
      rw [h.pc]
      bv_omega
    · exact h.loaded
    · exact h.slots
    · exact h.retSlot
    · exact h.live
    · exact h.direction
    · exact h.fp
  have htm : t.mem = s.mem := by rw [hstep]; rfl
  have hts : t.regs.get .rax = s.regs.get .rax := by
    rw [hstep]
    exact regs_set_ne _ .rsp _ (by decide) _
  obtain ⟨u, hu, htu, hum, hus⟩ := restoreNext ha.1 6 (by decide) ht
  obtain ⟨f, hf, hrtn, hfm, hfs⟩ := finishReturn ha htu
  have hstart : Run e.fetch s [(e.base + 121, release)] t := h.pc ▸ hr
  have hdepth : stackDepth e u = 8 := stackDepthOf (n := 0) (by decide) htu.rsp
  have hlast : accessOf sizeReturn u = [⟨false,e.cpu.regs.get .rsp,8⟩] := by
    change [DataAccess.mk false (u.regs.get .rsp) 8] = _
    rw [show u.regs.get .rsp = e.cpu.regs.get .rsp by simpa using htu.rsp]
  have hs := Traced.single hstart (fullDepth h.rsp) rfl
  exact ⟨f, (hs.append hu).append (Traced.single hf hdepth hlast),
    hrtn, hfm.trans (hum.trans htm), hfs.trans (hus.trans hts)⟩

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

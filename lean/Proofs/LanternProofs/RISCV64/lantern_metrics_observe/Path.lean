import LanternProofs.RISCV64.lantern_metrics_observe.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false


theorem wordIn {a : Nat} {i : Nat} (hf : Fits a 8) (hi : i < 8) : Within a 8 (addr a + addr i) := by
  simpa only [Nat.add_zero] using addr_within_sub hf (off := 0) (by decide) hi

theorem ramOfBytes (a : Nat) (hf : Fits a 8) (h : ∀ p, Within a 8 p → RAMWindow p 1) :
    RAMWindow (addr a) 8 := by
  have hlo := h _ (by simpa only [BitVec.add_zero] using wordIn hf (i := 0) (by decide))
  have hhi := h _ (wordIn hf (i := 7) (by decide))
  have hh : (addr a + addr 7).toNat = (addr a).toNat + 7 := by
    unfold Fits at hf
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hlo.1, by have h' := hhi.2; rw [hh] at h'; omega⟩

variable {r : Relocated} {canRead : Addr → Nat → Bool}

theorem keepImage {b a : Addr} {m : Memory} (h : Placed r canRead b m)
    (ha : Fits a.toNat 8) (v : Addr)
    (hd : ∀ q, Within a.toNat 8 q → ¬Within b.toNat 96 q) :
    Placed r canRead b (store64Mem m a v) := by
  refine ⟨h.window, h.aligned, (fun j hj => ?_), h.mapped⟩
  have haddr : addr a.toNat = a := by simp [addr]
  rw [← haddr, store64Mem_outside _ _ _ ha _ ?_, h.loaded j hj]
  intro hda
  have hcode := pcNat h hj
  exact hd _ hda (by unfold Within; rw [hcode]; omega)

theorem advanceAt {s : CPU} {base : Addr} {i : Nat} (h : s.pc = base + addr i) (n : Nat) :
    (cpuAdvance s n).pc = base + addr (i + n) := by rw [cpuAdvance_pc, h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem putOther (s : CPU) (bytes : Nat) (rd r : Reg) (v : Addr) (h : r ≠ rd) :
    (cpuPut (cpuAdvance s bytes) rd v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr : r = 0
  · subst r; rfl
  · have hz : r ≠ 0#5 := hr
    simp [hz, h]

theorem putSelf (s : CPU) (bytes : Nat) (rd : Reg) (v : Addr) (h : rd ≠ 0) :
    (cpuPut (cpuAdvance s bytes) rd v).reg rd = v := by
  have hz : rd ≠ 0#5 := h
  rw [cpuPut_reg]
  simp [hz]

structure Cursor (canRead : Addr → Nat → Bool) (base : Addr) (off : Nat) where
  m : SailMachine
  s : CPU
  board : ScalarBoard m
  agree : Agrees canRead m s
  placed : Placed r canRead base s.mem
  pc : s.pc = base + addr off

structure Transition {base : Addr} {off off' : Nat}
    (cur : Cursor (r := r) canRead base off) (i : instruction) where
  next : Cursor (r := r) canRead base off'
  cpu : next.s = cpuStep cur.s i
  retired : stepScalar.run cur.m = .ok (some i) next.m
  system : SystemRegistersAgree cur.m next.m

theorem transition16 {b : Addr} {o o' : Nat} (cur : Cursor (r := r) canRead b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 2 ≤ 96) (hw : o + 4 ≤ 96 ∨ o % 4 = 2)
    (wide : isRVC (half r o) = true) (hd : (ext_decode_compressed (half r o)).run cur.m = .ok i cur.m) (rt : Retired canRead cur.m cur.s 2 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed r canRead b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step16 cur.agree cur.board cur.placed o he hr cur.pc hw i wide hd hret, hsys⟩⟩

theorem transition32 {b : Addr} {o o' : Nat} (cur : Cursor (r := r) canRead b o) (i : instruction)
    (he : o % 2 = 0) (hr : o + 4 ≤ 96) (wide : isRVC (half r o) = false)
    (hd : (ext_decode (word r o)).run cur.m = .ok i cur.m) (rt : Retired canRead cur.m cur.s 4 i)
    (hp : (cpuStep cur.s i).pc = b + addr o') (hm : Placed r canRead b (cpuStep cur.s i).mem) :
    Nonempty (Transition (off' := o') cur i) := by
  obtain ⟨m, hret, hb, ha, hsys⟩ := rt
  exact ⟨⟨⟨m, cpuStep cur.s i, hb, ha, hm, hp⟩, rfl,
    step32 cur.agree cur.board cur.placed o he hr cur.pc i wide hd hret, hsys⟩⟩

theorem chain {b : Addr} {o o' : Nat} {c : Cursor (r := r) canRead b o} {i : instruction}
    (t : Transition (off' := o') c i) (hn : isRetIns i = false) {mf sf es}
    (hs : SailWalk canRead t.next.m t.next.s mf sf es)
    {ev : Event} (he : ⟨c.s.pc, c.s.reg 2, accesses c.s i, none⟩ = ev) :
    SailWalk canRead c.m c.s mf sf (ev :: es) := by
  rw [← he]
  exact .step hn t.retired t.cpu t.next.agree hs


abbrev readEvent (q : Addr) (n : Nat := 8) : DataAccess := ⟨false, q, n⟩
abbrev writeEvent (q : Addr) (n : Nat := 8) : DataAccess := ⟨true, q, n⟩

def event (e : Env) (off : Nat) (data : List DataAccess := []) : Event :=
  ⟨e.base + addr off, e.cpu.reg 2, data, none⟩

def initTrace (e : Env) (a : Args) : List Event := [
  event e 0 [readEvent (addr a.selector)], event e 2 [readEvent (addr a.value)],
  event e 4 [readEvent (addr a.histogram)], event e 8,
  event e 10 [writeEvent (addr a.histogram)], event e 14 [readEvent (addr (a.histogram + 8))],
  event e 18, event e 20 [writeEvent (addr (a.histogram + 8))]]

def setupTrace (e : Env) (a : Args) : List Event := [
  event e 24, event e 28, event e 32, event e 36, event e 38 [readEvent (addr (descriptor a)) 4],
  event e 42 [readEvent (addr (descriptor a + 8)) 4], event e 46, event e 50, event e 54,
  event e 56, event e 58]

def scanTrace (e : Env) (a : Args) (i : Nat) : List Event :=
  [event e 60, event e 64 [readEvent (addr (limit a i))], event e 68,
    event e 72, event e 74, event e 76]

def stopTrace (e : Env) (m : Memory) (a : Args) : List Event :=
  [event e 60] ++ if chosen m a = a.boundSet.count then []
  else [event e 64 [readEvent (addr (limit a (chosen m a)))], event e 68]

def finishTrace (e : Env) (m : Memory) (a : Args) : List Event :=
  let p := addr (bucketAddress a (chosen m a))
  [event e 78, event e 80, event e 82 [readEvent p], event e 86, event e 88 [writeEvent p],
    event e 92, event e 94]

def events (e : Env) (m : Memory) (a : Args) : List Event :=
  initTrace e a ++ setupTrace e a ++ ((List.range (chosen m a)).flatMap fun i => scanTrace e a i) ++
    stopTrace e m a ++ finishTrace e m a

structure Prefix {base : Addr} {o o' : Nat} (c : Cursor (r := r) canRead base o)
    (d : Cursor (r := r) canRead base o') (trace : List Event) : Prop where
  extend : ∀ {mf sf es}, SailWalk canRead d.m d.s mf sf es →
    SailWalk canRead c.m c.s mf sf (trace ++ es)
  system : SystemRegistersAgree c.m d.m

theorem Prefix.nil {base : Addr} {o : Nat} (c : Cursor (r := r) canRead base o) :
    Prefix c c [] := ⟨fun h => h, fun _ _ => rfl⟩

theorem Prefix.append {base : Addr} {o o' o'' : Nat} {c : Cursor (r := r) canRead base o}
    {d : Cursor (r := r) canRead base o'} {f : Cursor (r := r) canRead base o''}
    {xs ys : List Event} (h : Prefix c d xs) (g : Prefix d f ys) :
    Prefix c f (xs ++ ys) := by
  refine ⟨fun ht => ?_, h.system.trans g.system⟩
  rw [List.append_assoc]
  exact h.extend (g.extend ht)

theorem Prefix.one {e : Env} {off off' : Nat} {c : Cursor (r := r) canRead e.base off} {i : instruction}
    (t : Transition (off' := off') c i) (hn : isRetIns i = false) (hsp : c.s.reg 2 = e.cpu.reg 2)
    (data : List DataAccess) (ha : accesses c.s i = data) :
    Prefix c t.next [event e off data] := by
  refine ⟨fun hs => chain t hn hs ?_, t.system⟩
  simp only [event, c.pc, hsp, ha]

theorem cursorEntry {e : Env} {m : Memory} {a : Args} (hm : Match e a r)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m) :
    ∃ c : Cursor (r := r) e.canRead e.base 0, c.s = e.cpu ∧ c.m = e.sail := by
  have hpc : e.cpu.pc = e.base + addr 0 := by rw [ha.pc, hm.offset]
  have hv : StateAgrees e.canRead e.sail e.cpu := hm.view ▸ ha.view
  exact ⟨⟨e.sail, e.cpu, hm.board ▸ ha.board, hv, placedOf hm ha, hpc⟩, rfl, rfl⟩

theorem addAt (a b : Nat) : addr a + addr b = addr (a + b) := (BitVec.ofNat_add ..).symm

theorem ramWindow {r : Relocated} {e : Env} {m : Memory} {a : Args} (hm : Match e a r)
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m) {q n : Nat}
    (hf : Fits q n) (hn : n > 0) (hr : ∀ p, Within q n p → readable m a p) :
    RAMWindow (addr q) n := by
  have h0 := hm.dataRAM _ (ha.readPerm _ (hr _ (byte_within hf (i := 0) hn)))
  have hz := hm.dataRAM _ (ha.readPerm _ (hr _ (byte_within hf (i := n - 1) (by omega))))
  rw [Nat.add_zero] at h0
  have hb : (addr (q + (n - 1))).toNat = (addr q).toNat + (n - 1) := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show q + (n - 1) < 2 ^ 64 by omega)]
  exact ⟨h0.1, by have h' := hz.2; rw [hb] at h'; omega⟩

theorem accessSpan {e : Env} {m : Memory} {a : Args}
    (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m) {q n : Nat}
    (hf : Fits q n) (hr : ∀ p, Within q n p → readable m a p) :
    canReadSpan e.canRead (addr q) n = true := by
  apply bytePermissions
  intro j hj
  rw [addAt]
  exact ha.readPerm _ (hr _ (byte_within hf hj))

theorem wordWrite (m : Memory) (p : Nat) (v : UInt64) (hf : Fits p 8) :
    WordWrite m (store64Mem m (addr p) v.toBitVec) p v := by
  refine ⟨?_, store64Mem_outside m p v.toBitVec hf⟩
  exact u64At_store64Mem m p v.toBitVec hf

end Lantern.Proofs.RISCV64.lantern_metrics_observe

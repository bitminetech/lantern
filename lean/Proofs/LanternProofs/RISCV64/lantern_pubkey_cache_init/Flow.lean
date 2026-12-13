import LanternProofs.RISCV64.lantern_pubkey_cache_init.Retire
import LanternProofs.RISCV64.lantern_pubkey_cache_size.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Reference.PubkeyCacheSize (exactSize)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open lantern_pubkey_cache_size (advanceAt putSelf putOther wordIn ramOfBytes bytePermissions)

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {canRead : Addr → Nat → Bool}

structure Cursor (canRead : Addr → Nat → Bool) (p : Preset) (base : Addr) (off : Nat) where
  m : SailMachine
  s : CPU
  board : ScalarBoard m
  agree : StateAgrees canRead m s
  placed : Placed canRead p base s.mem
  pc : s.pc = base + addr off

def Cursor.atIndex {p : Preset} {b : Addr} {i j : Nat}
    (c : Cursor canRead p b i) (h : i = j) : Cursor canRead p b j := h ▸ c

theorem Cursor.atIndex_cpu {p : Preset} {b : Addr} {i j : Nat}
    (c : Cursor canRead p b i) (h : i = j) : (c.atIndex h).s = c.s := by
  subst j
  rfl

structure Transition {p : Preset} {base : Addr} {off off' : Nat}
    (cur : Cursor canRead p base off) (i : instruction) where
  next : Cursor canRead p base off'
  cpu : next.s = cpuStep cur.s i
  retired : stepScalar.run cur.m = .ok (some i) next.m
  system : SystemRegistersAgree cur.m next.m

def event (s : CPU) (i : instruction) : Event := ⟨s.pc, s.reg 2, accesses s i, none⟩

def plain (e : Env) (off : Nat) (access : List DataAccess := []) : Event :=
  ⟨e.base + addr off, e.cpu.reg 2, access, none⟩

structure Segment {p : Preset} {base : Addr} {off off' : Nat}
    (c : Cursor canRead p base off) (d : Cursor canRead p base off') (obs : List Event) : Prop where
  system : SystemRegistersAgree c.m d.m
  extend : ∀ {mf sf tail}, SailWalk canRead d.m d.s mf sf tail → SailWalk canRead c.m c.s mf sf (obs ++ tail)

theorem Segment.rebaseStart {p : Preset} {b : Addr} {i j k : Nat}
    {c : Cursor canRead p b i} {d : Cursor canRead p b k} {obs : List Event}
    (h : i = j) (t : Segment (c.atIndex h) d obs) : Segment c d obs := by
  subst j
  exact t

theorem Segment.append {p : Preset} {base : Addr} {o₁ o₂ o₃ : Nat}
    {c : Cursor canRead p base o₁} {d : Cursor canRead p base o₂} {f : Cursor canRead p base o₃}
    {xs ys : List Event} (a : Segment c d xs) (b : Segment d f ys) : Segment c f (xs ++ ys) := by
  refine ⟨a.system.trans b.system, ?_⟩
  intro mf sf tail h
  simpa only [List.append_assoc] using a.extend (b.extend h)

theorem eventAt {e : Env} {p : Preset} {off : Nat}
    (c : Cursor canRead p e.base off) (ins : instruction) (hsp : c.s.reg 2 = e.cpu.reg 2)
    {access : List DataAccess} (h : accesses c.s ins = access) :
    event c.s ins = plain e off access := by
  unfold event plain
  rw [c.pc, hsp, h]

theorem enter {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a) :
    ∃ c : Cursor e.canRead a.preset e.base 0, c.m = e.sail ∧ c.s = e.cpu := by
  have pc : e.cpu.pc = e.base + addr 0 := by rw [ha.2.pc, ha.1.entryOffset]
  exact ⟨⟨e.sail, e.cpu, ha.1.board ▸ ha.2.board, ha.1.view ▸ ha.2.view,
    ha.1.placed ▸ ha.2.placed, pc⟩, rfl, rfl⟩

theorem takeStep {p : Preset} {base : Addr} {off off' : Nat} (c : Cursor canRead p base off)
    (i : Fin 42) (hoff : off = 4 * i.val) {ins : instruction}
    (lookup : (instructions p)[i.val]! = ins)
    (ht : Retired canRead c.m c.s 4 ins)
    (hp : (cpuStep c.s ins).pc = base + addr off')
    (hm : Placed canRead p base (cpuStep c.s ins).mem) :
    Nonempty (Transition (off' := off') c ins) := by
  obtain ⟨m', hret, hb, ha, hs⟩ := ht
  have hpc : c.s.pc = base + addr (4 * i.val) := by rw [← hoff]; exact c.pc
  have hstep := stepHere c.agree c.board c.placed i hpc (lookup.symm ▸ hret)
  exact ⟨⟨⟨m', cpuStep c.s ins, hb, ha, hm, hp⟩, rfl, by rwa [lookup] at hstep, hs⟩⟩

theorem noJump {p : Preset} {base : Addr} {off : Nat} (c : Cursor canRead p base off)
    (i : Fin 42) (hoff : off = 4 * i.val) {ins : instruction}
    (lookup : (instructions p)[i.val]! = ins) (ht : Retired canRead c.m c.s 4 ins)
    (hpc : (cpuStep c.s ins).pc = (cpuAdvance c.s 4).pc)
    (hmem : (cpuStep c.s ins).mem = c.s.mem) :
    Nonempty (Transition (off' := off + 4) c ins) := by
  exact takeStep c i hoff lookup ht (hpc.trans (advanceAt c.pc 4)) (hmem.symm ▸ c.placed)

theorem Transition.segment {p : Preset} {base : Addr} {o o' : Nat}
    {c : Cursor canRead p base o} {ins : instruction}
    (t : Transition (off' := o') c ins) (hn : isRetIns ins = false)
    {ev : Event} (he : event c.s ins = ev) : Segment c t.next [ev] := by
  refine ⟨t.system, ?_⟩
  intro mf sf tail h
  rw [List.singleton_append, ← he]
  exact .step hn t.retired t.cpu t.next.agree h

def branchState (s : CPU) (taken : Prop) [Decidable taken] (offset : BitVec 13) : CPU :=
  if taken then { s with pc := s.pc + offset.signExtend 64 } else cpuAdvance s 4

theorem branchState_mem (s : CPU) (taken : Prop) [Decidable taken] (offset : BitVec 13) :
    (branchState s taken offset).mem = s.mem := by
  unfold branchState
  split <;> rfl

theorem branchState_reg (s : CPU) (taken : Prop) [Decidable taken] (offset : BitVec 13) (r : Reg) :
    (branchState s taken offset).reg r = s.reg r := by
  unfold branchState
  split <;> rfl

theorem wordNat {base : Nat} (hf : Fits base 8) : (addr base).toNat = base := by
  unfold Fits at hf
  exact Nat.mod_eq_of_lt (by omega)

theorem branchAlign {p : Preset} {base : Addr} {off : Nat} (c : Cursor canRead p base off)
    (hOff : off < 168) (hEven : off % 2 = 0) (delta : BitVec 13)
    (hd : (delta.signExtend 64).toNat % 2 = 0) :
    Sail.BitVec.access (c.s.pc + delta.signExtend 64) 0 = 0#1 := by
  have hbase := c.placed.aligned
  have hn : c.s.pc.toNat % 2 = 0 := by rw [c.pc, pcNat c.placed hOff]; omega
  have he : (c.s.pc + delta.signExtend 64).toNat % 2 = 0 := by
    rw [BitVec.toNat_add]
    omega
  have access0 {a : Addr} (h : a.toNat % 2 = 0) : Sail.BitVec.access a 0 = 0#1 := by
    have h0 : a[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      simp [h]
    simp [Sail.BitVec.access, h0]
  exact access0 he

theorem readWord {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a)
    {base : Nat} (hf : Fits base 8) (hr : ∀ p, Within base 8 p → readable m a p) :
    RAMWindow (addr base) 8 ∧ canReadSpan e.canRead (addr base) 8 = true := by
  have each (p : Reference.Address) (hw : Within base 8 p) := ha.2.readPerm p (hr p hw)
  exact ⟨ramOfBytes base hf (fun p hp => ha.1.dataRAM p (each p hp)),
    bytePermissions (fun j hj => each _ (wordIn hf hj))⟩

theorem exactStore (m : Reference.Memory) (base value : Nat)
    (hf : Fits base 8) (hv : value < 2 ^ 64) :
    store64Mem m (addr base) (addr value) = storeWord m base value := by
  funext q
  by_cases h : Within base 8 q
  · have hi : q.toNat - base < 8 := by unfold Within at h; omega
    have hq : addr (base + (q.toNat - base)) = q := by
      rw [Nat.add_sub_of_le h.1]
      exact BitVec.ofNat_toNat _ _
    have rd := store64Mem_byte m base (addr value) hf (q.toNat - base) hi
    rw [hq] at rd
    rw [rd, storeWord, ite_eq_left h]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ (8 * (q.toNat - base)) = 256 ^ (q.toNat - base) by
      rw [Nat.pow_mul]]
    rfl
  · rw [store64Mem_outside _ _ _ hf _ h, storeWord, ite_eq_right h]

theorem writeWord {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a) (he : Entry m a)
    {w : WordWrite} (n : Nat) (hn : exactSize a.preset n ≤ a.extent)
    (hw : w ∈ fixedWrites a.preset n ++ entryWrites a.preset n) :
    Fits (a.cache + w.1) 8 ∧ RAMWindow (addr (a.cache + w.1)) 8 ∧
      (addr (a.cache + w.1)).toNat % 8 = 0 ∧
      ∀ q, Within (a.cache + w.1) 8 q → writable m a q := by
  have ok := wordWithin hn (base := a.cache) hw
  have hf : Fits (a.cache + w.1) 8 := by
    have hfit := he.cacheFit
    have hs := ok.2.2.1
    unfold Fits at *
    omega
  have hram := ramOfBytes _ hf (fun p hp => ha.1.dataRAM p (ha.2.writePerm p (ok.2.2.2 p hp)).1)
  have hal := he.cacheAlign
  have hw := ok.1
  exact ⟨hf, hram, by rw [wordNat hf]; omega, ok.2.2.2⟩

theorem keepImage {p : Preset} {b : Addr} {m : Reference.Memory} (h : Placed canRead p b m)
    {base : Nat} (hf : Fits base 8) (v : Addr)
    (hd : ∀ q, Within base 8 q → ¬Within b.toNat 168 q) :
    Placed canRead p b (store64Mem m (addr base) v) := by
  refine ⟨h.window, h.aligned, (fun j hj => ?_), h.mapped⟩
  rw [store64Mem_outside _ _ _ hf _ ?_, h.loaded j hj]
  intro hda
  exact hd _ hda (by unfold Within; rw [pcNat h hj]; omega)

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

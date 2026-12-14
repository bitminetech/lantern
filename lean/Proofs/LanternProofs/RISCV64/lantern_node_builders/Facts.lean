import LanternProofs.RISCV64.lantern_node_builders.Steps
import LanternReference.SaturatingSub

namespace Lantern.Proofs.RISCV64.lantern_node_builders

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

structure Match (e : Env) (a : Args) : Prop where
  size : e.textBytes = fetchBytes a.preset a.fork
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = CodePlaced a.preset a.fork e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat (fetchBytes a.preset a.fork) q → e.canRead q 1 = true)
  permittedRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

theorem hasGloas {f : Fork} (h : hasBuilders f = true) : f = .gloas := by cases f <;> simp_all [hasBuilders_eq]

theorem textLeFetch (p : Preset) (f : Fork) : textBytes p f ≤ fetchBytes p f := by
  unfold textBytes fetchBytes
  omega

theorem activeFits {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    (h : hasBuilders a.fork = true) : buildersRef a.preset + 16 ≤ a.stateBytes := by
  have hf := he.fixedFits
  rw [hasGloas h] at hf
  exact Nat.le_trans (buildersRef_bound _) hf

theorem stateWordAllowed {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    (h : hasBuilders a.fork = true) {j k : Nat} (hj : j ≤ 8) (hk : k < 8) :
    readable m a (addr (a.state + buildersRef a.preset + j) + addr k) := by
  unfold readable
  have hh := activeFits he h
  simpa only [Nat.add_assoc] using addr_within_sub he.stateFits
    (off := buildersRef a.preset + j) (by omega : buildersRef a.preset + j + 8 ≤ a.stateBytes) hk

theorem outputWordAllowed {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    {j k : Nat} (hj : j ≤ 16) (hk : k < 8) : writable m a (addr (a.out + j) + addr k) := by
  exact addr_within_sub he.outFits (off := j) (by unfold outBytes; omega) hk

theorem subFits {a n i len : Nat} (ha : Fits a n) (h : i + len ≤ n) : Fits (a + i) len := by
  unfold Fits at *
  omega

theorem outputFits {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a) {j : Nat}
    (hj : j ≤ 16) : Fits (a.out + j) 8 := subFits he.outFits (by unfold outBytes; omega)

theorem ramOfWord (a : Nat) (hf : Fits a 8) (h : ∀ j < 8, RAMWindow (addr a + addr j) 1) :
    RAMWindow (addr a) 8 := by
  have lo := h 0 (by decide)
  have hi := h 7 (by decide)
  have hh : (addr a + addr 7).toNat = (addr a).toNat + 7 := by
    unfold Fits at hf
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · simpa only [BitVec.add_zero] using lo.1
  · have hhi := hi.2
    rw [hh] at hhi
    omega

theorem codePreserved {e : Env} {a : Args} {m mem : Lantern.Reference.Memory} (he : Entry m a)
    (hm : Match e a) (ha : admitted e m a) (hc : CodePlaced a.preset a.fork e.base mem)
    (j : Nat) (hj : j ≤ 16) (v : Addr) :
    CodePlaced a.preset a.fork e.base (store64Mem mem (addr (a.out + j)) v) := by
  refine ⟨hc.1, hc.2.1, fun i hi => ?_⟩
  have hw : Within e.base.toNat e.textBytes (e.base + addr i) := by
    have hle := textLeFetch a.preset a.fork
    have hfit := hc.1.noWrap
    unfold Within
    rw [hm.size, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [store64Mem_outside _ _ _ (outputFits he hj) _ ?_, hc.2.2 i hi]
  intro hap
  apply ha.2.dataApart _ _ hw
  change Within a.out outBytes (e.base + addr i)
  change Within (a.out+j) 8 (e.base + addr i) at hap
  unfold Within at *
  unfold outBytes
  omega

theorem addrAligned {base : Nat} (hf : Fits base 8) (ha : base % 8 = 0) : (addr base).toNat % 8 = 0 := by
  unfold Fits at hf
  change (BitVec.ofNat 64 base).toNat % 8 = 0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2^64)]
  exact ha

theorem readWord {e : Env} {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    (hd : admitted e m a) (active : hasBuilders a.fork = true) {j : Nat} (hj : j ≤ 8)
    (hal : j % 8 = 0) :
    let start := addr (a.state + buildersRef a.preset + j)
    RAMWindow start 8 ∧ start.toNat % 8 = 0 ∧ canReadSpan e.canRead start 8 = true := by
  intro start
  have hf : Fits (a.state + buildersRef a.preset + j) 8 :=
    by
      rw [Nat.add_assoc]
      exact subFits he.stateFits (by have := activeFits he active; omega)
  have can (k : Nat) (hk : k < 8) : e.canRead (start + addr k) 1 = true :=
    hd.2.readPerm _ (stateWordAllowed he active hj hk)
  refine ⟨ramOfWord _ hf (fun k hk => hd.1.permittedRAM _ (can k hk)), ?_, canReadSpan_of_all _ _ can⟩
  apply addrAligned hf
  have hst := he.stateAligned
  have hb := buildersRef_aligned a.preset
  omega

theorem writeWord {e : Env} {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    (hd : admitted e m a) {j : Nat} (hj : j ≤ 16) (hal : j % 8 = 0) :
    let start := addr (a.out + j)
    RAMWindow start 8 ∧ start.toNat % 8 = 0 := by
  intro start
  have hf := outputFits he hj
  refine ⟨ramOfWord _ hf (fun k hk => hd.1.permittedRAM _ (hd.2.writePerm _ (outputWordAllowed he hj hk)).1),
    addrAligned hf ?_⟩
  have ho := he.outAligned
  omega

def Preserved (e : Env) (s : CPU) : Prop :=
  ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 10#5 → r ≠ 17#5 → s.reg r = e.cpu.reg r

theorem putOther (s : CPU) (bytes : Nat) (dst r : Reg) (v : Addr) (h : r ≠ dst) :
    (cpuPut (cpuAdvance s bytes) dst v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr : r = 0#5
  · subst r
    rfl
  · simp [hr, h]

theorem putSelf (s : CPU) (bytes : Nat) (dst : Reg) (v : Addr) (h : dst ≠ 0#5) :
    (cpuPut (cpuAdvance s bytes) dst v).reg dst = v := by
  rw [cpuPut_reg]
  simp [h]

theorem Preserved.put {e : Env} {s : CPU} (h : Preserved e s) (n : Nat) (rd : Reg) (v : Addr)
    (hr : rd = 5 ∨ rd = 6 ∨ rd = 10 ∨ rd = 17) :
    Preserved e (cpuPut (cpuAdvance s n) rd v) := by
  intro r h5 h6 h10 h17
  rw [putOther _ _ _ _ _ (by rcases hr with rfl | rfl | rfl | rfl <;> assumption)]
  exact h _ h5 h6 h10 h17

theorem Preserved.sp {e : Env} {s : CPU} (h : Preserved e s) : s.reg 2#5 = e.cpu.reg 2#5 :=
  h _ (by decide) (by decide) (by decide) (by decide)

theorem Preserved.ra {e : Env} {s : CPU} (h : Preserved e s) : s.reg 1#5 = e.cpu.reg 1#5 :=
  h _ (by decide) (by decide) (by decide) (by decide)

theorem Preserved.out {e : Env} {s : CPU} {a : Args} {m : Lantern.Reference.Memory}
    (h : Preserved e s) (ha : admitted e m a) : s.reg 11#5 = addr a.out :=
  (h _ (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argRegs 1 (by change 1 < 2; decide))

theorem Preserved.lp64d {e : Env} {s : CPU} (h : Preserved e s) :
    ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
  intro r hr
  apply h
  all_goals
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem addrAdvance {s : CPU} {base : Addr} {i : Nat} (h : s.pc = base + addr i) (n : Nat) :
    (cpuAdvance s n).pc = base + addr (i + n) := by
  change s.pc + addr n = base + addr (i + n)
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add]

structure Cursor (e : Env) (a : Args) (i : Nat) where
  sail : SailMachine
  cpu : CPU
  board : ScalarBoard sail
  agrees : StateAgrees e.canRead sail cpu
  code : CodePlaced a.preset a.fork e.base cpu.mem
  pc : cpu.pc = e.base + addr i
  preserved : Preserved e cpu

def row (e : Env) (off : Nat) (ac : List DataAccess := []) : Event :=
  ⟨e.base + addr off, e.cpu.reg 2, ac, none⟩

structure Segment {e : Env} {a : Args} {i j : Nat}
    (s : Cursor e a i) (evs : List Event) (t : Cursor e a j) : Prop where
  walk : ∀ m s' tail, SailWalk e.canRead t.sail t.cpu m s' tail →
    SailWalk e.canRead s.sail s.cpu m s' (evs ++ tail)
  sys : SystemRegistersAgree s.sail t.sail

theorem Segment.append {e : Env} {a : Args} {i j k : Nat} {s : Cursor e a i}
    {t : Cursor e a j} {u : Cursor e a k} {es et : List Event}
    (x : Segment s es t) (y : Segment t et u) : Segment s (es ++ et) u := by
  refine ⟨?_, x.sys.trans y.sys⟩
  intro m s' tail hw
  rw [List.append_assoc]
  exact x.walk _ _ _ (y.walk _ _ _ hw)

theorem segmentStep {e : Env} {a : Args} {i j : Nat} {s : Cursor e a i} {t : Cursor e a j}
    (ins : instruction) (hn : isRetIns ins = false)
    (hr : stepScalar.run s.sail = .ok (some ins) t.sail)
    (hs : t.cpu = cpuStep s.cpu ins) (sys : SystemRegistersAgree s.sail t.sail)
    (ac : List DataAccess) (he : accesses s.cpu ins = ac) : Segment s [row e i ac] t := by
  refine ⟨?_, sys⟩
  intro m f tail hw
  have step := GenericSailWalk.step hn hr hs t.agrees hw
  rw [s.pc, s.preserved.sp, he] at step
  exact step

theorem initialCursor {e : Env} {a : Args} {m : Lantern.Reference.Memory} (h : admitted e m a) :
    ∃ s : Cursor e a 0, s.sail = e.sail ∧ s.cpu = e.cpu := by
  have hp := h.2.pc
  rw [h.1.entryOffset] at hp
  exact ⟨⟨e.sail, e.cpu, h.1.board ▸ h.2.board, h.1.view ▸ h.2.view,
    h.1.placed ▸ h.2.placed, hp, fun _ _ _ _ _ => rfl⟩, rfl, rfl⟩

theorem readImage {e : Env} {a : Args} {m : Lantern.Reference.Memory} (h : admitted e m a) :
    ∀ q, Within e.base.toNat (fetchBytes a.preset a.fork) q → e.canRead q 1 = true :=
  h.1.imageRead ▸ h.2.imageRead

end Lantern.Proofs.RISCV64.lantern_node_builders

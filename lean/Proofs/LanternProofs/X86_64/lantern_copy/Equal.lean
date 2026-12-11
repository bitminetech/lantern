import LanternReference.Copy
import LanternModels.X86_64.lantern_copyImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_copy` on x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0)
across `mainnet` and `minimal` presets (8-byte `common` image), covering all 7 guarantee
groups of `ARCHITECTURE.md` §8.
-/
namespace Lantern.Proofs.X86_64.lantern_copy

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_copy
open Lantern.Reference
open Lantern.Reference.Copy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.Copy.spec

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := a.n + 4

private abbrev i0 : Instr := ⟨.mov .q (.reg .rcx false) (.reg .rdx false), 3⟩
private abbrev i3 : Instr := ⟨.repstrop .rep .movs .b, 2⟩
private abbrev i5 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i7 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0 => some i0
  | 3 => some i3
  | 5 => some i5
  | 7 => some i7
  | _ => none

def HasImage (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 8 := by decide

private theorem step_i0 (s : Cpu) (live : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.flags = s.flags ∧
    s'.rip = s.rip + 3#64 ∧
    s'.regs.get .rcx = s.regs.get .rdx ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have heq : X86.step i0 s =
      (s.setReg .q .rcx (s.getReg .q .rdx)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨live, rfl, rfl, rfl, ?_, ?_⟩
  · simp [setReg_q_same, getReg_q]
  · intro g hg; exact setReg_q_ne s .rcx g _ hg

private theorem step_i3_iter (s : Cpu) (live : s.ms = none)
    (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step i3 s =
      { s with
        regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
          (s.regs.get .rcx - 1#64)
        mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi)) } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have nz' : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne nz
  simp (config := {decide := true}) [X86.step, hstop, nz',
    stringIter, RepPrefix.terminates, df, Cpu.readMem, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Value.writeView, Size.bytes]

private theorem step_i3_done (s : Cpu) (live : s.ms = none) (z : s.regs.get .rcx = 0) :
    X86.step i3 s = { s with rip := s.rip + 2#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have z' : (s.regs.get .rcx == 0#64) = true := beq_iff_eq.mpr z
  simp (config := {decide := true}) [X86.step, hstop, z', Cpu.setRip]

private theorem step_i5 (s : Cpu) (live : s.ms = none) :
    let s' := X86.step i5 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have heq : X86.step i5 s =
      let res := Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rax res).setRip
        (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨live, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setReg, Regs.get, Regs.set, Value.trunc, BitVec.xor_self, Value.writeView]
  · intro g hg; simp [Cpu.setReg]; exact Regs.get_set_ne s.regs .rax g _ hg.symm

private theorem step_i7 (s : Cpu) (live : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.flags.df = s.flags.df ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  have heq : X86.step i7 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcanon]
  rw [heq]
  refine ⟨live, rfl, rfl, rfl, setReg_q_same s .rsp _, ?_⟩
  intro g hg
  exact setReg_q_ne s .rsp g _ hg

private theorem write_b_read_same (mem : Mem) (a : Val) (v : BitVec 8) :
    (mem.writeSize .b a (v.zeroExtend 64)).read a = v := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_same]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem write_b_read_ne (mem : Mem) (a p v : Val) (hne : p ≠ a) :
    (mem.writeSize .b a v).read p = mem.read p := by
  simp only [Mem.writeSize, Mem.writeN, Size.bytes]
  exact Mem.read_write_ne mem a p (v.setWidth 8) hne

private theorem bytesLoaded_write_b {bytes : ByteArray} {base : Val} {mem : Mem}
    (hload : bytesLoaded bytes base mem) (a v : Val)
    (hnc : ¬((a - base).toNat < bytes.size)) :
    bytesLoaded bytes base (mem.writeSize .b a v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hne : base + BitVec.ofNat 64 k.val ≠ a := by
    intro heq
    apply hnc
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    exact k.isLt
  rw [write_b_read_ne mem a _ v hne]
  exact (hload.2 k).2

private theorem addr_dst_ne_src_of_entry {dst src n j k : Nat}
    (hfitD : Fits dst n) (hfitS : Fits src n)
    (hord : Apart dst n src n ∨ dst ≤ src) (hj : j < k) (hk : k < n) :
    addr (src + k) ≠ addr (dst + j) := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hs : src + k < 2 ^ 64 := by unfold Fits at hfitS; omega
  have hd : dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hd] at ht
  rcases hord with (h1 | h2) | h3 <;> omega

private theorem addr_dst_ne_self_of_lt {dst n j k : Nat}
    (hfitD : Fits dst n) (hj : j < k) (hk : k < n) :
    addr (dst + k) ≠ addr (dst + j) := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hklt : dst + k < 2 ^ 64 := by unfold Fits at hfitD; omega
  have hjlt : dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hjlt] at ht
  omega

private theorem calleeSaved_ne_of_not_mem (g : GPR) (hg : g ∈ sysvCalleeSaved)
    {r : GPR} (hr : r ∉ sysvCalleeSaved) : g ≠ r := by
  intro heq; subst heq; exact hr hg

private theorem readN_eq_of_bytes_eq (m1 m2 : Mem) :
    ∀ (n : Nat) (p : Val),
      (∀ i < n, m1.read (p + BitVec.ofNat 64 i) = m2.read (p + BitVec.ofNat 64 i)) →
      m1.readN p n = m2.readN p n
  | 0, _, _ => rfl
  | n + 1, p, hp => by
    unfold Mem.readN
    have h0 : m1.read p = m2.read p := by simpa using hp 0 (by omega)
    have hrest : ∀ i < n,
        m1.read ((p + 1) + BitVec.ofNat 64 i) = m2.read ((p + 1) + BitVec.ofNat 64 i) := by
      intro i hi
      have heq : (p + 1) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h1 : (1 : Val).toNat = 1 := rfl
        rw [h1]; omega
      rw [heq]; exact hp (i + 1) (by omega)
    rw [readN_eq_of_bytes_eq m1 m2 n (p + 1) hrest, h0]

private theorem movsb_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m) :
    ∀ (k : Nat) (_hk : k ≤ a.n) (s : Cpu),
      s.ms = none →
      s.rip = e.base + 3#64 →
      s.flags.df = false →
      s.regs.get .rcx = BitVec.ofNat 64 (a.n - k) →
      s.regs.get .rsi = addr (a.src + k) →
      s.regs.get .rdi = addr (a.dst + k) →
      bytesLoaded bytes0 e.base s.mem →
      (∀ j < k, s.mem.read (addr (a.dst + j)) = m (addr (a.src + j))) →
      (∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s.mem.read p = m p) →
      ∃ tr f, Run e.fetch s tr f ∧
        tr.length = a.n - k + 1 ∧
        (∀ x ∈ tr, x.2 = i3) ∧
        f.ms = none ∧
        f.rip = e.base + 5#64 ∧
        f.flags = s.flags ∧
        f.regs.get .rsp = s.regs.get .rsp ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = s.regs.get g) ∧
        (∀ j < a.n, f.mem.read (addr (a.dst + j)) = m (addr (a.src + j))) ∧
        (∀ p, ¬Within a.dst a.n p → f.mem.read p = m p) ∧
        bytesLoaded bytes0 e.base f.mem ∧
        (∀ z ∈ observe s (tr.map Prod.snd), z.1.regs.get .rsp = s.regs.get .rsp) ∧
        (observe s (tr.map Prod.snd)).map (fun x => accessOf x.2 x.1) =
          (List.range (a.n - k)).map (fun off =>
            [⟨false, addr (a.src + k + off), 1⟩, ⟨true, addr (a.dst + k + off), 1⟩]) ++ [[]] := by
  obtain ⟨hfitD, hfitS, hord⟩ := hent
  have hn_lt : a.n < 2 ^ 64 := hadm.argFit a.n (by simp [argsList])
  suffices h : ∀ (rem k : Nat), rem + k = a.n → ∀ (s : Cpu),
      s.ms = none →
      s.rip = e.base + 3#64 →
      s.flags.df = false →
      s.regs.get .rcx = BitVec.ofNat 64 rem →
      s.regs.get .rsi = addr (a.src + k) →
      s.regs.get .rdi = addr (a.dst + k) →
      bytesLoaded bytes0 e.base s.mem →
      (∀ j < k, s.mem.read (addr (a.dst + j)) = m (addr (a.src + j))) →
      (∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s.mem.read p = m p) →
      ∃ tr f, Run e.fetch s tr f ∧
        tr.length = rem + 1 ∧
        (∀ x ∈ tr, x.2 = i3) ∧
        f.ms = none ∧
        f.rip = e.base + 5#64 ∧
        f.flags = s.flags ∧
        f.regs.get .rsp = s.regs.get .rsp ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = s.regs.get g) ∧
        (∀ j < a.n, f.mem.read (addr (a.dst + j)) = m (addr (a.src + j))) ∧
        (∀ p, ¬Within a.dst a.n p → f.mem.read p = m p) ∧
        bytesLoaded bytes0 e.base f.mem ∧
        (∀ z ∈ observe s (tr.map Prod.snd), z.1.regs.get .rsp = s.regs.get .rsp) ∧
        (observe s (tr.map Prod.snd)).map (fun x => accessOf x.2 x.1) =
          (List.range rem).map (fun off =>
            [⟨false, addr (a.src + k + off), 1⟩, ⟨true, addr (a.dst + k + off), 1⟩]) ++ [[]] by
    intro k hk s hms hrip hdf hrcx hrsi hrdi hload hcopied hrest
    exact h (a.n - k) k (by omega) s hms hrip hdf hrcx hrsi hrdi hload hcopied hrest
  intro rem
  induction rem with
  | zero =>
    intro k hsum s hms hrip hdf hrcx hrsi hrdi hload hcopied hrest
    have hk_eq : k = a.n := by omega
    subst hk_eq
    have hz : s.regs.get .rcx = 0 := hrcx
    have hfetch : e.fetch s = some i3 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s 3 i3 hload hrip rfl
        (by rw [bytes0_size]; decide)
    have hstep := step_i3_done s hms hz
    have hrip' : (X86.step i3 s).rip = e.base + 5#64 := by
      rw [hstep, hrip, BitVec.add_assoc]; rfl
    refine ⟨[(s.rip, i3)], X86.step i3 s, .step hms hfetch (.nil _), rfl, by simp,
      by rw [hstep]; exact hms, hrip', by rw [hstep], by rw [hstep],
      fun g _ => by rw [hstep], fun j hj => by rw [hstep]; exact hcopied j hj, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hstep]
      apply hrest p
      intro j hj heq
      apply hp
      rw [heq]
      have hjlt : a.dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjlt]
      omega
    · rw [hstep]; exact hload
    · intro z hz'; simp [observe] at hz'; subst hz'; rfl
    · have hacc : accessOf i3 s = [] := by
        simp [accessOf, dataAccesses, hz]
      simp [observe, hacc]
  | succ rem ih =>
    intro k hsum s hms hrip hdf hrcx hrsi hrdi hload hcopied hrest
    have hk_lt : k < a.n := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by omega
    have hnz : s.regs.get .rcx ≠ 0 := by
      rw [hrcx]
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
    have hfetch : e.fetch s = some i3 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s 3 i3 hload hrip rfl
        (by rw [bytes0_size]; decide)
    have hstep := step_i3_iter s hms hnz hdf
    let s1 := X86.step i3 s
    have hs1_ms : s1.ms = none := by dsimp [s1]; rw [hstep]; exact hms
    have hs1_rip : s1.rip = e.base + 3#64 := by dsimp [s1]; rw [hstep]; exact hrip
    have hs1_df : s1.flags = s.flags := by dsimp [s1]; rw [hstep]
    have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 rem := by
      dsimp [s1]; rw [hstep]; simp only [regs_set_same, hrcx]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
      omega
    have hs1_rsi : s1.regs.get .rsi = addr (a.src + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rsi (by decide), regs_set_ne _ .rdi .rsi (by decide),
        regs_set_same, hrsi]
      change BitVec.ofNat 64 (a.src + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (a.src + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have hs1_rdi : s1.regs.get .rdi = addr (a.dst + (k + 1)) := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rdi (by decide), regs_set_same, hrdi]
      change BitVec.ofNat 64 (a.dst + k) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (a.dst + (k + 1))
      rw [← BitVec.ofNat_add, Nat.add_assoc]
    have hs1_rsp : s1.regs.get .rsp = s.regs.get .rsp := by
      dsimp [s1]; rw [hstep]
      rw [regs_set_ne _ .rcx .rsp (by decide), regs_set_ne _ .rdi .rsp (by decide),
        regs_set_ne _ .rsi .rsp (by decide)]
    have hs1_saved : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = s.regs.get g := by
      intro g hg
      dsimp [s1]; rw [hstep]
      have hne1 : .rcx ≠ g := (calleeSaved_ne_of_not_mem g hg (by simp [sysvCalleeSaved])).symm
      have hne2 : .rdi ≠ g := (calleeSaved_ne_of_not_mem g hg (by simp [sysvCalleeSaved])).symm
      have hne3 : .rsi ≠ g := (calleeSaved_ne_of_not_mem g hg (by simp [sysvCalleeSaved])).symm
      rw [regs_set_ne _ .rcx g hne1, regs_set_ne _ .rdi g hne2, regs_set_ne _ .rsi g hne3]
    have hread_src : s.mem.readSize .b (s.regs.get .rsi) = (m (addr (a.src + k))).zeroExtend 64 := by
      rw [hrsi]
      simp only [Mem.readSize, Size.bytes, Mem.readN]
      rw [hrest (addr (a.src + k)) (fun j hj => addr_dst_ne_src_of_entry hfitD hfitS hord hj hk_lt)]
      simp [BitVec.zeroExtend]
    have hs1_mem_eq : s1.mem = s.mem.writeSize .b (addr (a.dst + k)) ((m (addr (a.src + k))).zeroExtend 64) := by
      dsimp [s1]; rw [hstep, hrdi, hread_src]
    have hs1_load : bytesLoaded bytes0 e.base s1.mem := by
      rw [hs1_mem_eq]
      apply bytesLoaded_write_b hload
      intro hlt
      have hw : spec.writable m a (addr (a.dst + k)) := by
        have hklt : a.dst + k < 2 ^ 64 := by unfold Fits at hfitD; omega
        change a.dst ≤ (addr (a.dst + k)).toNat ∧ (addr (a.dst + k)).toNat < a.dst + a.n
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt]
        omega
      have hnc := hadm.dataApart _ hw
      apply hnc
      unfold Contract.code
      rw [hfix.1]
      exact hlt
    have hs1_copied : ∀ j < k + 1, s1.mem.read (addr (a.dst + j)) = m (addr (a.src + j)) := by
      intro j hj
      rw [hs1_mem_eq]
      by_cases hjk : j = k
      · subst hjk; exact write_b_read_same s.mem _ _
      · have hj' : j < k := by omega
        rw [write_b_read_ne s.mem _ _ _ (addr_dst_ne_self_of_lt hfitD hj' hk_lt).symm]
        exact hcopied j hj'
    have hs1_rest : ∀ p, (∀ j < k + 1, p ≠ addr (a.dst + j)) → s1.mem.read p = m p := by
      intro p hp
      rw [hs1_mem_eq, write_b_read_ne s.mem _ _ _ (hp k (by omega))]
      exact hrest p (fun j hj => hp j (by omega))
    obtain ⟨tr', f, hrun', hlen', hi3', hfms, hfrip, hfflags, hfrsp, hfsaved, hfcopied, hfrest,
        hfload, hobsRsp', hobs'⟩ :=
      ih (k + 1) (by omega) s1 hs1_ms hs1_rip (hs1_df ▸ hdf) hs1_rcx hs1_rsi hs1_rdi
        hs1_load hs1_copied hs1_rest
    refine ⟨(s.rip, i3) :: tr', f, .step hms hfetch hrun', by simp [hlen'], ?_,
      hfms, hfrip, hfflags.trans hs1_df, hfrsp.trans hs1_rsp,
      fun g hg => (hfsaved g hg).trans (hs1_saved g hg), hfcopied, hfrest, hfload, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · exact hi3' x hx'
    · intro z hz
      simp only [List.map_cons, observe, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · rfl
      · exact (hobsRsp' z hz').trans hs1_rsp
    · have hacc : accessOf i3 s =
          ([⟨false, addr (a.src + k), 1⟩, ⟨true, addr (a.dst + k), 1⟩] : List DataAccess) := by
        simp [accessOf, dataAccesses, hrsi, hrdi, Size.bytes, show (s.regs.get .rcx = 0#64) ↔ False from iff_false_intro hnz]
      have hmap : (List.range (rem + 1)).map (fun off =>
            ([⟨false, addr (a.src + k + off), 1⟩, ⟨true, addr (a.dst + k + off), 1⟩] : List DataAccess)) =
          ([⟨false, addr (a.src + k), 1⟩, ⟨true, addr (a.dst + k), 1⟩] : List DataAccess) ::
            (List.range rem).map (fun off =>
              [⟨false, addr (a.src + (k + 1) + off), 1⟩, ⟨true, addr (a.dst + (k + 1) + off), 1⟩]) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        have hhd : (([⟨false, addr (a.src + k + 0), 1⟩, ⟨true, addr (a.dst + k + 0), 1⟩] : List DataAccess)) =
            [⟨false, addr (a.src + k), 1⟩, ⟨true, addr (a.dst + k), 1⟩] := by simp
        have htl : (List.map (fun x => [⟨false, addr (a.src + k + (x + 1)), 1⟩, ⟨true, addr (a.dst + k + (x + 1)), 1⟩])
              (List.range rem) : List (List DataAccess)) =
            (List.range rem).map (fun off =>
              [⟨false, addr (a.src + (k + 1) + off), 1⟩, ⟨true, addr (a.dst + (k + 1) + off), 1⟩]) := by
          apply List.map_congr_left
          intro off _
          rw [show a.src + k + (off + 1) = a.src + (k + 1) + off by omega,
              show a.dst + k + (off + 1) = a.dst + (k + 1) + off by omega]
        exact congr (congrArg List.cons hhd) htl
      simp only [List.map_cons, observe]
      change accessOf i3 s :: (observe s1 (tr'.map Prod.snd)).map (fun x => accessOf x.2 x.1) = _
      rw [hacc, hobs', hmap, List.cons_append]

private theorem list_filter_map_pair_reads (src dst n : Nat) :
    (((List.range n).map fun off =>
        ([⟨false, addr (src + off), 1⟩, ⟨true, addr (dst + off), 1⟩] : List DataAccess)).flatten.filter
      (·.write == false)).flatMap DataAccess.addresses =
    (List.range n).map (fun k => addr (src + k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.filter_append,
      List.flatMap_append, ih]
    simp [DataAccess.addresses]

private theorem list_filter_map_pair_writes (src dst n : Nat) :
    (((List.range n).map fun off =>
        ([⟨false, addr (src + off), 1⟩, ⟨true, addr (dst + off), 1⟩] : List DataAccess)).flatten.filter
      (·.write == true)).flatMap DataAccess.addresses =
    (List.range n).map (fun k => addr (dst + k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.filter_append,
      List.flatMap_append, ih]
    simp [DataAccess.addresses]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        ((List.range a.n).map fun k => addr (a.src + k)).filter
          (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ∧
      (project e f trace).writes =
        ((List.range a.n).map fun k => addr (a.dst + k)).filter
          (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = a.n + 4 := by
  rcases hent with ⟨hfitD, hfitS, hord⟩
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := by
    have := hfix.2.2.1; rw [← this]; exact hadm.loaded
  have harg0 : e.cpu.regs.get .rdi = addr a.dst := hadm.argValues 0 (by simp [argsList])
  have harg1 : e.cpu.regs.get .rsi = addr a.src := hadm.argValues 1 (by simp [argsList])
  have harg2 : e.cpu.regs.get .rdx = addr a.n := hadm.argValues 2 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base + 0#64 := by
    rw [hadm.pc, hfix.2.2.2.1]
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload0 hrip0 rfl (by rw [bytes0_size]; decide)
  obtain ⟨hs1_ms, hs1_mem, hs1_flags, hs1_rip', hs1_rcx', hs1_other⟩ := step_i0 e.cpu hadm.live
  let s1 := X86.step i0 e.cpu
  have hs1_rip : s1.rip = e.base + 3#64 := by
    dsimp [s1]; rw [hs1_rip', hrip0, BitVec.add_assoc]; rfl
  have hs1_df : s1.flags.df = false := by
    dsimp [s1]; rw [hs1_flags]; exact hadm.direction
  have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 a.n := by
    dsimp [s1]; rw [hs1_rcx', harg2]
  have hs1_rsi : s1.regs.get .rsi = addr (a.src + 0) := by
    dsimp [s1]; rw [hs1_other .rsi (by decide), harg1]
  have hs1_rdi : s1.regs.get .rdi = addr (a.dst + 0) := by
    dsimp [s1]; rw [hs1_other .rdi (by decide), harg0]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp :=
    hs1_other .rsp (by decide)
  have hs1_saved : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g :=
    fun g hg => hs1_other g (calleeSaved_ne_of_not_mem g hg (by simp [sysvCalleeSaved]))
  obtain ⟨trLoop, s2, hrunLoop, hlenLoop, hi3Loop, hs2_ms, hs2_rip, hs2_flags, hs2_rsp,
      hs2_saved, hs2_copied, hs2_rest, hs2_load, hobsRspLoop, hobsLoop⟩ :=
    movsb_loop e m a ⟨hfitD, hfitS, hord⟩ hfix hadm 0 (Nat.zero_le _) s1 hs1_ms hs1_rip hs1_df
      (by simpa using hs1_rcx) hs1_rsi hs1_rdi (hs1_mem ▸ hload0)
      (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (fun p _ => by rw [hs1_mem]; exact hadm.memory p)
  have hf5 : e.fetch s2 = some i5 := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 5 i5 hs2_load hs2_rip rfl
      (by rw [bytes0_size]; decide)
  obtain ⟨hs3_ms, hs3_mem, hs3_rip', hs3_df', _, hs3_other⟩ := step_i5 s2 hs2_ms
  let s3 := X86.step i5 s2
  have hs3_rip : s3.rip = e.base + 7#64 := by
    dsimp [s3]; rw [hs3_rip', hs2_rip, BitVec.add_assoc]; rfl
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    dsimp [s3]; rw [hs3_other .rsp (by decide), hs2_rsp, hs1_rsp]
  have hs3_df : s3.flags.df = false := by
    dsimp [s3]; rw [hs3_df', hs2_flags]; exact hs1_df
  have hs3_saved : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g :=
    fun g hg => (hs3_other g (calleeSaved_ne_of_not_mem g hg (by simp [sysvCalleeSaved]))).trans
      ((hs2_saved g hg).trans (hs1_saved g hg))
  have hs3_retSlot : s3.mem.readSize .q (s3.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs3_mem, hs3_rsp]
    unfold Mem.readSize Size.bytes
    apply readN_eq_of_bytes_eq
    intro i hi
    have hi8 : i < 8 := hi
    have hstk : Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 i) := by
      unfold Contract.stack Contract.stackLow
      rw [hbound]
      change (e.cpu.regs.get .rsp + BitVec.ofNat 64 i -
          (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 i -
          (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) = BitVec.ofNat 64 i := by
        bv_omega
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi8
    have hnw : ¬Within a.dst a.n (e.cpu.regs.get .rsp + BitVec.ofNat 64 i) :=
      (hadm.stackApart _ hstk).2.2
    rw [hs2_rest _ hnw, hadm.memory]
  have hf7 : e.fetch s3 = some i7 := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base s3 7 i7 (hs3_mem ▸ hs2_load) hs3_rip rfl
      (by rw [bytes0_size]; decide)
  have hcanon : canonical (s3.mem.readSize .q (s3.regs.get .rsp)) = true := by
    rw [hs3_retSlot]; exact hadm.returnCanonical
  obtain ⟨_, hf_mem', hf_df', hf_rip', hf_rsp', hf_other⟩ := step_i7 s3 hs3_ms hcanon
  let f := X86.step i7 s3
  let trace : List (Val × Instr) := (e.cpu.rip, i0) :: (trLoop ++ [(s2.rip, i5), (s3.rip, i7)])
  have hrunTail : Run e.fetch s2 [(s2.rip, i5), (s3.rip, i7)] f :=
    .step hs2_ms hf5 (.step hs3_ms hf7 (.nil f))
  have hrun : Run e.fetch e.cpu trace f :=
    .step hadm.live hf0 (hrunLoop.append hrunTail)
  have hcl : closes 0 trace = true := by
    have hpre : ∀ p ∈ ((e.cpu.rip, i0) :: trLoop) ++ [(s2.rip, i5)],
        isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | hloop) | rfl
      · exact ⟨rfl, rfl⟩
      · rw [hi3Loop p hloop]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    have heq : trace = (((e.cpu.rip, i0) :: trLoop) ++ [(s2.rip, i5)]) ++ [(s3.rip, i7)] := by
      simp [trace, List.append_assoc]
    rw [heq]
    exact closes_append_ret hpre rfl
  have hf_mem : f.mem = s2.mem := hf_mem'.trans hs3_mem
  have hf_rip : f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := hf_rip'.trans hs3_retSlot
  have hf_rsp : f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 := by
    dsimp [f]; rw [hf_rsp', hs3_rsp]
  have hf_saved : ∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g :=
    fun g hg => (hf_other g (calleeSaved_ne_of_not_mem g hg (by simp [sysvCalleeSaved]))).trans
      (hs3_saved g hg)
  have hf_df : f.flags.df = false := hf_df'.trans hs3_df
  have hobs_all : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0)] ++ observe s1 (trLoop.map Prod.snd) ++ [(s2, i5), (s3, i7)] := by
    have hfold1 : X86.step i0 e.cpu = s1 := rfl
    have hfold2 : (trLoop.map Prod.snd).foldl (fun st i => X86.step i st) s1 = s2 :=
      run_foldl_eq hrunLoop
    simp only [trace, List.map_cons, List.map_append, observe, hfold1, observe_append, hfold2]
    rfl
  have hret_filt := ret_accesses_filtered e s3 i7 rfl (by rw [hbound]; show 8 ≤ 8; decide)
    (by rw [hbound]; show 8 < 2 ^ 64; decide) hs3_rsp
  have hno_acc0 : ∀ x ∈ accessList [(e.cpu, i0)], x.addresses = [] := by
    simp [accessList, accessOf, dataAccesses, operandAccess]
  have hno_acc5 : ∀ x ∈ accessList [(s2, i5)], x.addresses = [] := by
    simp [accessList, accessOf, dataAccesses, operandAccess]
  have hloop_reads : Contract.dataBytes e false (observe s1 (trLoop.map Prod.snd)) =
      ((List.range a.n).map fun k => addr (a.src + k)).filter
        (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
    unfold Contract.dataBytes accessList
    have hflat : (observe s1 (trLoop.map Prod.snd)).flatMap (fun x => accessOf x.2 x.1) =
        ((observe s1 (trLoop.map Prod.snd)).map (fun x => accessOf x.2 x.1)).flatten := by
      induction (observe s1 (trLoop.map Prod.snd)) <;> simp [*]
    rw [hflat, hobsLoop]
    simp only [Nat.sub_zero, Nat.add_zero, List.flatten_append, List.flatten_singleton,
      List.append_nil]
    rw [list_filter_map_pair_reads a.src a.dst a.n]
  have hloop_writes : Contract.dataBytes e true (observe s1 (trLoop.map Prod.snd)) =
      ((List.range a.n).map fun k => addr (a.dst + k)).filter
        (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
    unfold Contract.dataBytes accessList
    have hflat : (observe s1 (trLoop.map Prod.snd)).flatMap (fun x => accessOf x.2 x.1) =
        ((observe s1 (trLoop.map Prod.snd)).map (fun x => accessOf x.2 x.1)).flatten := by
      induction (observe s1 (trLoop.map Prod.snd)) <;> simp [*]
    rw [hflat, hobsLoop]
    simp only [Nat.sub_zero, Nat.add_zero, List.flatten_append, List.flatten_singleton,
      List.append_nil]
    rw [list_filter_map_pair_writes a.src a.dst a.n]
  have hreads_eq : (project e f trace).reads =
      ((List.range a.n).map fun k => addr (a.src + k)).filter
        (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
    change Contract.dataBytes e false (observe e.cpu (trace.map Prod.snd)) = _
    rw [hobs_all, dataBytes_append, dataBytes_append]
    rw [dataBytes_eq_nil_of_no_access e false [(e.cpu, i0)] hno_acc0]
    have hp5 : Contract.dataBytes e false [(s2, i5)] = [] :=
      dataBytes_eq_nil_of_no_access e false [(s2, i5)] hno_acc5
    have hp7 : Contract.dataBytes e false [(s3, i7)] = [] := by
      unfold Contract.dataBytes accessList
      simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hret_filt.1
    have hsplit : Contract.dataBytes e false [(s2, i5), (s3, i7)] = [] := by
      have : [(s2, i5), (s3, i7)] = [(s2, i5)] ++ [(s3, i7)] := rfl
      rw [this, dataBytes_append, hp5, hp7]; rfl
    rw [hsplit, List.nil_append, List.append_nil, hloop_reads]
  have hwrites_eq : (project e f trace).writes =
      ((List.range a.n).map fun k => addr (a.dst + k)).filter
        (fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
    change Contract.dataBytes e true (observe e.cpu (trace.map Prod.snd)) = _
    rw [hobs_all, dataBytes_append, dataBytes_append]
    rw [dataBytes_eq_nil_of_no_access e true [(e.cpu, i0)] hno_acc0]
    have hp5 : Contract.dataBytes e true [(s2, i5)] = [] :=
      dataBytes_eq_nil_of_no_access e true [(s2, i5)] hno_acc5
    have hp7 : Contract.dataBytes e true [(s3, i7)] = [] := by
      unfold Contract.dataBytes accessList
      simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hret_filt.2
    have hsplit : Contract.dataBytes e true [(s2, i5), (s3, i7)] = [] := by
      have : [(s2, i5), (s3, i7)] = [(s2, i5)] ++ [(s3, i7)] := rfl
      rw [this, dataBytes_append, hp5, hp7]; rfl
    rw [hsplit, List.nil_append, List.append_nil, hloop_writes]
  have hcalls_eq : (project e f trace).calls = [] := by
    change Contract.calls e (observe e.cpu (trace.map Prod.snd)) = []
    apply calls_eq_nil_of_no_call
    intro x hx
    rw [hobs_all] at hx
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with (rfl | hloop) | (rfl | rfl)
    · rfl
    · have hi3 := observe_mem_snd hloop
      rw [List.mem_map] at hi3
      rcases hi3 with ⟨z, hz, hzx⟩
      rw [← hzx, hi3Loop z hz]; rfl
    · rfl
    · rfl
  have hsteps_eq : (project e f trace).steps = a.n + 4 := by
    change trace.length = a.n + 4
    simp only [trace, List.length_cons, List.length_append, List.length_nil, hlenLoop]
    omega
  have hstk_const : ∀ x ∈ observe e.cpu (trace.map Prod.snd),
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8 := by
    intro x hx
    rw [hobs_all] at hx
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with (rfl | hloop) | (rfl | rfl)
    · have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 := by bv_omega
      rw [this]; decide
    · rw [hobsRspLoop x hloop, hs1_rsp]
      have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 := by bv_omega
      rw [this]; decide
    · rw [hs2_rsp, hs1_rsp]; have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 := by bv_omega
      rw [this]; decide
    · rw [hs3_rsp]; have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8 := by bv_omega
      rw [this]; decide
  refine ⟨f, trace, hrun, hcl, ?_, ⟨hf_rip, hf_rsp, hf_saved, hf_df⟩,
    hreads_eq, hwrites_eq, hcalls_eq, rfl, hsteps_eq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- result
    change HoldsBytes (project e f trace).after a.dst (bytesAt m a.src a.n)
    rw [holdsBytes_bytesAt_iff]
    intro i hi
    change f.mem.read (addr (a.dst + i)) = m (addr (a.src + i))
    rw [hf_mem]
    exact hs2_copied i hi
  · -- writes
    intro p hp
    rw [hwrites_eq] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    left
    have hklt : a.dst + k < 2 ^ 64 := by unfold Fits at hfitD; omega
    change a.dst ≤ (addr (a.dst + k)).toNat ∧ (addr (a.dst + k)).toNat < a.dst + a.n
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt]
    omega
  · -- reads
    intro p hp
    rw [hreads_eq] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    left
    have hklt : a.src + k < 2 ^ 64 := by unfold Fits at hfitS; omega
    change a.src ≤ (addr (a.src + k)).toNat ∧ (addr (a.src + k)).toNat < a.src + a.n
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt]
    omega
  · -- unchanged
    intro p hnw _ _
    change f.mem.read p = m p
    rw [hf_mem]
    exact hs2_rest p hnw
  · -- rollback
    intro _ _ hf; exact False.elim hf
  · -- noFailedEffects
    intro _; rfl
  · -- calls
    intro c hc
    rw [hcalls_eq] at hc
    cases hc
  · -- stack
    change Contract.stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 8
    rw [stackUse_eq_of_const e _ 8 hstk_const (by rw [hobs_all]; simp)]
    exact Nat.le_refl 8
  · -- steps
    rw [hsteps_eq]
    unfold stepBound
    omega
  · -- effects
    rfl

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  change ∀ (e₁ e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂, spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    machine.exec e₁ f₁ r₁ → machine.exec e₂ f₂ r₂ →
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub _ ⟨tr₁, hr₁, hc₁, hp₁⟩ ⟨tr₂, hr₂, hc₂, hp₂⟩
  obtain ⟨f₁', tr₁', hrun₁, hcl₁, _, _, hreads₁, hwrites₁, hcalls₁, heff₁, hsteps₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', tr₂', hrun₂, hcl₂, _, _, hreads₂, hwrites₂, hcalls₂, heff₂, hsteps₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hr₁ hc₁ hrun₁ hcl₁
  obtain ⟨rfl, rfl⟩ := closes_unique hr₂ hc₂ hrun₂ hcl₂
  rw [hp₁, hp₂, hreads₁, hreads₂, hwrites₁, hwrites₂, hcalls₁, hcalls₂, heff₁, heff₂, hsteps₁, hsteps₂]
  have hstk_eq : ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    intro p
    simp only [Contract.stack, Contract.stackLow, hpub.2.2.2.1, hpub.2.2.2.2.2.1]
  have hcode_eq : ∀ p, Contract.code e₁ p ↔ Contract.code e₂ p := by
    intro p
    simp only [Contract.code, hpub.1, hpub.2.1]
  have hfilt : ∀ p, (!(decide (Contract.stack e₁ p)) && !(decide (Contract.code e₁ p))) =
      (!(decide (Contract.stack e₂ p)) && !(decide (Contract.code e₂ p))) := by
    intro p
    have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := by
      by_cases h : Contract.stack e₁ p
      · have h2 := (hstk_eq p).mp h; simp [h, h2]
      · have h2 : ¬Contract.stack e₂ p := fun h' => h ((hstk_eq p).mpr h')
        simp [h, h2]
    have hc : decide (Contract.code e₁ p) = decide (Contract.code e₂ p) := by
      by_cases h : Contract.code e₁ p
      · have h2 := (hcode_eq p).mp h; simp [h, h2]
      · have h2 : ¬Contract.code e₂ p := fun h' => h ((hcode_eq p).mpr h')
        simp [h, h2]
    rw [hs, hc]
  refine ⟨List.filter_congr (fun p _ => hfilt p), List.filter_congr (fun p _ => hfilt p),
    rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let a : Args := ⟨0x20000, 0x30000, 4⟩
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs := ((default : Regs).set .rsp rsp |>.set .rdi (addr a.dst)
    |>.set .rsi (addr a.src) |>.set .rdx (addr a.n))
  let cpu : Cpu := { (default : Cpu) with rip := base, regs := regs, mem := mem }
  let auth : Authority := ⟨fun _ => true, fun _ => true, fun _ => true⟩
  let e : Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 instrAt base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload : bytesLoaded bytes0 base mem :=
    mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  refine ⟨e, mem.read, a, ⟨show 0x20000 + 4 ≤ 2 ^ 64 by decide,
    show 0x30000 + 4 ≤ 2 ^ 64 by decide,
    Or.inl (Or.inl (show 0x20000 + 4 ≤ 0x30000 by decide))⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by simp [argsList, a] at hx; rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList] at hi; omega
      direction := rfl
      aligned := by decide
      stackFits := by decide
      returnCanonical := by decide
      stackApart := fun p hp => by
        simp only [Contract.stack, Contract.stackLow, e, cpu, rsp, regs] at hp
        have hp_range : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          change (p - (0x10008#64 + 8 - 8#64)).toNat < 8 at hp
          have hsub : (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 := by decide
          rw [hsub] at hp
          bv_omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬((p - base).toNat < bytes0.size)
          rw [bytes0_size]; dsimp only [base]; bv_omega
        · intro h; have hp1 : Within a.src a.n p := h; unfold Within at hp1; dsimp only [a] at hp1; omega
        · intro h; have hp1 : Within a.dst a.n p := h; unfold Within at hp1; dsimp only [a] at hp1; omega
      dataApart := fun p hp => by
        have hp' : Within a.dst a.n p := hp
        unfold Within at hp'; dsimp only [a] at hp'
        change ¬((p - base).toNat < bytes0.size)
        rw [bytes0_size]; dsimp only [base]; bv_omega
      codePerm := fun _ _ => ⟨rfl, rfl⟩
      stackPerm := fun _ _ => ⟨rfl, rfl⟩
      readPerm := fun _ _ => rfl
      writePerm := fun _ _ => ⟨rfl, rfl⟩ }

end Lantern.Proofs.X86_64.lantern_copy

namespace Lantern.X86_64.lantern_copy

abbrev machine : Lantern.Contract.Machine Lantern.Reference.Copy.Args :=
  Lantern.Proofs.X86_64.lantern_copy.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.Copy.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_copy.stepBound

theorem equal : Lantern.Reference.Copy.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_copy.equal

theorem publicTrace : Lantern.Reference.Copy.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_copy.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.Copy.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_copy.nonVacuity

end Lantern.X86_64.lantern_copy

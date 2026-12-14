import LanternProofs.X86_64.lantern_pubkey_cache_init.Replay

namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

inductive Exit where
  | fitted
  | overflow
  | short

def Exit.start : Exit → Nat
  | .fitted => 118
  | .overflow => 121
  | .short => 127

def Exit.end : Exit → Nat
  | .fitted => 120
  | .overflow => 126
  | .short => 132

def Exit.status : Exit → Val
  | .fitted => 0
  | .overflow => 4
  | .short => 1

def Exit.assign : Exit → Instr
  | .fitted => success
  | .overflow => fail 4
  | .short => fail 1

def Exit.trace (e : Env) (x : Exit) : List (Val × Instr) :=
  [(e.base + addr x.start, x.assign), (e.base + addr x.end, ret)]

theorem returnSlotIsStack (e : Env) (hb : e.bound = 8)
    {j : Nat} (hj : j < 8) : stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [hb]
  change (e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - 8#64)).toNat < 8
  have hbase : e.cpu.regs.get .rsp + addr j - (e.cpu.regs.get .rsp + 8 - 8#64) =
      addr j := by bv_omega
  rw [hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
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

theorem returnReadPreserved {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (frame : Frame e s)
    (preserves : ∀ q, ¬writable m a q → s.mem.read q = m q) :
    s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  rw [frame.rsp]
  apply readN_congr
  intro j hj
  apply Eq.trans _ (ha.2.memory _).symm
  apply preserves
  exact (ha.2.stackApart _ (returnSlotIsStack e ha.1.bound (by simpa using hj))).2.2

def afterAssign (x : Exit) (s : Cpu) : Cpu :=
  match x with
  | .fitted => next {put s .rax 0 with
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 2
  | .overflow => next (put s .rax 4) 5
  | .short => next (put s .rax 1) 5

theorem stepAssign (x : Exit) (s : Cpu) (hl : Live s) : step x.assign s = afterAssign x s := by
  cases x with
  | fitted => exact lantern_pubkey_cache_size.stepZero s hl
  | overflow => exact lantern_pubkey_cache_size.stepFour s hl
  | short => rw [Exit.assign, stepFail s hl 1]; rfl

theorem evalExit {e : Env} {m : Memory} {a : Args} {s : Cpu} (x : Exit)
    (ha : admitted e m a)
    (hload : bytesLoaded (presetBytes a.preset) e.base s.mem)
    (hframe : Frame e s) (hpc : s.rip = e.base + addr x.start)
    (preserves : ∀ q, ¬writable m a q → s.mem.read q = m q) :
    ∃ f, Run e.fetch s (x.trace e) f ∧ f.mem = s.mem ∧ f.regs.get .rax = x.status ∧
      Returned e f ∧ floatingState f = floatingState e.cpu ∧
      accessList (observe s ((x.trace e).map Prod.snd)) =
        [⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
      ∀ y ∈ observe s ((x.trace e).map Prod.snd), y.1.regs.get .rsp = e.cpu.regs.get .rsp := by
  let t := afterAssign x s
  let f := { put t .rsp (s.regs.get .rsp + 8) with
    rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) }
  have h1 := stepAssign x s hframe.live
  have hread := returnReadPreserved ha hframe preserves
  have htmem : t.mem = s.mem := by cases x <;> rfl
  have htrsp : t.regs.get .rsp = s.regs.get .rsp := by cases x <;> rfl
  have htlive : Live t := by cases x <;> exact hframe.live
  have hstep : step ret t = f := by
    have hret : t.mem.readSize .q (t.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by rwa [htmem, htrsp]
    rw [lantern_pubkey_cache_size.stepReturn t htlive (by rw [hret]; exact ha.2.returnCanonical),
      hret, htrsp]
  have htpc : t.rip = e.base + addr x.end := by
    cases x <;> change s.rip + _ = _ <;> rw [hpc, BitVec.add_assoc] <;> rfl
  have htload : bytesLoaded (presetBytes a.preset) e.base t.mem := by rwa [htmem]
  have hrun : Run e.fetch s (x.trace e) f := by
    refine runAt ha.1 hframe.live hload hpc (by cases x <;> cases a.preset <;> rfl)
      (by cases x <;> decide) h1 ?_
    exact runAt ha.1 htlive htload htpc (by cases x <;> cases a.preset <;> rfl)
      (by cases x <;> decide) hstep (.nil f)
  refine ⟨f, hrun, htmem, ?_, ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · cases x <;> rfl
  · change (t.regs.set .rsp (s.regs.get .rsp + 8)).get .rsp = _
    rw [regs_set_same, hframe.rsp]
  · intro g hg
    have hreg : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
      simpa [sysvCalleeSaved] using hg
    rw [← hframe.saved _ hg]
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;> cases x <;> rfl
  · cases x <;> exact hframe.df
  · cases x <;> exact hframe.floating
  · simp only [Exit.trace, List.map_cons, List.map_nil, observe, h1]
    unfold accessList
    simp only [List.flatMap_cons, List.flatMap_nil]
    change accessOf x.assign s ++ (accessOf ret t ++ []) = _
    cases x <;> simp [Exit.assign, accessOf, dataAccesses, operandAccess, success, fail,
      htrsp, hframe.rsp, Size.bytes, Size.bits]
  · intro y hy
    simp only [Exit.trace, List.map_cons, List.map_nil, observe, h1, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hframe.rsp
    · exact htrsp.trans hframe.rsp

theorem exitCloses (e : Env) (x : Exit) : closes 0 (x.trace e) = true := by
  cases x <;> rfl

end Lantern.Proofs.X86_64.lantern_pubkey_cache_init

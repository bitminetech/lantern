import LanternProofs.X86_64.lantern_seen_size.Execution

namespace Lantern.Proofs.X86_64.lantern_seen_size

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

abbrev loopCompare := cmp .rax .rcx
abbrev loopExit : Instr := ⟨.jcc .ae 5, 2⟩
abbrev loopDouble := shl .rax 1 3
abbrev loopBack : Instr := ⟨.jmp (.rel (-10)), 2⟩

def loopContinue (e : Env) : List (Val × Instr) :=
  [(e.base + addr 36, loopCompare), (e.base + addr 39, loopExit),
   (e.base + addr 41, loopDouble), (e.base + addr 44, loopBack)]

def loopDone (e : Env) : List (Val × Instr) :=
  [(e.base + addr 36, loopCompare), (e.base + addr 39, loopExit)]

def loopPath (e : Env) (n : Nat) : List (Val × Instr) :=
  (List.replicate n (loopContinue e)).flatten ++ loopDone e

structure LoopWalk (e : Env) (s : Cpu) (trace : List (Val × Instr)) (t : Cpu) : Prop where
  run : Run e.fetch s trace t
  access : accessList (observe s (trace.map Prod.snd)) = []
  stack : ∀ ob ∈ observe s (trace.map Prod.snd), ob.1.regs.get .rsp = s.regs.get .rsp
  finalSp : t.regs.get .rsp = s.regs.get .rsp

theorem LoopWalk.append {e : Env} {s t u : Cpu} {p q : List (Val × Instr)}
    (h : LoopWalk e s p t) (k : LoopWalk e t q u) : LoopWalk e s (p ++ q) u := by
  have ho : observe s ((p ++ q).map Prod.snd) =
      observe s (p.map Prod.snd) ++ observe t (q.map Prod.snd) := by
    rw [List.map_append, observe_append, run_foldl_eq h.run]
  refine ⟨h.run.append k.run, ?_, ?_, k.finalSp.trans h.finalSp⟩
  · simp only [ho, accessList, List.flatMap_append]
    change accessList (observe s (p.map Prod.snd)) ++ accessList (observe t (q.map Prod.snd)) = []
    rw [h.access, k.access]
    rfl
  · intro ob hb
    rw [ho, List.mem_append] at hb
    rcases hb with h1 | h2
    · exact h.stack ob h1
    · exact (k.stack ob h2).trans h.finalSp

private theorem single {e : Env} {p : Preset} (hm : Match e p)
    {s t : Cpu} {off : Nat} {i : Instr} (hm' : bytesLoaded bytes0 e.base s.mem)
    (hpc : s.rip = e.base + addr off) (hl : Live s)
    (hop : instrAt off = some i) (hn : off + i.len ≤ 149) (hstep : step i s = t)
    (haccess : accessOf i s = []) (hsp : t.regs.get .rsp = s.regs.get .rsp) :
    LoopWalk e s [(e.base + addr off, i)] t := by
  refine ⟨?_, ?_, ?_, hsp⟩
  · rw [← hpc, ← hstep]
    exact .step hl (fetch hm hm' hpc hop hn) (.nil _)
  · simpa [observe, accessList] using haccess
  · simp [observe]

private theorem cmpLoopStep (s : Cpu) (h : Live s) :
    step loopCompare s =
      next { s with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags } 3 := by
  rw [step_cmp_reg_reg .q .rax .rcx h]
  simp only [next, getReg_q]
  rfl

private theorem shlLoopStep (s : Cpu) (h : Live s) :
    step loopDouble s =
      next { put s .rax (s.regs.get .rax <<< (1 : Nat)) with
        flags := Flags.shiftFlags .shl .q (s.regs.get .rax) (s.regs.get .rax <<< (1 : Nat)) 1
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 3 := by
  rw [step_shift_reg_nonzero .shl .q .rax 1 h (by decide)]
  simp only [show Flags.shiftCount .q 1 = 1 from rfl, getReg_q, trunc_q]
  rfl

private theorem continueExit (e : Env) (s : Cpu) (h : Live s)
    (hp : s.rip = e.base + addr 39) (hc : canonical (e.base + addr 46) = true)
    (take : Bool) (ht : Cc.eval .ae s.flags = take) :
    step loopExit s = { s with rip := e.base + addr (if take then 46 else 41) } := by
  have hd : s.rip + addr 2 + 5 = e.base + addr 46 := by
    rw [hp, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  rw [show loopExit = ⟨.jcc .ae 5, 2⟩ from rfl, step_jcc .ae 5 h (fun _ => hd ▸ hc), ht]
  cases take
  · simp only [Bool.false_eq_true, ite_false, hp, BitVec.add_assoc]
    rfl
  · simp only [ite_true]
    rw [hd]

private theorem backStep (e : Env) (s : Cpu) (h : Live s)
    (hp : s.rip = e.base + addr 44) (hc : canonical (e.base + addr 36) = true) :
    step loopBack s = { s with rip := e.base + addr 36 } := by
  have hd : s.rip + addr 2 + (-10#64) = e.base + addr 36 := by
    rw [hp]
    bv_omega
  have hc' : canonical (s.rip + addr 2 + (-10#64)) = true := by rwa [hd]
  change step ⟨.jmp (.rel (-10#64)), 2⟩ s = _
  rw [step_jmp_rel (len := 2) _ h hc', hd]

private theorem compareIsLess (x y : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q]
  by_cases h : y.toNat ≤ x.toNat
  · rw [decide_eq_false (Nat.not_lt_of_ge h), decide_eq_true h]
    rfl
  · rw [decide_eq_true (Nat.lt_of_not_ge h), decide_eq_false h]
    rfl

/-- A loop iteration retires the placed CMP, JAE, SHL and JMP. The final
comparison and transfer retire without modifying the slot count. -/
theorem traverseLoop (e : Env) (a : Args) (hm : Match e a.preset) (k : Nat) (hk : k < 2 ^ 31)
    (n : Nat) (hn : n ≤ 32) (hslots : indexSlots k = 2 ^ n)
    (i fuel : Nat) (hcount : i + fuel = n) (s : Cpu)
    (hpc : s.rip = e.base + addr 36) (hl : Live s)
    (hmem : bytesLoaded bytes0 e.base s.mem)
    (hr : s.regs.get .rax = addr (2 ^ i)) (ht : s.regs.get .rcx = addr (2 * k)) :
    ∃ t, LoopWalk e s (loopPath e fuel) t ∧
      t.rip = e.base + addr 46 ∧ Live t ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧
      floatingState t = floatingState s ∧ t.regs.get .rax = addr (indexSlots k) ∧
      ∀ j, j ≠ .rax → t.regs.get j = s.regs.get j := by
  induction fuel generalizing i s
  all_goals
    have hc46 := bytesLoaded_canonical_at hmem 46 (by rw [imageSize]; decide)
    have hc36 := bytesLoaded_canonical_at hmem 36 (by rw [imageSize]; decide)
    let c := next { s with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags } 3
    have cpc : c.rip = e.base + addr 39 := by
      change s.rip + 3#64 = _
      rw [hpc, BitVec.add_assoc]
      rfl
    have sc := single hm hmem hpc hl (by rfl : instrAt 36 = some loopCompare) (by decide) (cmpLoopStep s hl) rfl rfl
    have ctr : Cc.eval .ae c.flags = decide (2 * k ≤ 2 ^ i) := by
      change Cc.eval .ae (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags) = _
      rw [compareIsLess, hr, ht, addr_exact (by omega), addr_exact (slots_approx_lt (by omega))]
  case zero =>
    have hin : i = n := by omega
    have take : Cc.eval .ae c.flags = true := by
      rw [ctr, hin]
      exact decide_eq_true (slots_done hslots)
    let t := { c with rip := e.base + addr 46 }
    have sb := single hm (s := c) hmem cpc hl (by rfl : instrAt 39 = some loopExit)
      (by decide) (continueExit e c hl cpc hc46 true take) rfl rfl
    refine ⟨t, sc.append sb, rfl, hl, rfl, rfl, rfl, ?_, fun _ _ => rfl⟩
    change s.regs.get .rax = _
    rw [hr, hslots, hin]
  case succ fuel ih =>
    have hii : i < n := by omega
    have take : Cc.eval .ae c.flags = false := by
      rw [ctr]
      exact decide_eq_false (Nat.not_le_of_gt (slots_continue hslots hii))
    let b := { c with rip := e.base + addr 41 }
    let d := next { put b .rax (b.regs.get .rax <<< (1 : Nat)) with
      flags := Flags.shiftFlags .shl .q (b.regs.get .rax) (b.regs.get .rax <<< (1 : Nat)) 1
        (b.oracle.bits b.oracle.cursor) (b.oracle.bits (b.oracle.cursor + 1))
        (b.oracle.bits (b.oracle.cursor + 2)) b.flags
      oracle := { b.oracle with cursor := b.oracle.cursor + 3 } } 3
    let q := { d with rip := e.base + addr 36 }
    have dpc : d.rip = e.base + addr 44 := by
      change e.base + addr 41 + 3#64 = _
      rw [BitVec.add_assoc]
      rfl
    have qkey : q.regs.get .rax = addr (2 ^ (i + 1)) := by
      change (s.regs.set .rax (s.regs.get .rax <<< (1 : Nat))).get .rax = _
      rw [Regs.get_set_same, hr, shiftLow, Nat.pow_succ 2 i]
    have qother (j : GPR) (hj : j ≠ .rax) : q.regs.get j = s.regs.get j := by
      change (s.regs.set .rax _).get j = _
      rw [Regs.get_set_ne _ _ _ _ (Ne.symm hj)]
    have qdf : q.flags.df = s.flags.df := rfl
    obtain ⟨t, walk, pc, live, mem, dir, fs, ra, same⟩ :=
      ih (i + 1) (by omega) q rfl hl hmem qkey ((qother .rcx (by decide)).trans ht)
    have sb := single hm (s := c) hmem cpc hl (by rfl : instrAt 39 = some loopExit)
      (by decide) (continueExit e c hl cpc hc46 false take) rfl rfl
    have sd := single hm (s := b) hmem rfl hl (by rfl : instrAt 41 = some loopDouble)
      (by decide) (shlLoopStep b hl) rfl rfl
    have sj := single hm (s := d) hmem dpc hl (by rfl : instrAt 44 = some loopBack)
      (by decide) (backStep e d hl dpc hc36) rfl rfl
    refine ⟨t, ?_, pc, live, mem, dir.trans qdf, fs, ra, fun j hj => (same j hj).trans (qother j hj)⟩
    simpa only [loopPath, loopContinue, List.replicate_succ, List.flatten_cons,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      (sc.append (sb.append (sd.append (sj.append walk))))

end Lantern.Proofs.X86_64.lantern_seen_size

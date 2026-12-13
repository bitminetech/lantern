import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Replay

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 10000000

inductive Term where
  | validators | votes | roots | attestations
  deriving DecidableEq

def Term.start : Term → Nat
  | .validators => 36
  | .votes => 55
  | .roots => 74
  | .attestations => 93

def Term.stride : Term → Nat
  | .validators => 136
  | .votes => 72
  | .roots => 32
  | .attestations => 848

def Term.productJump (t : Term) : Nat := 116 - (t.start + 10)
def Term.totalJump (t : Term) : Nat := 116 - (t.start + 15)

abbrev termAdd : Instr := add64 .r15 (.reg .rax) 3

theorem Term.checkedInstructions (t : Term) (p : Preset) :
    instrAt p t.start = some (move32Imm .rcx (addr t.stride)) ∧
    instrAt p (t.start + 5) = some multiply ∧
    instrAt p (t.start + 8) = some (carryJump t.productJump) ∧
    instrAt p (t.start + 10) = some termAdd ∧
    instrAt p (t.start + 13) = some (carryJump t.totalJump) := by
  cases t <;> cases p <;> decide

theorem Term.bounds (t : Term) :
    t.start + 15 ≤ 116 ∧ t.stride < 2 ^ 64 ∧
    Value.trunc .d (addr t.stride) = addr t.stride := by
  cases t <;> decide

def Term.steps (t : Term) (e : Env) (productTooLarge : Bool) : List (Val × Instr) :=
  [(e.base + addr t.start, move32Imm .rcx (addr t.stride)),
   (e.base + addr (t.start + 5), multiply),
   (e.base + addr (t.start + 8), carryJump t.productJump)] ++
  if productTooLarge then [] else
    [(e.base + addr (t.start + 10), termAdd),
     (e.base + addr (t.start + 13), carryJump t.totalJump)]

def Cursor.reindex {e : Env} {p : Preset} {s : Cpu} {off off' : Nat}
    (c : Cursor e p s off) (h : off = off') : Cursor e p s off' :=
  ⟨c.state, h ▸ c.pc, c.live, c.mem, c.rsp, c.direction, c.floating, c.loaded⟩

def termObservations (b : Bool) : List Observation :=
  List.replicate (if b then 3 else 5) (112,[])

theorem replayTerm {e : Env} {p : Preset} {s : Cpu}
    (hm : Match e p) (frame : FrameReady e s) (term : Term) (c : Cursor e p s term.start)
    (count total : Nat) (hc : count < 2 ^ 64) (ht : total < 2 ^ 64)
    (hr : c.state.regs.get .rax = addr count) (ha : c.state.regs.get .r15 = addr total) :
    let product := count * term.stride
    let sum := total + product
    ∃ v : Cursor e p s (if 2 ^ 64 ≤ sum then 116 else term.start + 15),
      Traced e c.state (term.steps e (decide (2 ^ 64 ≤ product))) v.state
        (termObservations (decide (2 ^ 64 ≤ product))) ∧
      (sum < 2 ^ 64 → v.state.regs.get .r15 = addr sum) ∧
      v.state.regs.get .rbp = c.state.regs.get .rbp ∧
      v.state.regs.get .r12 = c.state.regs.get .r12 := by
  dsimp only
  obtain ⟨h0, h1, h2, h3, h4⟩ := term.checkedInstructions p
  obtain ⟨hb, hk, htrunc⟩ := term.bounds
  have hstep : step (move32Imm .rcx (addr term.stride)) c.state =
      next (put c.state .rcx (addr term.stride)) 5 := by
    rw [nextStepMove32 c.state _ _ c.live, htrunc]
  obtain ⟨l, hl⟩ := retireWriteReg hm c h0 (by change term.start + 5 ≤ 136; omega)
    .rcx _ (by decide) hstep
  have hlx : l.next.state.regs.get .rax = addr count := by
    rw [hl]; exact (regs_set_ne _ .rcx .rax (by decide) _).trans hr
  have hlc : l.next.state.regs.get .rcx = addr term.stride := by
    rw [hl]
    change (c.state.regs.set .rcx (addr term.stride)).get .rcx = _
    exact regs_set_same _ _ _
  have hla : l.next.state.regs.get .r15 = addr total := by
    rw [hl]; exact (regs_set_ne _ .rcx .r15 (by decide) _).trans ha
  have hlb : l.next.state.regs.get .rbp = c.state.regs.get .rbp := by
    rw [hl]; exact regs_set_ne _ .rcx .rbp (by decide) _
  have hlo : l.next.state.regs.get .r12 = c.state.regs.get .r12 := by
    rw [hl]; exact regs_set_ne _ .rcx .r12 (by decide) _
  obtain ⟨mu, hmu⟩ := retireMultiply hm l.next h1 (by change term.start + 5 + 3 ≤ 136; omega)
  have hmuPC : (term.start + 5) + 3 = term.start + 8 := by omega
  have hmuC : mu.next.state.flags.cf = decide (2 ^ 64 ≤ count * term.stride) := by
    rw [hmu]
    change Value.mulOverflow .q (l.next.state.regs.get .rax) (l.next.state.regs.get .rcx) = _
    rw [hlx, hlc, productCarry hc hk]
  have hmuP : mu.next.state.regs.get .rax = addr (count * term.stride) := by
    rw [hmu]
    change ((l.next.state.regs.set .rax _).set .rdx _).get .rax = _
    rw [regs_set_ne _ .rdx .rax (by decide), regs_set_same, hlx, hlc, lowProduct hc hk]
  have hmuA : mu.next.state.regs.get .r15 = addr total := by
    rw [hmu]
    change ((l.next.state.regs.set .rax _).set .rdx _).get .r15 = _
    rw [regs_set_ne _ .rdx .r15 (by decide), regs_set_ne _ .rax .r15 (by decide), hla]
  have hmuB : mu.next.state.regs.get .rbp = c.state.regs.get .rbp := by
    rw [hmu]
    change ((l.next.state.regs.set .rax _).set .rdx _).get .rbp = _
    rw [regs_set_ne _ .rdx .rbp (by decide), regs_set_ne _ .rax .rbp (by decide), hlb]
  have hmuO : mu.next.state.regs.get .r12 = c.state.regs.get .r12 := by
    rw [hmu]
    change ((l.next.state.regs.set .rax _).set .rdx _).get .r12 = _
    rw [regs_set_ne _ .rdx .r12 (by decide), regs_set_ne _ .rax .r12 (by decide), hlo]
  have hbh : term.start + 8 + 2 + term.productJump = 116 := by
    unfold Term.productJump
    omega
  have hbs : term.start + 13 + 2 + term.totalJump = 116 := by
    unfold Term.totalJump
    omega
  by_cases hp : 2 ^ 64 ≤ count * term.stride
  · have hcarry : mu.next.state.flags.cf = true := hmuC.trans (decide_eq_true hp)
    obtain ⟨j, hj⟩ := retireCarry hm mu.next (hmuPC ▸ h2) (by omega) true hcarry
    have hsum : 2 ^ 64 ≤ total + count * term.stride := by omega
    have he : (if true = true then 116 else term.start + 5 + 3 + 2) =
        (if 2 ^ 64 ≤ total + count * term.stride then 116 else term.start + 15) := by simp [hsum]
    refine ⟨j.next.reindex he, ?_, fun hf => by omega, ?_, ?_⟩
    all_goals dsimp only [Cursor.reindex]
    · simpa only [Term.steps, termObservations, List.replicate_succ, List.replicate_zero, hp, decide_true, ite_true, List.cons_append, List.nil_append,
        hmuPC] using ((l.traced frame (a := []) rfl).append (mu.traced frame (a := []) rfl)).append (j.traced frame (a := []) rfl)
    · rw [hj]; exact hmuB
    · rw [hj]; exact hmuO
  · have hcarry : mu.next.state.flags.cf = false := hmuC.trans (decide_eq_false hp)
    obtain ⟨j, hj⟩ := retireCarry hm mu.next (hmuPC ▸ h2) (by omega) false hcarry
    have hjx : j.next.state.regs.get .rax = addr (count * term.stride) := by rw [hj]; exact hmuP
    have hja : j.next.state.regs.get .r15 = addr total := by rw [hj]; exact hmuA
    have hstep := nextStepAddReg j.next.state .r15 .rax j.next.live
    obtain ⟨add, hadd⟩ := retireSum hm j.next (by simpa only [Bool.false_eq_true, ite_false, hmuPC] using h3)
      (by change (term.start + 5 + 3) + 2 + 3 ≤ 136; omega) .r15 _ (by decide) hstep
    have hflag : add.next.state.flags.cf = decide (2 ^ 64 ≤ total + count * term.stride) := by
      rw [hadd]
      change (Flags.add .q (j.next.state.regs.get .r15) (j.next.state.regs.get .rax) j.next.state.flags).cf = _
      rw [hja, hjx, sumCarry ht (by omega)]
    have haddPC : (if false = true then 116 else term.start + 5 + 3 + 2) + 3 = term.start + 13 := by
      rfl
    obtain ⟨j2, hj2⟩ := retireCarry hm add.next (by simpa only [haddPC] using h4) (by omega) _ hflag
    have hfinPC : (if decide (2 ^ 64 ≤ total + count * term.stride) = true then 116
        else ((if false = true then 116 else term.start + 5 + 3 + 2) + 3) + 2) =
        (if 2 ^ 64 ≤ total + count * term.stride then 116 else term.start + 15) := by
      simp only [haddPC, decide_eq_true_eq]
    refine ⟨j2.next.reindex hfinPC, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only [Cursor.reindex]
    · have hrun := (((l.traced frame (a := []) rfl).append (mu.traced frame (a := []) rfl)).append (j.traced frame (a := []) rfl)).append
        ((add.traced frame (a := []) rfl).append (j2.traced frame (a := []) rfl))
      simpa only [Term.steps, termObservations, List.replicate_succ, List.replicate_zero, hp, decide_false, Bool.false_eq_true, ite_false,
        List.cons_append, List.nil_append, hmuPC] using hrun
    · intro _
      rw [hj2, hadd]
      change (j.next.state.regs.set .r15 _).get .r15 = _
      rw [regs_set_same, hja, hjx, addrPlus]
    · rw [hj2, hadd]
      change (j.next.state.regs.set .r15 _).get .rbp = _
      rw [regs_set_ne _ .r15 .rbp (by decide), hj]
      exact hmuB
    · rw [hj2, hadd]
      change (j.next.state.regs.set .r15 _).get .r12 = _
      rw [regs_set_ne _ .r15 .r12 (by decide), hj]
      exact hmuO

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

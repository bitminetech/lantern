import LanternProofs.RISCV64.StorePrune.Program
import LanternProofs.RISCV64.lantern_get_seed.Equal
import LanternProofs.RISCV64.lantern_committee_key.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {pr : Preset} {canRead : Addr → Nat → Bool}

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed pr canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ 452)
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ 452 ∨ off % 4 = 2)
    (i : instruction) (wide : isRVC (half pr off) = true) (decode : Dec16 pr m off i)
    (retire : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hb := hpl.aligned
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have win4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro ha
    apply (hpc ▸ hpl.window.offset ?_)
    rcases hroom with h | h
    · exact h
    · have hn : s.pc.toNat % 4 ≠ 0 := by rw [hpcNat]; omega
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt] at ha
      rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod,
        beq_iff_eq] at ha
      exact (hn (by exact_mod_cast ha)).elim
  exact stepScalar_rvc m m' s agree b hpc2 win2 win4
    (fun _ => hpc ▸ fetchSpan hpl (by omega)) (fun align => hpc ▸ fetchSpan hpl (by
      rcases hroom with h | h
      · exact h
      · have hw := win4 align
        have hn : s.pc.toNat % 4 ≠ 0 := by rw [hpcNat]; omega
        simp only [is_aligned_vaddr, Sail.BitVec.toNatInt] at align
        rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, beq_iff_eq] at align
        exact (hn (by exact_mod_cast align)).elim))
    _ (hpc ▸ loaded_read2 hpl.loaded hr) wide i decode retire
def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_C (.C_LD (imm,.Cregidx base,.Cregidx rd)) =>
    cpuPut (cpuAdvance s 2) (BitVec.ofNat 5 (8+rd.toNat))
      (read64Mem s.mem (s.reg (BitVec.ofNat 5 (8+base.toNat)) + (imm +++ 0#3).zeroExtend 64))
  | .Make_instruction_I (.ITYPE (imm,.Regidx rs,.Regidx rd,.ANDI)) =>
    cpuPut (cpuAdvance s 4) rd (s.reg rs &&& imm.signExtend 64)
  | .Make_instruction_S (.STORE (v,.Regidx rs,.Regidx base,4)) =>
    {cpuAdvance s 4 with mem := store32Mem s.mem (s.reg base + v.signExtend 64) ((s.reg rs).setWidth 32)}
  | .Make_instruction_C (.C_SLLI (imm,.Regidx rd)) =>
    cpuPut (cpuAdvance s 2) rd (s.reg rd <<< imm.toNat)
  | .Make_instruction_C (.C_J imm) => {s with pc := s.pc + (imm +++ 0#1).signExtend 64}
  | .Make_instruction_C (.C_BNEZ (imm,.Cregidx r)) =>
    if s.reg (BitVec.ofNat 5 (8+r.toNat)) ≠ 0 then {s with pc := s.pc + (imm +++ 0#1).signExtend 64}
    else cpuAdvance s 2
  | .Make_instruction_C (.C_BEQZ (imm,.Cregidx r)) =>
    if s.reg (BitVec.ofNat 5 (8+r.toNat)) = 0 then {s with pc := s.pc + (imm +++ 0#1).signExtend 64}
    else cpuAdvance s 2
  | .Make_instruction_C (.C_JR (.Regidx r)) => {s with pc := s.reg r &&& ~~~(1#64)}
  | .Make_instruction_C _ | .Make_instruction_U _ | .Make_instruction_J _ =>
    Lantern.RISCV64.lantern_get_seed.cpuStep s i
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx d,.SLTU)) =>
    cpuPut (cpuAdvance s 4) d (if (s.reg x).toNat < (s.reg y).toNat then 1 else 0)
  | _ => lantern_committee_key.cpuStep s i

def record (s : CPU) (i : instruction) : Event :=
  match i with
  | .Make_instruction_C (.C_LD (imm,.Cregidx base,_)) =>
      ⟨s.pc,s.reg 2,[⟨false,s.reg (BitVec.ofNat 5 (8+base.toNat)) + (imm +++ 0#3).zeroExtend 64,8⟩],none⟩
  | .Make_instruction_S (.STORE (v,_,.Regidx base,n)) =>
      ⟨s.pc,s.reg 2,[⟨true,s.reg base + v.signExtend 64,n.toNat⟩],none⟩
  | _ => Lantern.RISCV64.lantern_get_seed.mkEvent s i

inductive Walk : SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {u v : SailMachine} {s : CPU} {i : instruction} :
    stepScalar.run u = .ok (some i) v → isRetInst i = true →
    StateAgrees ramWindowPred v (cpuStep s i) →
    Walk u s v (cpuStep s i) [record s i]
  | step {u v w : SailMachine} {s f : CPU} {i : instruction} {tr : List Event} :
    stepScalar.run u = .ok (some i) v → isRetInst i = false →
    StateAgrees ramWindowPred v (cpuStep s i) →
    Walk v (cpuStep s i) w f tr → Walk u s w f (record s i :: tr)

theorem Walk.unique {u v w : SailMachine} {s t r : CPU} {xs ys : List Event}
    (x : Walk u s v t xs) (y : Walk u s w r ys) :
    v = w ∧ t = r ∧ xs = ys := by
  induction x generalizing w r ys with
  | last step ret ag =>
    cases y with
    | last st _ _ => rw [step] at st; cases st; exact ⟨rfl,rfl,rfl⟩
    | step st nr _ _ => rw [step] at st; cases st; simp [ret] at nr
  | step hs nr ag rest ih =>
    cases y with
    | last st ret _ => rw [hs] at st; cases st; simp [ret] at nr
    | step st _ _ next =>
      rw [hs] at st
      cases st
      obtain ⟨rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl⟩

structure Setup where
  base : Addr
  pr : Preset
  cpu : CPU
  sail : SailMachine

def Setup.env (e : Setup) : Env :=
  ⟨e.sail,e.cpu,e.base,452,0,96,fun _ => "",
   StateAgrees ramWindowPred e.sail e.cpu,ScalarBoard e.sail,
   RAMWindow e.base 452,Placed e.pr ramWindowPred e.base e.cpu.mem,
   ramWindowPred,ramWindowPred,Walk⟩

structure Admitted (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  preset : e.pr = a.preset
  entry : Admissible (argsList a) 96 (Readable a) (Writable a) e.env m
  scratch : ∀ q, Within a.scratch a.room q → ¬stack e.env q
  data : ∀ q, Within a.store a.extent q → ¬image e.env q

def machine : Lantern.Contract.Machine Args where
  Env := Setup
  Final := Final
  admissible := Admitted
  stack e := stack e.env
  exec e := Exec e.env
  returned e := Returned e.env
  samePublic e f := SamePublic e.env f.env


def stepBound (_ : Lantern.Reference.Memory) (a : Args) := budget a

end Lantern.Proofs.RISCV64.StorePrune

import LanternProofs.RISCV64.PtcVote.Head

noncomputable section
namespace Lantern.Proofs.RISCV64.PtcVote

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}


open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open Lantern.Reference.ProduceCopyBits (octetIndex bitIndex)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args}

set_option maxHeartbeats 1400000
def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => [quiet e 14,quiet e (off a.preset 16),writeLog e (off a.preset 134) a.out,
      quiet e (off a.preset 138),quiet e (off a.preset 140)]
  | j+1 => quiet e 14 :: quiet e (off a.preset 16) :: (bodyLog e m a i ++ loopLog e m a (i+1) j)

theorem exitRun (he : Entry m a) (ha : admitted e m a)
    (h : Row e m a (size a) (count m a (size a)) (off a.preset 134) u s) :
    Runs e m a u s [writeLog e (off a.preset 134) a.out,
      quiet e (off a.preset 138),quiet e (off a.preset 140)] := by
  have H := h.atPC
  have ptr : s.reg 17 + (0#12).signExtend 64 = addr a.out := by rw [h.out];exact BitVec.add_zero _
  obtain ⟨u138,f134,H138,w⟩ := write ha H (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    6 17 0 a.out _ ptr h.total he.outFit he.outAligned ha.2.2.2.2.2 (countFits _ _ _)
    (fun _ hq => .inr hq) (by cases a.preset <;> decide) (decode134 _ _ H.board)
  let s138 := {cpuAdvance s 4 with mem := store64Mem s.mem (addr a.out) (addr (count m a (size a)))}
  obtain ⟨u140,f138,H140⟩ := setShort (s := s138) H138 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i138) (by cases a.preset <;> decide) (decode138 _ _ H138.board)
    (retire138 _ _ H138.agree H138.board) rfl 10 (0#64) (by decide) (rfl)
    (ev := quiet e (off a.preset 138)) (Event.mk.injEq .. |>.mpr ⟨H138.pc,H138.sp,rfl,rfl⟩)
  let s140 := cpuPut (cpuAdvance s138 2) 10 (0#64)

  have ok : Post m a (s140.reg 10).toNat s140.mem := by
    rw [show s140.reg 10 = 0#64 from putSelf _ _ _ _ (by decide)]
    exact after he h.done w
  exact f134.pre (f138.pre (close ha H140 ok))

theorem loop (he : Entry m a) (ha : admitted e m a) (n i : Nat)
    (h : Row e m a i (count m a i) 14 u s) (eq : i+n = size a) :
    Runs e m a u s (loopLog e m a i n) := by
  induction n generalizing i u s with
  | zero =>
    simp only [Nat.add_zero] at eq
    subst i
    obtain ⟨v,t,row,pre⟩ := head (Nat.le_refl _) h
    rw [ite_eq_right (Nat.lt_irrefl _)] at row
    exact pre _ (exitRun he ha row)
  | succ j ih =>
    have hi : i < size a := by omega
    obtain ⟨v,t,row,pre⟩ := head (Nat.le_of_lt hi) h
    rw [ite_eq_left hi] at row
    obtain ⟨w,b,hb,c⟩ := body he ha hi row
    rw [loopLog]
    exact pre _ (c _ (ih (i+1) hb (by omega)))

end Lantern.Proofs.RISCV64.PtcVote

import LanternProofs.RISCV64.PtcVote.Check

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

theorem nextRow (hv : Values m a i n s) (H : Ready e a.preset (off a.preset 130) u s)
    (prog : Progress m a s.mem (i+1)) :
    ∃ w t, Row e m a (i+1) n 14 w t ∧ ∀ l, Runs e m a w t l →
      Runs e m a u s (quiet e (off a.preset 130) :: quiet e (off a.preset 132) :: l) := by
  obtain ⟨u132,f130,H132⟩ := setShort H (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    i130 (by cases a.preset <;> decide) (decode130 _ _ H.board) (retire130 _ _ H.agree H.board)
    rfl 5 (addr (i+1)) (by decide) (by
      change cpuPut (cpuAdvance s 2) 5 (s.reg 5 + 1) = _
      rw [hv.ix,plusOne])
    (ev := quiet e (off a.preset 130)) (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩)
  let s132 := cpuPut (cpuAdvance s 2) 5 (addr (i+1))
  have cpu : cpuStep s132 (i132 a.preset) = {s132 with pc := pcAt e 14} := by
    change {s132 with pc := s132.pc + ((if a.preset = Preset.minimal then -59#11 else -60#11) ++ 0#1).signExtend 64} = _
    rw [H132.pc,pcAt,BitVec.add_assoc]
    cases a.preset <;> rfl
  obtain ⟨u14,f132,H14⟩ := shortBranch H132 (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    (i132 a.preset) (by cases a.preset <;> decide) (decode132 _ _ H132.board)
    (retire132 _ _ _ H132.agree H132.board (H132.even (by cases a.preset <;> decide)
      (by cases a.preset <;> decide))) rfl 14 cpu rfl
  have vals : Values m a (i+1) n s132 := by
    constructor <;> simp (config := {decide := true}) only [s132,hv.node,hv.ptc,hv.validator,hv.payload,hv.data,hv.yes,hv.ix,hv.total,hv.out,putOther,putSelf]
  exact ⟨_,_,moved vals H14 prog rfl rfl,fun _ tail => f130.pre (f132.pre tail)⟩

def bodyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  quiet e (off a.preset 20) :: quiet e (off a.preset 24) :: readLog e (off a.preset 26) (a.ptc + i*8) ::
    quiet e (off a.preset 30) :: (matchLog e m a i ++ [quiet e (off a.preset 130),quiet e (off a.preset 132)])

theorem body (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    (h : Row e m a i (count m a i) (off a.preset 20) u s) :
    ∃ w t, Row e m a (i+1) (count m a (i+1)) 14 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (bodyLog e m a i ++ l) := by
  obtain ⟨_,_,h30,val,c20⟩ := fetchMember he ha hi h
  obtain ⟨_,_,hv,H,prog,c30⟩ := check he ha hi h30 val
  obtain ⟨w,t,r,c130⟩ := nextRow hv H prog
  refine ⟨w,t,r,?_⟩
  intro l tail
  simp only [bodyLog,List.cons_append,List.append_assoc,List.nil_append]
  exact c20 _ (c30 _ (c130 _ tail))

end Lantern.Proofs.RISCV64.PtcVote

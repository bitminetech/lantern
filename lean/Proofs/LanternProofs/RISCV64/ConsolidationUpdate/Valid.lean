import LanternProofs.RISCV64.ConsolidationUpdate.Layer

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

variable {l : Site}
def Valid (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) :=
  Admissible (Lantern.Reference.BalanceChurn.argsList (childArgs a (tmp e))) (depth a)
    (reads a s.mem (tmp e)) (Within (tmp e) 8) (sub e a l u s) s.mem

theorem inImage (ha : admitted e m a) {q : Addr} (im : image (sub e a l u s) q) :
    image e q := by
  apply childImage ha
  unfold sub at im
  unfold extent
  split at im
  next g =>
    rw [ite_eq_left g]
    change Within (target e a).toNat 64 q at im
    unfold Within at *;omega
  next g =>
    rw [ite_eq_right g]
    change Within (target e a).toNat 54 q at im
    unfold Within at *;omega

theorem enter (ha : admitted e m a) (he : Entry .consolidation m a) (hl : Layout e a l)
    (h : Call e m a u s) : Valid e a l u s := by
  have inp := h.inputs ha he
  let c := sub e a l u s
  have mem : c.cpu = s := by unfold c sub;split <;> rfl
  have cr : c.canRead = e.canRead := by unfold c sub;split <;> rfl
  have cw : c.canWrite = e.canWrite := by unfold c sub;split <;> rfl
  have fit : low e < 2^64 := by have := lowFit ha;unfold Fits at *;omega
  have sp : (c.cpu.reg 2).toNat = low e := by rw [mem,h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  have same : ∀ i < size a, s.mem (target e a + addr i) = bytes a l i := by
    intro i hi
    have lt : i < extent a := by unfold size at hi;unfold extent;split at hi <;> split <;> first | contradiction | omega
    have im := childImage ha (Lantern.Proofs.RISCV64.ActivationChurn.byteIn hl.placed lt)
    exact ((h.original _ (fun sk => (ha.2.stackApart _ sk).1 im)).trans
      (ha.2.memory _).symm).trans (hl.loaded i hi)
  have noImg (p : Addr) (st : stack e p) : ¬image c p :=
    fun im => (ha.2.stackApart p st).1 (inImage ha im)
  change Admissible _ _ _ _ c _
  refine {
    board := ?_
    view := ?_
    placed := ?_
    imageRead := ?_
    memory := by rw [mem];exact fun _ => rfl
    pc := ?_
    argCount := by change 4 ≤ 8;decide
    argRegs := ?_
    argFit := ?_
    spAligned := by rw [sp];exact lowAligned ha
    stackBound := by unfold c depth sub;split <;> rfl
    stackRAM := ?_
    raEven := ?_
    stackApart := ?_
    dataApart := fun p hp => noImg p (tmpIn ha hp)
    stackPerm := by rw [cr,cw];exact fun p hp => ha.2.stackPerm p (childStack ha h hp).1
    readPerm := by rw [cr];exact fun p hp => ha.2.readPerm p (childRead he inp hp)
    writePerm := by rw [cr,cw];exact fun p hp => ha.2.stackPerm p (tmpIn ha hp) }
  · unfold c sub;split <;> exact h.live.board
  · have ag : StateAgrees e.canRead u s := by rw [ha.1.read];exact h.live.agree
    unfold c sub;split <;> exact ag
  · have win := hl.placed
    unfold c sub
    split
    next g =>
      simp only [size,bytes,extent,ite_eq_left g] at win same
      exact ⟨win,hl.align,same⟩
    next g =>
      simp only [size,bytes,extent,ite_eq_right g] at win same
      exact ⟨win,hl.align,same⟩
  · have rd := hl.read
    unfold c sub
    split
    next g => rw [extent,ite_eq_left g] at rd;exact rd
    next g => rw [extent,ite_eq_right g] at rd;exact rd
  · rw [mem,h.pc]
    unfold c sub
    split <;> exact (BitVec.add_zero _).symm
  · rw [mem]
    intro i hi
    change i < 4 at hi
    match i with
    | 0 => exact h.state
    | 1 => exact h.cfg
    | 2 => exact h.scratch
    | 3 => exact h.dest
    | n+4 => omega
  · intro z hz
    change z ∈ [a.state,a.config,a.scratch,tmp e] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ha.2.argFit _ (by simp [argsList])
    · exact ha.2.argFit _ (by simp [argsList])
    · exact ha.2.argFit _ (by simp [argsList])
    · have := lowFit ha;unfold Fits at this;unfold tmp;omega
  · rw [sp]
    have := ha.2.stackRAM
    unfold low depth
    split <;> omega
  · rw [mem,h.ra,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have := h.live.code.aligned
    simp only [BitVec.toNat_ofNat];omega
  · intro p hp
    have inc := childStack ha h hp
    refine ⟨noImg p inc.1,fun rd => (ha.2.stackApart p inc.1).2.1 (childRead he inp rd),?_⟩
    intro wh
    apply inc.2
    unfold tmp Within at *
    omega

end Lantern.Proofs.RISCV64.ConsolidationUpdate

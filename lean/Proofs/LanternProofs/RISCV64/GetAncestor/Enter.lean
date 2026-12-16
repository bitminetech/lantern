import LanternProofs.RISCV64.GetAncestor.Pre


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GetAncestor

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetAncestor

open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}

theorem childRAM (h : Layout g e a l) (v : Valid g e m a) :
    RAMWindow (addr (inner a (tmp g e)).store) (inner a (tmp g e)).extent ∧
      RAMWindow (addr (inner a (tmp g e)).node) 16 ∧
      RAMWindow (addr (inner a (tmp g e)).slot) 8 ∧
      RAMWindow (addr (inner a (tmp g e)).out) 16 := by
  rw [store,extent]
  refine ⟨h.store,?_⟩
  by_cases fg : a.fork = .gloas
  · simp only [inner,ite_eq_left fg]
    exact ⟨by simpa [width,fg] using h.node,h.slot,by simpa [width,fg] using h.out⟩
  have eq : g = false := by simp [h.chosen,fg]
  subst eq
  have hr := v.stackRAM
  change 0x80000000 + 64 ≤ _ ∧ _ at hr
  have fits (d n : Nat) (sz : d+n ≤ 64) :
      RAMWindow (addr (tmp false e+d)) n := by
    unfold RAMWindow tmp loc addr
    rw [BitVec.toNat_ofNat,lowNat v]
    simp only [depth,Bool.false_eq_true,↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega)]
    constructor <;> omega
  simp only [inner,ite_eq_right fg]
  exact ⟨fits 0 16 (by decide),fits 16 8 (by decide),fits 24 16 (by decide)⟩

theorem enter (h : Layout g e a l) (v : Valid g e m a) (he : Entry m a)
    (pre : Pre g e m a l u s) :
    Ancestor.admitted (child e l a u s) s.mem (inner a (tmp g e)) := by
  have ent := (prepared h.chosen v he pre.cells).2
  have write : ∀ p, Within (inner a (tmp g e)).out 16 p →
      e.canRead p 1 = true ∧ e.canWrite p 1 = true := by
    intro p hp
    by_cases st : stack e p
    · exact v.stackPerm p st
    exact v.writePerm p (writeParent h.chosen v st hp)
  have placed' : Ancestor.Placed a.shape e.canRead l.callee s.mem := by
    refine ⟨h.leaf.window,h.leaf.aligned,?_,h.leaf.mapped⟩
    intro j hj
    exact (pre.cells.outside _ (h.perm _ (byteIn h.leaf.window hj)).1).trans
      ((v.memory _).symm.trans (h.leaf.loaded _ hj))
  refine ⟨by rw [shape];exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,h.ram,rfl⟩,?_,childRAM h v⟩
  refine {
    board := pre.board
    view := pre.view
    placed := placed'
    imageRead := h.leaf.mapped
    memory := fun _ => rfl
    pc := by simp [child,pre.pc]
    argCount := by simp [argsList]
    argFit := ?_
    argRegs := ?_
    spAligned := by change (s.reg 2#5).toNat % 16 = 0;rw [pre.sp];exact lowAligned v
    stackBound := rfl
    stackRAM := ?_
    raEven := ?_
    stackApart := ?_
    dataApart := fun p hp pc => (h.perm _ pc).2.2 (write p hp).2
    stackPerm := ?_
    readPerm := ?_
    writePerm := write }
  · intro i hi
    change i < 4 at hi
    match i with
    | 0 => change s.reg 10#5 = addr (inner a (tmp g e)).store;rw [store];exact pre.store
    | 1 => exact pre.node
    | 2 => exact pre.slot
    | 3 => exact pre.out
    | n+4 => omega
  · intro x hx
    simp only [argsList,List.mem_cons,List.not_mem_nil,or_false] at hx
    have n := ent.nodeFit
    have t := ent.slotFit
    have o := ent.outFits
    unfold Fits at n t o
    rcases hx with rfl|rfl|rfl|rfl
    · rw [store];exact v.argFit _ (by simp [argsList])
    all_goals omega
  · change 0x80000000 + 0 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat ≤ 0x100000000
    rw [pre.sp,lowNat v]
    have := v.stackRAM;omega
  · change (s.reg 1#5).toNat % 2 = 0
    rw [pre.ra]
    obtain ⟨_,al,_⟩ := placed h v
    cases g <;> simp [addr,site,BitVec.toNat_add] <;> omega
  · intro p hp
    change (s.reg 2).toNat - 0 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat at hp
    omega
  · intro p hp
    change (s.reg 2).toNat - 0 ≤ p.toNat ∧ p.toNat < (s.reg 2).toNat at hp
    omega
  · intro x hx
    by_cases st : stack e x
    · exact (v.stackPerm x st).1
    exact v.readPerm _ (readParent h.chosen v st hx)

theorem doneView {cr es}
    (walk : Ancestor.SailWalk cr u s w t es) : StateAgrees cr w t := by
  induction walk with
  | last _ _ _ ag => exact ag
  | step _ _ _ _ _ ih => exact ih

end Lantern.Proofs.RISCV64.GetAncestor

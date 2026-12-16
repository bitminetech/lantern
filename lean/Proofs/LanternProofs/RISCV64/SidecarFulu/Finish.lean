import LanternProofs.RISCV64.SidecarFulu.Branches
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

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

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

def endTrace (e : Env) := tick e 110 :: (restoreEvents e.base (buf e) 11 ++ returnEvents e.base (buf e))

structure Exit (e : Env) (m : Lantern.Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (f : Final) (k : Nat) (es : List Event) : Prop where
  walk : Walk ramWindowPred u s f.sail f.cpu es
  sys : SystemRegistersAgree u f.sail
  ret : Returned e f
  ok : (f.cpu.reg 10).toNat = Status.OK
  val : HoldsU64 f.cpu.mem a.out k
  frame : ∀ q, ¬Within (buf e) 128 q → ¬Within a.out 8 q → f.cpu.mem q = m q

theorem Exit.prepend {es fs : List Event} {f : Final} {k : Nat}
    (seg : Segment u s v t es) (z : Exit e m a v t f k fs) :
    Exit e m a u s f k (es ++ fs) :=
  ⟨seg.2 _ _ _ z.walk,seg.1.trans z.sys,z.ret,z.ok,z.val,z.frame⟩

private theorem classifySaved (k : Nat) (h : k ∈ lp64dPreservedRegs) :
    k = 2 ∨ fixed (BitVec.ofNat 5 k) ∨ ∃ j : Fin 11, j.val < 11 ∧ BitVec.ofNat 5 k = savedRegister j := by
  simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem finish (h : Layout g e a l) (v : Valid e m a) {k : Nat} (p : Ready g e m a l u s 110)
    (out : HoldsU64 s.mem a.out k) : ∃ f, Exit e m a u s f k (endTrace e) := by
  have ha := frameEntry h v
  obtain ⟨w,t,pt,keep,zero,st⟩ := run110 p
  obtain ⟨z,b,act,pc,mem,reg,seg⟩ := restoreFrame ha pt.act pt.sp pt.saved pt.pc 11 (by decide)
  have unchanged (r : Reg) (ne : ∀ j : Fin 11, r ≠ savedRegister j) : b.reg r = t.reg r := by
    rw [reg,ite_eq_right];rintro ⟨j,_,eq⟩;exact ne _ eq
  have sp := (unchanged 2#5 (by decide)).trans pt.sp
  have ra : b.reg 1#5 = e.cpu.reg 1#5 := by rw [reg,ite_eq_left (by decide)]
  obtain ⟨j,x,_,ip,mem',sp',reg',walk,sys⟩ := closeAndReturn act pc sp (by rw [ra];exact ha.returnAligned)
  refine ⟨⟨j,x⟩,st.2 _ _ _ (seg.2 _ _ _ walk),st.1.trans (seg.1.trans sys),
    ⟨ip.trans ra,?_⟩,?_,?_,?_⟩
  · intro r hr
    change x.reg _ = _
    rcases classifySaved r hr with rfl|fixedR|saved
    · exact sp'.trans ha.sp.symm
    · rw [reg' _ (by rintro h;exact (by decide : ¬fixed 2#5) (h ▸ fixedR)),reg]
      split
      · rfl
      · exact pt.kept _ fixedR
    · rw [reg' _ (by
        rintro h;obtain ⟨j,_,hj⟩ := saved
        exact (by decide : ∀ j : Fin 11, 2#5 ≠ savedRegister j) j (h.symm.trans hj)),reg,ite_eq_left saved]
  · change (x.reg 10).toNat = _
    rw [reg' _ (by decide),unchanged _ (by decide),zero];rfl
  · change HoldsU64 x.mem _ _
    rw [mem',mem,keep.1];exact out
  · intro q ns no
    change x.mem q = _
    rw [mem',mem];exact pt.outside _ ns no

end Lantern.Proofs.RISCV64.SidecarFulu

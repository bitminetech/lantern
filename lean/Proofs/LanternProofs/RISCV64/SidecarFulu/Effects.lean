import LanternProofs.RISCV64.SidecarFulu.Link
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

def tick (e : Env) (i : Nat) (acc : List DataAccess := []) (target : Option Addr := none) :=
  row e.base (addr (buf e)) i acc target

theorem Ready.put {op : instruction} {r : Reg}
    (p : Ready g e m a l u s i) (st : DoneStep g e.base l u s op)
    (r0 : r ≠ 0) (r2 : r ≠ 2#5) (nf : ¬fixed r) (n : Nat) (x : Addr)
    (eq : cpuStep s op = cpuPut (cpuAdvance s n) r x)
    (ds : List DataAccess) (ev : mkEvent s op = Event.mk s.pc (s.reg 2#5) ds none) :
    ∃ v t, Ready g e m a l v t (i+n) ∧ Plain s t r ∧ t.reg r = x ∧
      Segment u s v t [tick e i ds] := by
  obtain ⟨v,hv,seg⟩ := st
  rw [eq] at hv seg
  rw [ev,p.pc,p.sp] at seg
  have hp := plainPut s n r x
  refine ⟨v,_,⟨p.toSafe.move hp r2 nf,hv,?_⟩,hp,byPut s n x r0,seg⟩
  rw [cpuPut_pc,cpuAdvance_pc,p.pc,pcAdvance]

theorem Ready.branch {op : instruction}
    (p : Ready g e m a l u s i) (st : DoneStep g e.base l u s op)
    (cond : Prop) [Decidable cond]
    (eq : cpuStep s op = {s with pc := e.base + addr (if cond then 110 else i+4)})
    (ev : mkEvent s op = Event.mk s.pc (s.reg 2#5) [] none) :
    ∃ v t, Ready g e m a l v t (if cond then 110 else i+4) ∧
      t.mem = s.mem ∧ (∀ r, t.reg r = s.reg r) ∧ Segment u s v t [tick e i] := by
  obtain ⟨v,hv,seg⟩ := st
  rw [eq] at hv seg
  rw [ev,p.pc,p.sp] at seg
  exact ⟨v,{s with pc := e.base + addr (if cond then 110 else i+4)},⟨⟨p.sp,p.kept,p.saved,p.outside⟩,hv,rfl⟩,rfl,fun _ => rfl,seg⟩

theorem Ready.store {op : instruction}
    (p : Ready g e m a l u s i) (st : DoneStep g e.base l u s op)
    (n off : Nat) (x : Addr) (fit : Fits off 8)
    (apart : ∀ k : Fin 11, Apart (buf e+8*savedIndex k) 8 off 8)
    (dest : ∀ q, Within off 8 q → Within (buf e) 128 q ∨ Within a.out 8 q)
    (ha : FrameEntry g e.base l (buf e) e.cpu)
    (eq : cpuStep s op = {cpuAdvance s n with mem := store64Mem s.mem (addr off) x})
    (ev : mkEvent s op = Event.mk s.pc (s.reg 2#5) [⟨true,addr off,8⟩] none) :
    ∃ v t, Ready g e m a l v t (i+n) ∧
      t.mem = store64Mem s.mem (addr off) x ∧ (∀ r, t.reg r = s.reg r) ∧
      Segment u s v t [tick e i [⟨true,addr off,8⟩]] := by
  obtain ⟨v,hv,seg⟩ := st
  rw [eq] at hv seg
  rw [ev,p.pc,p.sp] at seg
  refine ⟨v,{cpuAdvance s n with mem := store64Mem s.mem (addr off) x},⟨⟨p.sp,p.kept,?_,?_⟩,hv,?_⟩,rfl,fun _ => rfl,seg⟩
  · intro j hj
    exact (readOtherWord _ _ _ _ (stepSlotFits ha.fits (saveWordAt g l j).2.2.2.1) fit
      (apart j)).trans (p.saved j hj)
  · intro q ns no
    exact (store64Mem_outside _ _ _ fit q (fun z => (dest _ z).elim ns no)).trans (p.outside q ns no)
  · change s.pc + addr n = _
    rw [p.pc,pcAdvance]


theorem field (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (p : Ready g e m a l u s i) (arg : s.reg 9 = addr a.sidecar) (k : Nat) (sz : k+8 ≤ 72) (al : k%8 = 0) :
    RAMWindow (s.reg 9 + addr k) 8 ∧ (s.reg 9 + addr k).toNat%8 = 0 ∧
      read64Mem s.mem (s.reg 9 + addr k) = addr (u64At m (a.sidecar+k)) := by
  have room := h.side
  have fit := he.sideFit
  rw [sideSize hf] at room fit
  rw [arg]
  refine ⟨room.offset sz,?_,?_⟩
  · rw [frameAddr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega : a.sidecar+k < 2^64)]
    have := he.sideAlign;omega
  · rw [frameAddr,read64Mem_eq_ofNat_u64At _ _ (by unfold Fits at fit ⊢;omega)]
    apply congrArg addr
    exact u64_same fit (fun q w => p.toSafe.read v he q (.inl (by rwa [sideSize hf]))) sz

end Lantern.Proofs.RISCV64.SidecarFulu

import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Chunk


namespace Lantern.Proofs.X86_64.SidecarFulu

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

variable {mem : Mem}
theorem slotRead {base : Val} {cap d : Nat} {val : Val}
    (fit : Fits base.toNat cap) (hd : d+8 ≤ cap) (saved : Slots base mem.read xs)
    (slot : (d,val) ∈ xs) :
    mem.readSize .q (base + addr d) = val := by
  rw [← address]
  apply BitVec.eq_of_toNat_eq
  rw [BuilderPaymentQuorum.u64At_eq_readSize_q_toNat _ _ (location fit hd).2]
  exact saved _ slot

def bp (g : Bool) (e : Contract.Env) := low g e + addr 8
theorem bpSub (g : Bool) (e : Contract.Env) : bp g e = rsp e - 56#64 := by
  unfold bp low addr rsp
  change _ - 64#64 + 8#64 = _
  bv_omega

def saved (a : Args) : List (Nat × Val) := [(40,addr a.out),(32,addr a.sidecar)]
def pending (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) :=
  [(0,e.base + addr (resume g)),(8,addr (epoch m a))] ++ saved a

theorem copyWord {n : Memory} {d k : Nat} (fit : Fits d 8) (held : HoldsU64 m d k)
    (h : ∀ p, Within d 8 p → n p = m p) : HoldsU64 n d k :=
  ⟨held.1,(u64_same (off := 0) fit h (by decide)).trans held.2⟩

theorem Frame.store (h : Layout g e a c) (v : Valid e m a) (he : Entry m a)
    (f : Frame g e a m mem xs) (sz : ∀ x ∈ xs, x.1+8 ≤ depth g) (val : Val) :
    Frame g e a m (mem.writeSize .q (addr a.out) val) xs ∧
    HoldsU64 (mem.writeSize .q (addr a.out) val).read a.out val.toNat := by
  have same := writeSize_q_unchanged mem a.out val he.outFit
  have outside (q : Val) (hq : Within (low g e).toNat (depth g) q) :=
    same q ((v.stackApart q (lowStack h v hq)).2.2)
  refine ⟨⟨?_,?_,fun p hp no => (same _ no).trans (f.outside p hp no)⟩,
      val.isLt,readLE_write8 _ _ _ he.outFit⟩
  · intro x hx
    apply Eq.trans _ (f.saved x hx)
    apply u64_same (lowFit h v) outside (sz x hx)
  · intro q hq hi
    exact (outside q (by change Within _ 72 _; change _ + 72 ≤ _ at hq; change _ < _ + 72 at hi; unfold Within;omega)).trans
      (f.outer q hq hi)

theorem holdStack {n : Memory} (_h : Layout g e a c) (v : Valid e m a) (he : Entry m a)
    (val : Nat) (held : HoldsU64 mem.read a.out val)
    (same : ∀ p, ¬stack e p → n p = mem.read p) : HoldsU64 n a.out val :=
  copyWord he.outFit held fun p hp => same p fun q => (v.stackApart p q).2.2 hp

theorem holdPush (h : Layout g e a c) (v : Valid e m a) (he : Entry m a)
    (held : HoldsU64 mem.read a.out 0) (d : Nat) (sz : d+8 ≤ depth g) (val : Val) :
    HoldsU64 (mem.writeN (low g e + addr d) val 8).read a.out 0 := by
  rw [← address]
  apply holdStack h v he _ held
  intro p hp
  apply writeSize_q_unchanged _ _ _ (location (lowFit h v) sz).2
  intro w
  exact hp (lowStack h v (by unfold Within loc at *;omega))

theorem Frame.read (v : Valid e m a) (he : Entry m a) (f : Frame g e a m mem xs)
    (p : Val) (hp : readable m a p) : mem.read p = m p := by
  refine f.outside p (fun q => (v.stackApart p q).2.1 hp) ?_
  have s := he.sideApart
  have t := he.sourceApart
  unfold readable Within at hp
  unfold Apart at s t
  unfold Within
  omega

theorem Frame.field (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (f : Frame g e a m mem xs) (d : Nat) (lt : d+8 ≤ 72) :
    mem.readSize .q (addr a.sidecar + addr d) = addr (u64At m (a.sidecar+d)) := by
  unfold addr
  rw [← BitVec.ofNat_add]
  have fit := he.sideFit
  rw [sideSize hf] at fit
  apply BuilderPaymentQuorum.readSize_q_of_agree _ _ _ (by unfold Fits at *;omega)
  intro j hj
  apply f.read v he
  apply Or.inl
  rw [sideSize hf]
  exact byte fit (by omega) (by omega) hj

theorem withinTmp (h : Layout g e a c) (v : Valid e m a) {p : Val}
    (w : Within (tmp g e) 24 p) : stack e p :=
  lowStack h v (by change Within _ 72 _;unfold Within tmp loc at *;omega)

end Lantern.Proofs.X86_64.SidecarFulu

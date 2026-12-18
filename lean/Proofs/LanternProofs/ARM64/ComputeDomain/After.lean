import LanternProofs.ARM64.ComputeDomain.Copy
import LanternProofs.ARM64.ComputeDomain.Exit

namespace Lantern.ARM64.ComputeDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

def body (e : Env) (a : Args) :=
  [ev e 9 (slots e false 16),ev e 10 (rd a.kind 4),ev e 11 (wr a.out 4),ev e 12,
   ev e 13 (rd (dst e) 8),ev e 14 (wr (a.out+4) 8),
   ev e 15 (rd (dst e+8) 8),ev e 16 (wr (a.out+12) 8),
   ev e 17 (rd (dst e+16) 8),ev e 18 (wr (a.out+20) 8),
   ev e 19 (rd (dst e+24) 4),ev e 20 (wr (a.out+28) 4),ev e 21]
def post (e : Env) (a : Args) :=
  [ev e 8] ++ (if required ≤ a.capacity then body e a else []) ++ back e

theorem completed (he : Entry m a) (ha : admitted e m a) (r : Resume e m a t) :
    ∃ f, Walk e t f (post e a) ∧ machine.returned e f ∧
      result m a (get f 0).toNat f.mem.read8 ∧
      ∀ q, ¬Writable a q → ¬stack e q → f.mem.read8 q = m q := by
  by_cases space : required ≤ a.capacity
  case neg =>
    obtain ⟨status,eq⟩ := r.short space
    obtain ⟨u,h,p,mem,reg⟩ := branchStep ha r.ready (.inr ⟨status,rfl⟩)
    obtain ⟨f,w,ret,mm,x⟩ := finish ha h (by rw [mem];exact r.saved.regs)
    rw [post,ite_eq_right space]
    refine ⟨f,p w,ret,?_,?_⟩
    · rw [result,ite_eq_right space,x,reg,status,mm,mem]
      exact ⟨rfl,eq⟩
    · rw [mm,mem];exact r.frame
  obtain ⟨status,digest⟩ := r.enough space
  obtain ⟨u,h9,p8,m9,_⟩ := branchStep ha r.ready (.inl ⟨status,rfl⟩)
  obtain ⟨v,h10,p9,m10,src,out⟩ := loadPtrs ha h9 (by rw [m9];exact r.saved)
  obtain ⟨s12,h12,p10,w,out12,_⟩ := copy4 he ha h10 (by decide) 11 (.inl rfl) 9 0 a.kind 0
    rfl rfl (by rw [src,← BitVec.ofNat_add];rfl) he.kindFit (fun q z => ha.2.readPerm q (.inl z)) out (by decide)
  have kind : readLE t.mem.read8 a.kind 4 = u32At m a.kind := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro j hj
    have hk := inside he.kindFit hj
    exact r.frame _ (he.kindSafe hk) (fun sk => (ha.2.stackApart _ sk).2.1 (.inl hk))
  rw [m10,m9,kind] at w
  obtain ⟨s13,h13,p12,pointer,other,mem⟩ := register ha h12 (by decide) (op := rootPtr)
    rfl rfl rfl 11 (by decide) (addr (dst e)) (by
      rw [rootPtr,addSP,h12.sp]
      exact congrArg (fun x => (put s12 11 x).advancePC) (BitVec.ofNat_add (low e) 32).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  have out13 := (other 10 (by decide) (by decide)).trans out12
  have cp13 : Copied a m (dst e) t.mem.read8 s13.mem.read8 4 := by rw [mem];exact copyKind he w
  have fit : Fits (dst e) 32 := localFit ha (i := 32) (by decide)
  have sep := apart fit he.outFit (by decide) (by decide) (fun q hd ho =>
    (ha.2.stackApart q (inDst ha hd)).2.2 (.inr ho))
  have can (k n : Nat) (lim : k+n ≤ 32) (q : Reference.Address) (z : Within (dst e+k) n q) :
      e.state.mem.canRead q 1 = true := (ha.2.stackPerm q (inDst ha (by unfold Within at *;omega))).1
  obtain ⟨s15,h15,p13,w13,out15,ptr15⟩ := copy8 he ha h13 (by decide) 11 0
    (dst e+0) 4 rfl rfl (by rw [pointer,← BitVec.ofNat_add])
    (by unfold Fits at *;omega) (can 0 8 (by decide)) out13 (by decide)
  have cp15 := cp13.chunk he fit sep (by decide) (n := 8) (by decide) w13
  obtain ⟨s17,h17,p15,w15,out17,ptr17⟩ := copy8 he ha h15 (by decide) 11 8
    (dst e+8) 12 rfl rfl (by rw [ptr15 (by decide),pointer,← BitVec.ofNat_add])
    (by unfold Fits at *;omega) (can 8 8 (by decide)) out15 (by decide)
  have cp17 := cp15.chunk he fit sep (by decide) (n := 8) (by decide) w15
  obtain ⟨s19,h19,p17,w17,out19,ptr19⟩ := copy8 he ha h17 (by decide) 11 16
    (dst e+16) 20 rfl rfl (by rw [ptr17 (by decide),ptr15 (by decide),pointer,← BitVec.ofNat_add])
    (by unfold Fits at *;omega) (can 16 8 (by decide)) out17 (by decide)
  have cp19 := cp17.chunk he fit sep (by decide) (n := 8) (by decide) w17
  obtain ⟨s21,h21,p19,w19,out21,ptr21⟩ := copy4 he ha h19 (by decide) 12 (.inr rfl) 11 24
    (dst e+24) 28 rfl rfl (by rw [ptr19 (by decide),ptr17 (by decide),ptr15 (by decide),pointer,← BitVec.ofNat_add])
    (by unfold Fits at *;omega) (can 24 4 (by decide)) out19 (by decide)
  have cp21 := cp19.chunk he fit sep (by decide) (n := 4) (by decide) w19

  obtain ⟨s22,h22,p21,x,_,mem22⟩ := register ha h21 (by decide)
    (op := movZ 0 0) rfl rfl rfl 0 (by decide) _ (movZStep ..) []
    (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
  have reg : savedRegs e s22.mem.read8 := by
    rw [mem22]
    have safe (i : Nat) (hi : i+8 ≤ 64) :
        u64At s21.mem.read8 (low e+i) = u64At t.mem.read8 (low e+i) :=
      wordEq (localFit ha hi) (fun q hq => cp21.outside q (fun hw =>
        (ha.2.stackApart q (localByte ha hi hq)).2.2 (.inr hw)))
    exact ⟨(safe 0 (by decide)).trans r.saved.regs.1,(safe 8 (by decide)).trans r.saved.regs.2⟩
  obtain ⟨f,wf,ret,mm,val⟩ := finish ha h22 reg
  rw [post,ite_eq_left space]
  refine ⟨f,p8 (p9 (p10 (p12 (p13 (p15 (p17 (p19 (p21 wf)))))))),ret,?_,?_⟩
  · rw [val,x,mm,mem22]
    exact cp21.done space digest
  · rw [mm,mem22]
    exact fun q nw ns => (cp21.outside q (fun z => nw (.inr z))).trans (r.frame q nw ns)

end Lantern.ARM64.ComputeDomain

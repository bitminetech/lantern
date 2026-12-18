import LanternProofs.ARM64.StateCacheInit.Check
namespace Lantern.ARM64.StateCacheInit

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}

def writes (e : Env) (a : Args) := [frameEvent e 13 [⟨false,addr a.validators,8⟩],
  frameEvent e 14 [⟨true,addr (a.cache+8),8⟩],frameEvent e 15 [⟨true,addr (a.cache+16),8⟩],
  frameEvent e 16 [],frameEvent e 17 [],frameEvent e 18 [],frameEvent e 19 []]

theorem fill (ha : admitted e m a) (he : Entry m a) (h : At e a s 13)
    (ok : a.need ≤ a.room) (idx : value s 0 = addr a.validators) (ptr : value s 1 = addr a.cache)
    (cache : ∀ q, Writable a q → s.mem.read8 q = m q) :
    ∃ t, At e a t 20 ∧ Prefix e s t (writes e a) ∧ Prepared m a t.mem.read8 ∧
      value t 0 = addr a.validators ∧ value t 1 = addr a.table ∧ value t 2 = slot e 32 ∧
      value t 3 = addr (a.cache+24) := by
  have val : u64At s.mem.read8 a.validators = a.count := by
    have eq : Lantern.Reference.SrLayout.Preserves m s.mem.read8 a.validators 8 := by
      intro q w
      have r : StateCacheSize.Readable a.seed q := Or.inl w
      exact (h.memory.outside q (he.inputApart r)
        (fun st => (ha.2.stackApart q st).2.1 (.inl r))).trans (ha.2.memory q)
    exact (eq.word he.input.countFit).trans he.input.countEq
  obtain ⟨b,hb,w13,mb,cnt,k13⟩ := readAt ha h (by decide) 9 0 (by decide) rfl he.input.countFit
    idx (fun _ g => Or.inl (Or.inl g)) val
  have pb := (k13 1 (by decide) (by decide)).trans ptr
  obtain ⟨c,hc,w14,mc,k14⟩ := storeAt ha he ok hb (by decide) 9 8 (by decide) rfl pb a.count cnt
  obtain ⟨d,hd,w15,md,k15⟩ := storeAt ha he ok hc (by decide) 31 16 (by decide) rfl
    ((k14 1).trans pb) 0 rfl
  obtain ⟨f,hf,w16,mf,trees,k16⟩ := reg ha hd (by decide) _ rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hd.pc,hd.sp,rfl,rfl⟩) 3 (by decide) (value d 1 + addr 24)
      (SrLayout.addImm _ _ 3 1 24)
  let off := (delta2 e a).signExtend 64 <<< 12
  obtain ⟨g,hg,w17,mg,hi,k17⟩ := reg ha hf (by decide) (.adr true (r 1) off) rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hf.pc,hf.sp,rfl,rfl⟩) 1 (by decide) (page f.pc + off) rfl
  obtain ⟨u,hu,w18,mu,lo,k18⟩ := reg ha hg (by decide) _ rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hg.pc,hg.sp,rfl,rfl⟩) 1 (by decide) _ (pageAdd _ _ (offset a))
  obtain ⟨t,ht,w19,mt,out,k19⟩ := reg ha hu (by decide) _ rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩) 2 (by decide) _ (ptrStep _ _)
  refine ⟨t,ht,(((((w13.append w14).append w15).append w16).append w17).append w18).append w19,
    ?_,?_,?_,?_,?_⟩
  · rw [mt,mu,mg,mf,md,mc,mb]
    have fit := he.roomFit
    have := needBounds a
    unfold Fits at fit
    have fa : Fits (a.cache+8) 8 := by unfold Fits;omega
    have fb : Fits (a.cache+16) 8 := by unfold Fits;omega
    have count : a.count ≤ 2^40 := he.input.countBound
    constructor
    · have same : Lantern.Reference.SrLayout.Preserves
          (s.mem.write64 (addr (a.cache+8)) (addr a.count)).read8
          (((s.mem.write64 (addr (a.cache+8)) (addr a.count)).write64
            (addr (a.cache+16)) (addr 0)).read8) (a.cache+8) 8 :=
        fun _ g => read8_write64_outside _ _ fb _ _ (by unfold Within at *;omega)
      rw [same.word fa]
      exact (readLE_write64 _ _ (addr a.count) fa).trans (Nat.mod_eq_of_lt (by omega))
    · exact readLE_write64 _ _ (addr 0) fb
    · intro q g w
      rw [read8_write64_outside _ _ fb _ _ (by unfold Within at *;omega),
        read8_write64_outside _ _ fa _ _ (by unfold Within at *;omega),cache q g]
  · rw [k19 _ (by decide) (by decide),k18 _ (by decide) (by decide),k17 _ (by decide) (by decide),
      k16 _ (by decide) (by decide),k15,k14,k13 _ (by decide) (by decide),idx]
  · rw [k19 _ (by decide) (by decide),lo,hi,hf.pc]
    change page (e.base+68) + ((delta2 e a).signExtend 64 <<< 12) + (offset a).zeroExtend 64 = _
    rw [ha.1.reach2,BitVec.add_comm (page (e.base+68)),BitVec.sub_add_cancel,joinPage]
  · rw [out,hu.sp];exact slotLow e 32
  · rw [k19 _ (by decide) (by decide),k18 _ (by decide) (by decide),k17 _ (by decide) (by decide),
      trees,k15,k14,pb,← BitVec.ofNat_add]

end Lantern.ARM64.StateCacheInit

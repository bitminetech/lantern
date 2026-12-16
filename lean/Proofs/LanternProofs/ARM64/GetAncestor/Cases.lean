import LanternProofs.ARM64.GetAncestor.Output


namespace Lantern.Proofs.ARM64.GetAncestor

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetAncestor Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Proofs.ARM64.lantern_app_store_slot (event get put getPutSame getPutOther getPc getNext pcAt advancePcAt)
open BuilderPaymentQuorum (canRead_of_perm_mono canWrite_of_perm_eq codeLoaded_of_mem_eq)
open Lantern.Reference.Ancestor (index target)

variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : BitVec 64} {mem : Arm64.Memory} {xs : List (Nat × Lantern.Reference.Address)}

variable {s t : State}

open Lantern.ARM64.Ancestor (floatingState)

theorem completeG (h : Layout true e a c) (v : Valid true e m a) (he : Entry m a)
    (pr : Pre true e m a c s) (z : Back true e a s t) : Done true e m a t := by
  obtain ⟨f,walk,mem,status,abi,fp⟩ := finish h v z.toExit z.pc
  have inp := (prepared h.chosen v he pr.cells).1
  refine ⟨f,walk,abi,fp,?_,?_⟩
  · rw [mem,status]
    exact inp.gloas he (by simpa using h.chosen.symm) z.result
      (fun q w => pr.cells.outside q (fun hs => (v.stackApart q hs).2.2 w))
  · rw [mem]; exact parentFrame h.chosen v pr.cells z.frame

theorem miss (h : Layout false e a c) (v : Valid false e m a) (he : Entry m a)
    (pr : Pre false e m a c s) (z : Back false e a s t)
    (nz : (get t 0).toNat ≠ 0) : Done false e m a t := by
  let u := t.setPC (t.pc + 12#64)
  have pc : u.pc = pcAt e 16 :=
    lantern_app_store_slot.pcForward (i := 13) (s := t) z.pc _ rfl
  have st : Seq e t u ⟨pcAt e 13,low false e,[],none⟩ := by
    apply one z.run (fetch (s := t) h z.loaded 13 (by decide) z.pc branch (decf13 _ _))
      rfl 0 rfl ((cb _ _).trans (ite_eq_right nz))
    rw [h.events]; exact (Event.mk.injEq ..).mpr ⟨z.pc,z.sp,rfl,rfl⟩
  let r := u.setPC (u.pc + 12#64)
  have pc' : r.pc = pcAt e 19 := lantern_app_store_slot.pcForward pc _ rfl
  have st' : Seq e u r ⟨pcAt e 16,low false e,[],none⟩ := by
    apply one (s := u) z.run (fetch (s := u) h z.loaded 16 (by decide) pc branch (decf16 _ _))
      rfl 0 rfl ((cb _ u).trans (ite_eq_right nz))
    rw [h.events]; exact (Event.mk.injEq ..).mpr ⟨pc,z.sp,rfl,rfl⟩
  have ex : Exit false e r := ⟨z.run,z.sp,z.kept,z.fp,z.slots,z.perm,z.lazy,z.loaded⟩
  obtain ⟨f,walk,mem,status,abi,fp⟩ := finish h v ex pc'
  have inp := (prepared h.chosen v he pr.cells).1
  have ng : a.fork ≠ .gloas := by simpa using h.chosen.symm
  refine ⟨f,?_,abi,fp,?_,?_⟩
  · rw [decide_eq_false nz]
    exact st _ _ (st' _ _ walk)
  · rw [mem,status]
    apply inp.early he ng z.result (fun h => (nz h).elim)
    intro _ x hx
    have ns : ¬stack e x := fun hs => (v.stackApart x hs).2.2 hx
    refine (z.frame x ?_).trans (pr.cells.outside x ns)
    rw [inner,ite_eq_right ng]
    intro w
    apply ns;apply lowStack v
    change Within (tmp false e+24) 16 x at w
    change Within _ 64 _
    unfold tmp loc Within at *
    omega
  · rw [mem];exact parentFrame h.chosen v pr.cells z.frame

theorem hit (h : Layout false e a c) (v : Valid false e m a) (he : Entry m a)
    (pr : Pre false e m a c s) (z : Back false e a s t)
    (zero : (get t 0).toNat = 0) : Done false e m a t := by
  have pc13 : t.pc = pcAt e 13 := z.pc
  have ex13 := z.toExit
  let s14 := t.advancePC
  have st13 : Seq e t s14 ⟨pcAt e 13,low false e,[],none⟩ := by
    apply one (s := t) ex13.run (fetch (s := t) h ex13.loaded 13 (by decide) pc13 (branch) (decf13 _ _))
      rfl 0 rfl ((cb _ t).trans (ite_eq_left zero))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc13,ex13.sp,rfl,rfl⟩
  have pc14 : s14.pc = pcAt e 14 := advancePcAt (s := t) pc13
  have ex14 : Exit false e s14 := ⟨z.run,z.sp,ex13.kept,z.fp,z.slots,z.perm,z.lazy,z.loaded⟩
  let s15 := (put s14 1 (s14.mem.read64 (low false e + addr 40))).advancePC
  have st14 : Seq e s14 s15 ⟨pcAt e 14,low false e,[⟨false,low false e + addr 40,8⟩],none⟩ := by
    apply one (s := s14) ex14.run (fetch (s := s14) h ex14.loaded 14 (by decide) pc14 (read 1 .sp 40) (decf14 _ _))
      rfl 0 rfl (reload v ex14 1 40 (by decide))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc14,ex14.sp,by dsimp only [dataAccesses,read,evalAddrMode,State.readReg64];rw [ex14.sp];rfl,rfl⟩
  have pc15 : s15.pc = pcAt e 15 := advancePcAt (s := s14) pc14
  have ex15 : Exit false e s15 := ⟨z.run,z.sp,fun r lo hi => (regKeep lo hi 1 (by decide) s14 _).trans (ex14.kept r lo hi),z.fp,z.slots,z.perm,z.lazy,z.loaded⟩
  let s16 := (put s15 7 (s15.mem.read64 (low false e + addr 48))).advancePC
  have st15 : Seq e s15 s16 ⟨pcAt e 15,low false e,[⟨false,low false e + addr 48,8⟩],none⟩ := by
    apply one (s := s15) ex15.run (fetch (s := s15) h ex15.loaded 15 (by decide) pc15 (read 7 .sp 48) (decf15 _ _))
      rfl 0 rfl (reload v ex15 7 48 (by decide))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc15,ex15.sp,by dsimp only [dataAccesses,read,evalAddrMode,State.readReg64];rw [ex15.sp];rfl,rfl⟩
  have pc16 : s16.pc = pcAt e 16 := advancePcAt (s := s15) pc15
  have ex16 : Exit false e s16 := ⟨z.run,z.sp,fun r lo hi => (regKeep lo hi 7 (by decide) s15 _).trans (ex15.kept r lo hi),z.fp,z.slots,z.perm,z.lazy,z.loaded⟩
  let s17 := s16.advancePC
  have st16 : Seq e s16 s17 ⟨pcAt e 16,low false e,[],none⟩ := by
    apply one (s := s16) ex16.run (fetch (s := s16) h ex16.loaded 16 (by decide) pc16 (branch) (decf16 _ _))
      rfl 0 rfl ((cb _ s16).trans (ite_eq_left zero))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc16,ex16.sp,rfl,rfl⟩
  have pc17 : s17.pc = pcAt e 17 := advancePcAt (s := s16) pc16
  have ex17 : Exit false e s17 := ⟨z.run,z.sp,ex16.kept,z.fp,z.slots,z.perm,z.lazy,z.loaded⟩
  let s18 := (put s17 3 (s17.mem.read64 (low false e + addr 56))).advancePC
  have st17 : Seq e s17 s18 ⟨pcAt e 17,low false e,[⟨false,low false e + addr 56,8⟩],none⟩ := by
    apply one (s := s17) ex17.run (fetch (s := s17) h ex17.loaded 17 (by decide) pc17 (read 3 .sp 56) (decf17 _ _))
      rfl 0 rfl (reload v ex17 3 56 (by decide))
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc17,ex17.sp,by dsimp only [dataAccesses,read,evalAddrMode,State.readReg64];rw [ex17.sp];rfl,rfl⟩
  have pc18 : s18.pc = pcAt e 18 := advancePcAt (s := s17) pc17
  have ex18 : Exit false e s18 := ⟨z.run,z.sp,fun r lo hi => (regKeep lo hi 3 (by decide) s17 _).trans (ex17.kept r lo hi),z.fp,z.slots,z.perm,z.lazy,z.loaded⟩
  let val := t.mem.read64 (low false e + addr 40)
  have dst : get s18 3 = addr a.out := z.out rfl
  let s19 := (s18.setMem (s18.mem.write64 (addr a.out) val)).advancePC
  have st18 : Seq e s18 s19 ⟨pcAt e 18,low false e,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := s18) ex18.run (fetch (s := s18) h ex18.loaded 18 (by decide) pc18 (write 1 (argReg 3) 0) (decf18 _ _))
      rfl 0 rfl (publish v he ex18 dst val rfl)
    rw [h.events]
    exact (Event.mk.injEq ..).mpr ⟨pc18,ex18.sp,by change [DataAccess.mk true (get s18 3 + 0#64) 8] = _; rw [BitVec.add_zero,dst],rfl⟩
  have pc19 : s19.pc = pcAt e 19 := advancePcAt (s := s18) pc18
  obtain ⟨f,walk,mem,status,abi,fp⟩ := finish (s := s19) h v (update h v he ex18 val) pc19
  have inp := (prepared h.chosen v he pr.cells).1
  have ng : a.fork ≠ .gloas := by simpa using h.chosen.symm
  have fit : Fits a.out 8 := by have := he.outFits;have := minWidth a;unfold Fits at *;omega
  refine ⟨f,?_,abi,fp,?_,?_⟩
  · rw [decide_eq_true zero]
    exact st13 _ _ (st14 _ _ (st15 _ _ (st16 _ _ (st17 _ _ (st18 _ _ walk)))))
  · rw [mem,status]
    apply inp.early he ng z.result _ (fun nz => (nz zero).elim)
    intro _
    change u64At (t.mem.write64 (addr a.out) val).read8 a.out = _
    rw [readLE_write64 _ _ _ fit,← read64_toNat_eq_u64At t.mem _ (fun _ => rfl)]
    have eq : addr (tmp false e + 24) = low false e + addr 40 := address _ 40
    rw [eq]
  · intro q nw ns
    rw [mem]
    exact (read8_write64_outside t.mem _ fit val q (fun w => nw (by
      have := minWidth a;unfold Writable Within at *;omega))).trans
      (parentFrame h.chosen v pr.cells z.frame q nw ns)

end Lantern.Proofs.ARM64.GetAncestor

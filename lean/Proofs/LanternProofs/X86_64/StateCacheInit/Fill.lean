import LanternProofs.X86_64.StateCacheInit.Check
namespace Lantern.X86_64.StateCacheInit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCacheInit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

def putLog (e : Env) (a : Args) : Log :=
  [(e.base+addr 51,i12),
    (e.base+addr 54,i13),
    (e.base+addr 58,i14),
    (e.base+addr 66,i15),
    (e.base+addr 70,i16 (displacement e a)),
    (e.base+addr 77,i17)]

def putData (a : Args) : List DataAccess :=
  [⟨false,addr a.validators,8⟩,⟨true,addr (a.cache+8),8⟩,⟨true,addr (a.cache+16),8⟩]

theorem finish (ha : admitted e m a) (he : Entry m a) {s12} (h : Checked e m a s12)
    (ok : a.need ≤ a.room) :
    Runs e m a s12 (putLog e a ++ callPath e a true (leave19 e))
      (putData a ++ callData e a true [⟨false,sp e,8⟩]) ["lantern_sr_layout"] := by
  have h12 : At e s12 51 s12.mem := by simpa [Nat.not_lt.mpr ok] using h.atPc
  have v12ptr := h.idx
  have count : s12.mem.readSize .q (addr a.validators) = addr a.count := by
    have eq : Lantern.Reference.SrLayout.Preserves m s12.mem.read a.validators 8 := by
      intro q g
      have r : StateCacheSize.Readable a.seed q := Or.inl g
      exact (h.frame.outside _ (he.inputApart r) (fun st => (ha.2.stackApart _ st).2.1
        (.inl r))).trans (ha.2.memory _)
    have fit : Fits a.validators 8 := he.input.countFit
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,eq.word fit]
    exact congrArg addr he.input.countEq
  obtain ⟨s13,E12⟩ : ∃ t, t = step (i12) s12 := ⟨_,rfl⟩
  have A12 : accessOf i12 s12 = [⟨false,addr a.validators,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i12,Ea.addr,Ea.offset]
    rw [v12ptr]
  have w12 := prepend ha h12.live h12.pc (loaded ha h12 h.frame) (op:=i12) rfl
    (by change 54 ≤ 102;decide) E12 rfl rfl rfl A12 (heightAt h12.sp (by decide))
  obtain ⟨h13,v12,k12⟩ := i12Write h12 E12
  rw [v12ptr,count] at v12
  have v13ptr := (k12 .rsi (by decide)).trans h.ptr
  obtain ⟨s14,E13⟩ : ∃ t, t = step (i13) s13 := ⟨_,rfl⟩
  have A13 : accessOf i13 s13 = [⟨true,addr (a.cache+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i13,Ea.addr,Ea.offset]
    rw [v13ptr];exact Lantern.Reference.SrLayout.addrPlus _ 8
  have w13 := prepend ha h13.live h13.pc (loaded ha h13 h.frame) (op:=i13) rfl
    (by change 58 ≤ 102;decide) E13 rfl rfl rfl A13 (heightAt h13.sp (by decide))
  obtain ⟨h14,k13⟩ := i13Write h13 E13
  rw [v13ptr,h13.memory,v12,show addr a.cache + 8 = addr (a.cache+8) from
    Lantern.Reference.SrLayout.addrPlus _ 8] at h14
  have f14 := storeFrame (p:=a.cache+8) (v:=addr a.count) ha he ok h.frame (by omega) (by omega)
  have v14ptr : s14.regs.get .rsi = addr a.cache := by rw [k13,v13ptr]
  obtain ⟨s15,E14⟩ : ∃ t, t = step (i14) s14 := ⟨_,rfl⟩
  have A14 : accessOf i14 s14 = [⟨true,addr (a.cache+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset]
    rw [v14ptr];exact Lantern.Reference.SrLayout.addrPlus _ 16
  have w14 := prepend ha h14.live h14.pc (loaded ha h14 f14) (op:=i14) rfl
    (by change 66 ≤ 102;decide) E14 rfl rfl rfl A14 (heightAt h14.sp (by decide))
  obtain ⟨h15,k14⟩ := i14Write h14 E14
  rw [v14ptr,h14.memory,show addr a.cache + 16 = addr (a.cache+16) from
    Lantern.Reference.SrLayout.addrPlus _ 16] at h15
  have f15 := storeFrame (p:=a.cache+16) (v:=0) ha he ok f14 (by omega) (by omega)
  obtain ⟨s16,E15⟩ : ∃ t, t = step (i15) s15 := ⟨_,rfl⟩
  have w15 := prepend ha h15.live h15.pc (loaded ha h15 f15) (op:=i15) rfl
    (by change 70 ≤ 102;decide) E15 rfl rfl rfl (items:=[]) rfl (heightAt h15.sp (by decide))
  obtain ⟨h16,v15,k15⟩ := i15Write h15 E15
  obtain ⟨s17,E16⟩ : ∃ t, t = step (i16 (displacement e a)) s16 := ⟨_,rfl⟩
  have w16 := prepend ha h16.live h16.pc (loaded ha h16 f15) (op:=i16 (displacement e a)) rfl
    (by change 77 ≤ 102;decide) E16 rfl rfl rfl (items:=[]) rfl (heightAt h16.sp (by decide))
  obtain ⟨h17,v16,k16⟩ := i16Write a h16 E16
  obtain ⟨s18,E17⟩ : ∃ t, t = step (i17) s17 := ⟨_,rfl⟩
  have w17 := prepend ha h17.live h17.pc (loaded ha h17 f15) (op:=i17) rfl
    (by change 82 ≤ 102;decide) E17 rfl rfl rfl (items:=[]) rfl (heightAt h17.sp (by decide))
  obtain ⟨h18,v17,k17⟩ := i17Write h17 E17
  have ready : Ready a true := fun _ => ok
  have c : At e s18 (site true) s18.mem := ⟨h18.pc,h18.sp,h18.live,rfl,h18.fp,h18.df⟩
  obtain ⟨t,ht,fr,saved,res,call⟩ := invoke ha he true ready c (h18.memory.symm ▸ f15)
    (by rw [k17 _ (by decide),k16 _ (by decide),k15 _ (by decide),k14,k13,k12 _ (by decide),h.idx])
    ((k17 _ (by decide)).trans v16) (by rw [v17,h17.sp];unfold slot;bv_omega)
    (by rw [k17 _ (by decide),k16 _ (by decide),v15,k14,v14ptr]
        exact Lantern.Reference.SrLayout.addrPlus _ 24)
  have prep : Prepared m a s18.mem.read := by rw [h18.memory];exact prepare he ok h.cache
  have endPath := exitPath19 ha ht fr (by
    intro g hg
    rw [saved g hg]
    refine Eq.trans ?_ (h.saved g hg)
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [k17 _ (by decide), k16 _ (by decide), k15 _ (by decide),
      k14, k13, k12 _ (by decide)]) (res prep)
  exact w12 (w13 (w14 (w15 (w16 (w17 (call endPath))))))

theorem reject (ha : admitted e m a) (he : Entry m a) {s21} (h : Checked e m a s21)
    (small : a.room < a.need) :
    Runs e m a s21 ((e.base+addr 92,i21)::leave22 e) [⟨false,sp e,8⟩] [] := by
  have h21 : At e s21 92 s21.mem := by simpa [small] using h.atPc
  obtain ⟨s22,E21⟩ : ∃ t, t = step (i21) s21 := ⟨_,rfl⟩
  have w21 := prepend ha h21.live h21.pc (loaded ha h21 h.frame) (op:=i21) rfl
    (by change 97 ≤ 102;decide) E21 rfl rfl rfl (items:=[]) rfl (heightAt h21.sp (by decide))
  obtain ⟨h22,v21,k21⟩ := i21Write h21 E21
  refine w21 (exitPath22 ha ⟨h22.pc,h22.sp,h22.live,rfl,h22.fp,h22.df⟩
    (h22.memory.symm ▸ h.frame) ?_ ?_)
  · intro g hg
    rw [k21 _ (by intro eq;subst g;simp [sysvCalleeSaved] at hg)]
    exact h.saved g hg
  · rw [v21,h22.memory]
    exact failure he small h.cache

end Lantern.X86_64.StateCacheInit

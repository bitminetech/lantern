import LanternProofs.X86_64.StateCacheInit.Start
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

def checkLog (e : Env) : Log :=
  [(e.base+addr 32,i7),
    (e.base+addr 36,i8),
    (e.base+addr 41,i9),
    (e.base+addr 46,i10),
    (e.base+addr 49,i11)]

def checkData (e : Env) (a : Args) : List DataAccess :=
  [⟨false,slot e 40,8⟩,⟨false,slot e 32,8⟩,⟨false,slot e 24,8⟩,⟨false,addr a.cache,8⟩]

structure Checked (e : Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  atPc : At e s (if decide (a.room < a.need) then 92 else 51) s.mem
  frame : Frame e a s.mem
  saved : Saved e s
  idx : s.regs.get .rdi = addr a.validators
  ptr : s.regs.get .rsi = addr a.cache
  cache : ∀ q, Writable a q → s.mem.read q = m q

theorem check (ha : admitted e m a) (he : Entry m a) {s6 s7 : Cpu}
    (mem : s6.mem = buf e a) (h7 : At e s7 32 s7.mem) (fr : Frame e a s7.mem)
    (sav : Saved e s7) (res : Holds e m a false s6 s7) :
    ∃ t, Checked e m a t ∧ advance e m a s7 (checkLog e) (checkData e a) [] t := by
  have cache (q) (w : Writable a q) : s7.mem.read q = m q := by
    rw [res.2.1 _ w,mem,bufCache ha q w]
  have room : s7.mem.readSize .q (addr a.cache) = addr a.room := by
    have q : Lantern.Reference.SrLayout.Preserves m s7.mem.read a.cache a.room := cache
    have := he.extent
    have fit : Fits a.cache 8 := he.input.sizeFit
    rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,
      (q.sub (i:=a.cache) (j:=8) (by omega) (by omega)).word fit,he.roomEq.2]
  have size : s7.mem.readSize .q (slot e 24) = addr a.need := by
    rw [← tempAddr,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (tempOK ha).fits,res.1.2]
  obtain ⟨s8,E7⟩ : ∃ t, t = step (i7) s7 := ⟨_,rfl⟩
  have A7 : accessOf i7 s7 = [⟨false,slot e 40,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset]
    rw [h7.sp] <;> unfold slot <;> bv_omega
  have w7 := prepend ha h7.live h7.pc (loaded ha h7 fr) (op:=i7) rfl
    (by change 36 ≤ 102;decide) E7 rfl rfl rfl A7 (heightAt h7.sp (by decide))
  obtain ⟨h8,v7,k7⟩ := i7Write h7 E7
  rw [h7.sp,res.2.2 40 (by decide) (by decide),mem,(bufWords ha).1] at v7
  obtain ⟨s9,E8⟩ : ∃ t, t = step (i8) s8 := ⟨_,rfl⟩
  have A8 : accessOf i8 s8 = [⟨false,slot e 32,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset]
    rw [h8.sp] <;> unfold slot <;> bv_omega
  have w8 := prepend ha h8.live h8.pc (loaded ha h8 fr) (op:=i8) rfl
    (by change 41 ≤ 102;decide) E8 rfl rfl rfl A8 (heightAt h8.sp (by decide))
  obtain ⟨h9,v8,k8⟩ := i8Write h8 E8
  rw [h8.sp,h8.memory,show slot e 40 + 8 = slot e 32 by unfold slot;bv_omega,
    res.2.2 32 (by decide) (by decide),mem,(bufWords ha).2] at v8
  obtain ⟨s10,E9⟩ : ∃ t, t = step (i9) s9 := ⟨_,rfl⟩
  have A9 : accessOf i9 s9 = [⟨false,slot e 24,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i9,Ea.addr,Ea.offset]
    rw [h9.sp] <;> unfold slot <;> bv_omega
  have w9 := prepend ha h9.live h9.pc (loaded ha h9 fr) (op:=i9) rfl
    (by change 46 ≤ 102;decide) E9 rfl rfl rfl A9 (heightAt h9.sp (by decide))
  obtain ⟨h10,v9,k9⟩ := i9Write h9 E9
  rw [h9.sp,h9.memory,show slot e 40 + 16 = slot e 24 by unfold slot;bv_omega,size] at v9
  have v10ptr := (k9 .rsi (by decide)).trans v8
  obtain ⟨s11,E10⟩ : ∃ t, t = step (i10) s10 := ⟨_,rfl⟩
  have A10 : accessOf i10 s10 = [⟨false,addr a.cache,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset]
    rw [v10ptr]
  have w10 := prepend ha h10.live h10.pc (loaded ha h10 fr) (op:=i10) rfl
    (by change 49 ≤ 102;decide) E10 rfl rfl rfl A10 (heightAt h10.sp (by decide))
  obtain ⟨h11,v10,k10⟩ := i10Write h10 E10
  have flag : Cc.eval .b s11.flags = decide (a.room < a.need) := by
    rw [v10,v10ptr,h10.memory,room,v9,below he]
  obtain ⟨s12,E11⟩ : ∃ t, t = step (i11) s11 := ⟨_,rfl⟩
  have w11 := prepend ha h11.live h11.pc (loaded ha h11 fr) (op:=i11) rfl
    (by change 51 ≤ 102;decide) E11 rfl rfl rfl (items:=[]) rfl (heightAt h11.sp (by decide))
  obtain ⟨h12,k11,_⟩ := jump11 ha h11 fr E11 _ flag
  refine ⟨s12,⟨⟨h12.pc,h12.sp,h12.live,rfl,h12.fp,h12.df⟩,h12.memory.symm ▸ fr,?_,?_,?_,?_⟩,?_⟩
  · intro g hg
    rw [k11,k10]
    refine Eq.trans ?_ (sav g hg)
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [k9 _ (by decide), k8 _ (by decide), k7 _ (by decide)]
  · rw [k11,k10,k9 _ (by decide),k8 _ (by decide),v7]
  · rw [k11,k10,v10ptr]
  · rw [h12.memory];exact cache
  · intro tr xs ns tail
    exact w7 (w8 (w9 (w10 (w11 (tail)))))

end Lantern.X86_64.StateCacheInit

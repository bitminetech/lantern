import LanternProofs.X86_64.PtcVote.Advance

namespace Lantern.X86_64.PtcVote

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcVote Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat}

theorem loop (he : Entry m a) (ha : admitted e m a) (n i : Nat)
    (h : Ready e m a i (count m a i) s 23) (prog : Progress m a s.mem.read i) (eq : i+n = size a) :
    Runs e m a s (loopPath e m a i n) (loopData e m a i n) := by
  induction n generalizing i s <;> (
    have := sizes a
    obtain ⟨u,eu⟩ : ∃ t, t = step (op23 a.preset) s := ⟨_,rfl⟩
    obtain ⟨H,ru,above,flag⟩ := compareSize h.live a.preset eu (by omega : i < 2^64)
      (by omega : size a < 2^64) h.ix (congrArg addr (sizeLimit a))
    rw [show 23+(4+extra a.preset) = off a.preset 27 by unfold off;omega] at H
    obtain ⟨v,ev⟩ : ∃ t, t = step op27 u := ⟨_,rfl⟩
    have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [H.memory];exact h.code
    obtain ⟨V,rv⟩ := jump (j := off a.preset 106) H.self code .ae 77 ev _ flag
      (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    have hv : Ready e m a i (count m a i) v
        (if size a ≤ i then off a.preset 106 else off a.preset 29) :=
      ⟨h.toValues.ofRegs (rv.trans ru),V.self,by rw [V.memory];exact code⟩
    have pv : Progress m a v.mem.read i := by rw [V.memory,H.memory];exact prog
    have pre : Chain e m a s v [(e.base+addr 23, op23 a.preset), (e.base+addr (off a.preset 27), op27)] [] := by
      intro l xs tail
      have c := prepend ha H code (enc27 _).1 (enc27 _).2 ev rfl rfl rfl (items := []) rfl tail
      exact prepend ha h.live h.code (enc23 _).1 (enc23 _).2 eu rfl rfl rfl (items := []) rfl c
    rw [loopPath,loopData])
  · simp only [Nat.add_zero] at eq
    subst i
    rw [ite_eq_left (Nat.le_refl _)] at hv
    exact pre _ _ (closeLoop he ha hv pv)
  · have hi : i < size a := by omega
    rw [ite_eq_right (Nat.not_le.mpr hi)] at hv
    obtain ⟨b,hb,pb,bc⟩ := memberRun he ha hi hv pv
    obtain ⟨t,ht,mem,tc⟩ := advance ha hb
    rename_i n ih
    have next := ih (i+1) ht (by rw [mem];exact pb) (by omega)
    have run := pre _ _ (bc _ _ (tc _ _ next))
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using run

def trace (e : Env) (m : Memory) (a : Args) :=
  [(e.base+addr 0, op0), (e.base+addr 3, op3), (e.base+addr 7, op7), (e.base+addr 11, op11), (e.base+addr 15, op15), (e.base+addr 18, op18), (e.base+addr 20, op20)] ++ loopPath e m a 0 (size a)

def accesses (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr (a.vote+8),8⟩ :: ⟨false,addr (a.vote+16),8⟩ :: ⟨false,addr (a.vote+24),8⟩ ::
    ⟨false,addr (a.vote+0),8⟩ :: loopData e m a 0 (size a)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  let s0 := e.cpu
  have H0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.2.live,by simpa [s0,ha.1.offset] using ha.2.2.pc,rfl,fun _ _ _ _ _ _ _ _ _ _ => rfl,ha.2.2.direction,rfl⟩
  have node : s0.regs.get .rdi = addr a.node := ha.2.2.argValues 0 (by simp [argsList])
  have ptc : s0.regs.get .rsi = addr a.ptc := ha.2.2.argValues 1 (by simp [argsList])
  have vote : s0.regs.get .rdx = addr a.vote := ha.2.2.argValues 2 (by simp [argsList])
  have dest : s0.regs.get .rcx = addr a.out := ha.2.2.argValues 3 (by simp [argsList])
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  obtain ⟨s3,e0⟩ : ∃ t, t = step op0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,v3,r3⟩ := step0 H0 e0
  obtain ⟨s7,e3⟩ : ∃ t, t = step op3 s3 := ⟨_,rfl⟩
  have ptr3 : s3.regs.get .rdx + addr 8 = addr (a.vote+8) := by
    simp (config := {decide := true}) only [r3,vote];exact (BitVec.ofNat_add ..).symm
  obtain ⟨H7,v7,r7⟩ := read3 H3 e3 _ (present m a) ptr3 (voteFit he (by decide)) (by rw [mem];rfl)
  have acc3 : accessOf op3 s3 = [⟨false,addr (a.vote+8),8⟩] := by
    rw [← ptr3];simp [accessOf,dataAccesses,operandAccess,op3,readAt,Ea.addr,Ea.offset]
  obtain ⟨s11,e7⟩ : ∃ t, t = step op7 s7 := ⟨_,rfl⟩
  have ptr7 : s7.regs.get .rdx + addr 16 = addr (a.vote+16) := by
    simp (config := {decide := true}) only [r7,r3,vote];exact (BitVec.ofNat_add ..).symm
  obtain ⟨H11,v11,r11⟩ := read7 H7 e7 _ (available m a) ptr7 (voteFit he (by decide)) (by rw [mem];rfl)
  have acc7 : accessOf op7 s7 = [⟨false,addr (a.vote+16),8⟩] := by
    rw [← ptr7];simp [accessOf,dataAccesses,operandAccess,op7,readAt,Ea.addr,Ea.offset]
  obtain ⟨s15,e11⟩ : ∃ t, t = step op11 s11 := ⟨_,rfl⟩
  have ptr11 : s11.regs.get .rdx + addr 24 = addr (a.vote+24) := by
    simp (config := {decide := true}) only [r11,r7,r3,vote];exact (BitVec.ofNat_add ..).symm
  obtain ⟨H15,v15,r15⟩ := read11 H11 e11 _ (record m a) ptr11 (voteFit he (by decide)) (by rw [mem];rfl)
  have acc11 : accessOf op11 s11 = [⟨false,addr (a.vote+24),8⟩] := by
    rw [← ptr11];simp [accessOf,dataAccesses,operandAccess,op11,readAt,Ea.addr,Ea.offset]
  obtain ⟨s18,e15⟩ : ∃ t, t = step op15 s15 := ⟨_,rfl⟩
  have ptr15 : s15.regs.get .rdx + addr 0 = addr (a.vote+0) := by
    simp (config := {decide := true}) only [r15,r11,r7,r3,vote];exact (BitVec.ofNat_add ..).symm
  obtain ⟨H18,v18,r18⟩ := read15 H15 e15 _ (key m a) ptr15 (voteFit he (by decide)) (by rw [mem];rfl)
  have acc15 : accessOf op15 s15 = [⟨false,addr (a.vote+0),8⟩] := by
    rw [← ptr15];simp [accessOf,dataAccesses,operandAccess,op15,readAt,Ea.addr,Ea.offset]
  obtain ⟨s20,e18⟩ : ∃ t, t = step op18 s18 := ⟨_,rfl⟩
  obtain ⟨H20,v20,r20⟩ := i66Write H18 e18
  obtain ⟨s23,e20⟩ : ∃ t, t = step op20 s20 := ⟨_,rfl⟩
  obtain ⟨H23,v23,r23⟩ := step20 H20 e20
  have h : Ready e m a 0 (count m a 0) s23 23 := by
    refine ⟨?_,H23.self,loaded ha H23⟩
    rw [countZero]
    constructor <;> simp (config := {decide := true}) only
      [r23,v23,r20,v20,r18,v18,r15,v15,r11,v11,r7,v7,r3,v3,node,ptc,dest] <;> rfl
  have run := loop he ha (size a) 0 h (by rw [H23.memory,mem];exact start _ _) (Nat.zero_add _)
  have run := prepend ha H20 (loaded ha H20) (enc20 _).1 (enc20 _).2 e20 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H18 (loaded ha H18) (enc18 _).1 (enc18 _).2 e18 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H15 (loaded ha H15) (enc15 _).1 (enc15 _).2 e15 rfl rfl rfl acc15 run
  have run := prepend ha H11 (loaded ha H11) (enc11 _).1 (enc11 _).2 e11 rfl rfl rfl acc11 run
  have run := prepend ha H7 (loaded ha H7) (enc7 _).1 (enc7 _).2 e7 rfl rfl rfl acc7 run
  have run := prepend ha H3 (loaded ha H3) (enc3 _).1 (enc3 _).2 e3 rfl rfl rfl acc3 run
  have run := prepend ha H0 (loaded ha H0) (enc0 _).1 (enc0 _).2 e0 rfl rfl rfl (items := []) rfl run
  exact run

end Lantern.X86_64.PtcVote

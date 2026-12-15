import LanternProofs.X86_64.lantern_base64url.Steps
import LanternProofs.RlpUint256Stores
import LanternProofs.X86_64.lantern_rlp_uint256.Route

namespace Lantern.Proofs.X86_64.lantern_rlp_uint256

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint256
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def initialRows (v : Nat) :=
  [0,5,11,14,18,21,25] ++ scanRows v 31 ++ routeRows v ++ if v < 128 then [] else [76]

theorem setup (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t (if value m a < 128 then 107 else 79) ∧
      (¬ value m a < 128 → get t .r9 = addr a.view ∧ get t .r10 = addr (digits (value m a))) ∧
      get t .rdx = addr (if value m a < 128 then lowTag (value m a) else 128) ∧
      get t .r8 = addr (cursor 0) ∧ get t .rcx = addr (port a 0) ∧
      Framed m a t.mem.read ∧ Fragment e e.cpu t (initialRows (value m a)) (scanReads a (value m a) 31) := by
  let s0 := e.cpu
  have p0 : At e s0 0 := ⟨⟨ha.2.loaded,ha.2.live,rfl,fun _ _ => rfl,rfl⟩,
    by simpa only [ha.1.offset] using ha.2.pc⟩
  let s1 := next (put s0 .rdx 128) 5
  have p1 : At e s1 5 := (p0.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w0 := single (acs := []) (i := tagInit) ha p0 rfl (by decide)
    (show step (tagInit) s0 = s1 from by rw [tagInit,step_mov_reg_imm .d .rdx _ p0.frame.live];rfl) rfl ⟨rfl,rfl⟩
  let s2 := next (put s1 .r8 1) 6
  have p2 : At e s2 11 := (p1.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w1 := single (acs := []) (i := initial) ha p1 rfl (by decide)
    (show step (initial) s1 = s2 from by rw [initial,step_mov_reg_imm .d .r8 _ p1.frame.live];rfl) rfl ⟨rfl,rfl⟩
  let s3 := next (put s2 .rcx (get s2 .rsi)) 3
  have p3 : At e s3 14 := (p2.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w2 := single (acs := []) (i := copyReg .rcx .rsi) ha p2 rfl (by decide)
    (show step (copyReg .rcx .rsi) s2 = s3 from movStep _ _ _ p2.frame.live) rfl ⟨rfl,rfl⟩
  let s4 := addResult s3 .rcx 47 4
  have p4 : At e s4 18 := p3.add (d := .rcx) (by simp [kept,sysvCalleeSaved]) 47 4
  have w3 := single (acs := []) (i := binImm .add .rcx 47) ha p3 rfl (by decide)
    (show step (binImm .add .rcx 47) s3 = s4 from addImmStep _ _ _ p3.frame.live) rfl ⟨rfl,rfl⟩
  let s5 := next (put s4 .r9 (get s4 .rdi)) 3
  have p5 : At e s5 21 := (p4.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w4 := single (acs := []) (i := copyReg .r9 .rdi) ha p4 rfl (by decide)
    (show step (copyReg .r9 .rdi) s4 = s5 from movStep _ _ _ p4.frame.live) rfl ⟨rfl,rfl⟩
  let s6 := addResult s5 .r9 31 4
  have p6 : At e s6 25 := p5.add (d := .r9) (by simp [kept,sysvCalleeSaved]) 31 4
  have w5 := single (acs := []) (i := binImm .add .r9 31) ha p5 rfl (by decide)
    (show step (binImm .add .r9 31) s5 = s6 from addImmStep _ _ _ p5.frame.live) rfl ⟨rfl,rfl⟩
  let s7 := next (put s6 .r10 32) 6
  have p7 : At e s7 31 := (p6.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w6 := single (acs := []) (i := countInit) ha p6 rfl (by decide)
    (show step (countInit) s6 = s7 from by rw [countInit,step_mov_reg_imm .d .r10 _ p6.frame.live];rfl) rfl ⟨rfl,rfl⟩
  have base0 := viewPointer ha p7
  have in0 : get s7 .r9 = addr (a.view+31) := by
    simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,s0,readNext,readAdd,readPutSame,readPutOther]
    rw [show get e.cpu .rdi = addr a.view from ha.2.argValues 0 (by simp [argsList,RlpHeader.argsList])];exact (BitVec.ofNat_add ..).symm
  have out0 : get s7 .rcx = addr (port a 0) := by
    simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,s0,readNext,readAdd,readPutSame,readPutOther]
    rw [show get e.cpu .rsi = addr a.out from ha.2.argValues 1 (by simp [argsList,RlpHeader.argsList])]
    exact (BitVec.ofNat_add ..).symm
  have tagFirst : get s7 .rdx = 128 := by simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,s0,readNext,readAdd,readPutSame,readPutOther]
  have cntFirst : get s7 .r8 = 1 := by simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,s0,readNext,readAdd,readPutSame,readPutOther]
  have fr0 : Framed m a s7.mem.read := by
    simp only [s7,s6,s5,s4,s3,s2,s1,s0,memNext,memPut,memAdd]
    exact fun q _ => ha.2.memory q
  have first := ((((((w0).append w1).append w2).append w3).append w4).append w5).append w6
  obtain ⟨t,P,D,L,A,T,C,O,F,W⟩ :=
    scan he ha _ rfl 31 (by decide) (valueLt m a) p7 in0 rfl base0 tagFirst cntFirst out0 fr0
  obtain ⟨u,ready,len,base,tag0,count,ptr,fr,walk⟩ := route ha _ P D L A T C O F
  have all := ((first).append W).append walk
  simp only [List.append_nil,List.nil_append] at all
  unfold initialRows
  by_cases h : value m a < 128
  · rw [ite_eq_left h] at ready
    rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,List.append_nil]
    rw [ite_eq_left h] at tag0
    exact ⟨u,ready,fun hn => (hn h).elim,tag0,count,ptr,fr,all⟩
  · rw [ite_eq_right h] at ready tag0
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    have eq : width (value m a) = digits (value m a) := by
      rw [digits,ite_eq_right h,width]
      split
      · exact (byteLength_eq_of_bounds (k := 0) (by omega) (by omega)).symm
      · rfl
    rw [eq] at len
    let post := next (put u .r9 (get u .rdi)) 3
    have p : At e post 79 := (ready.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
    have w := single (acs := []) (i := copyReg .r9 .rdi) ha ready rfl (by decide)
      (show step (copyReg .r9 .rdi) u = post from movStep _ _ _ ready.frame.live) rfl ⟨rfl,rfl⟩
    have done := all.append w
    rw [List.append_nil] at done
    exact ⟨post,p,fun _ => ⟨base,len⟩,tag0,count,ptr,fr,done⟩

end Lantern.Proofs.X86_64.lantern_rlp_uint256

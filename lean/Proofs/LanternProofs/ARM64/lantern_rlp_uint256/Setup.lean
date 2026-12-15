import LanternProofs.RlpUint256Stores
import LanternProofs.ARM64.lantern_rlp_uint256.Route

namespace Lantern.Proofs.ARM64.lantern_rlp_uint256

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint256
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


open EthLib.Base.ByteOrder

def initialEvents (e : Env) (a : Args) (v : Nat) :=
  [quietEvent e 0,quietEvent e 1,quietEvent e 2,quietEvent e 3,quietEvent e 4] ++
    scanEvents e a v 31 ++ routeEvents e v ++ if v < 128 then [] else [quietEvent e 17]

theorem setup (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t (if value m a < 128 then 26 else 18) ∧
      (¬ value m a < 128 → get t 13 = addr a.view ∧ get t 14 = addr (digits (value m a))) ∧
      get t 10 = addr (if value m a < 128 then lowTag (value m a) else 128) ∧
      get t 11 = addr (cursor 0) ∧ get t 12 = addr (port a 0) ∧
      Framed m a t.mem.read8 ∧ Fragment e e.state t (initialEvents e a (value m a)) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨⟨ha.2.loaded,fun _ => id,fun _ => id,rfl,rfl,rfl,fun _ _ => rfl⟩, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  have ptr : get s0 0 = addr a.view := ha.2.argRegs 0 (by simp [argsList,RlpHeader.argsList])
  have out : get s0 1 = addr a.out := ha.2.argRegs 1 (by simp [argsList,RlpHeader.argsList])
  let s1 := (put s0 10 (addr 128)).advancePC
  have p1 : At e s1 1 := (p0.write (d := 10) (by decide) _).next
  have w0 := quietStep (i := ⟨0,by decide⟩) ha p0.frame p0.pc rfl rfl
    (show eval e.prog 0 s0 = s1 from movZStep _ _ 10 128) ⟨rfl,rfl⟩
  let s2 := (put s1 11 (addr 1)).advancePC
  have p2 : At e s2 2 := (p1.write (d := 11) (by decide) _).next
  have w1 := quietStep (i := ⟨1,by decide⟩) ha p1.frame p1.pc rfl rfl
    (show eval e.prog 1 s1 = s2 from movZStep _ _ 11 1) ⟨rfl,rfl⟩
  let s3 := (put s2 12 (addr (port a 0))).advancePC
  have p3 : At e s3 3 := (p2.write (d := 12) (by decide) _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval e.prog 2 s2 = s3 from by
      change e.prog.evalInst (immOp .ADD 12 1 47) s2 = _
      rw [addImmStep,show get s2 1 = get s0 1 from rfl,out]
      unfold s3
      rw [show addr (port a 0) = addr a.out + addr 47 from BitVec.ofNat_add ..] <;> rfl) ⟨rfl,rfl⟩
  let s4 := (put s3 13 (addr (a.view+31))).advancePC
  have p4 : At e s4 4 := (p3.write (d := 13) (by decide) _).next
  have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval e.prog 3 s3 = s4 from by
      change e.prog.evalInst (immOp .ADD 13 0 31) s3 = _
      rw [addImmStep,show get s3 0 = get s0 0 from rfl,ptr]
      unfold s4
      rw [show addr (a.view+31) = addr a.view + addr 31 from BitVec.ofNat_add ..] <;> rfl) ⟨rfl,rfl⟩
  let s5 := (put s4 14 (addr 32)).advancePC
  have p5 : At e s5 5 := (p4.write (d := 14) (by decide) _).next
  have w4 := quietStep (i := ⟨4,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval e.prog 4 s4 = s5 from movZStep _ _ 14 32) ⟨rfl,rfl⟩
  have in0 : get s5 13 = addr (a.view+31) := rfl
  have out0 : get s5 12 = addr (port a 0) := rfl
  have base0 : get s5 0 = addr a.view := ptr
  have first := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4
  obtain ⟨t,P,D,L,A,T,C,O,F,W⟩ :=
    scan he ha _ rfl 31 (by decide) (valueLt m a) p5 in0 rfl base0 rfl rfl out0
      (fun q _ => ha.2.memory q)
  obtain ⟨u,ready,len,base,tag0,count,ptr,fr,walk⟩ := route ha _ P D L A T C O F
  have all := fragmentAppend (fragmentAppend (first) W) walk
  unfold initialEvents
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
    let post := (put u 13 (addr a.view)).advancePC
    have p : At e post 18 := (ready.write (d := 13) (by decide) _).next
    have w := quietStep (i := ⟨17,by decide⟩) ha ready.frame ready.pc rfl rfl
      (show eval e.prog 17 u = post from by
        change e.prog.evalInst (immOp .ADD 13 0 0) u = _
        rw [addImmStep,base,show (0:BitVec 12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero]) ⟨rfl,rfl⟩
    exact ⟨post,p,fun _ => ⟨rfl,len⟩,tag0,count,ptr,fr,fragmentAppend all w⟩

end Lantern.Proofs.ARM64.lantern_rlp_uint256

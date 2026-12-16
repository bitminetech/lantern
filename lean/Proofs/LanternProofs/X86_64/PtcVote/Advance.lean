import LanternProofs.X86_64.PtcVote.Member

namespace Lantern.X86_64.PtcVote

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcVote Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat}

theorem advance (ha : admitted e m a) (h : Ready e m a i n s (off a.preset 101)) :
    ∃ t, Ready e m a (i+1) n t 23 ∧ t.mem = s.mem ∧ Chain e m a s t [(e.base+addr (off a.preset 101), op101), (e.base+addr (off a.preset 104), op104 a.preset)] [] := by
  obtain ⟨u,eq⟩ : ∃ u, u = step op101 s := ⟨_,rfl⟩
  obtain ⟨H,val,reg⟩ := incStep .r10 h.live eq (.inr rfl)
  have hu : Values m a (i+1) n u := by
    have cnt : u.regs.get .r10 = addr (i+1) := by
      rw [val,h.ix];exact (BitVec.ofNat_add ..).symm
    constructor <;> simp (config := {decide := true}) only [cnt,reg,h.node,h.ptc,h.validator,h.present,h.available,h.record,h.ix,h.total,h.out]

  obtain ⟨t,ht⟩ : ∃ t, t = step (op104 a.preset) u := ⟨_,rfl⟩
  let dist : Val := if a.preset = .minimal then -83 else -86
  have dest : u.rip + addr 2 + dist = e.base + addr 23 := by
    rw [H.pc,BitVec.add_assoc,BitVec.add_assoc]
    congr 1;unfold dist;cases a.preset <;> decide
  have can : canonical (u.rip + addr 2 + dist) = true := by
    rw [dest]; exact (h.code.2 ⟨23,by rw [bodySize];cases a.preset <;> decide⟩).1
  have te : t = {u with rip := e.base + addr 23} := by
    rw [ht,step_jmp_rel _ dist 2 H.live can,dest]
  have code : bytesLoaded (imageBytes a.preset) e.base u.mem := by rw [H.memory];exact h.code
  refine ⟨t,?_,by rw [te];exact H.memory,?_⟩
  · rw [te]; exact ⟨hu.ofRegs rfl,⟨H.live,rfl,rfl,H.regs,H.direction,H.fp⟩,code⟩
  intro l xs tail
  have after := prepend ha H code (enc104 _).1 (enc104 _).2 ht rfl rfl rfl (items := []) rfl tail
  exact prepend ha h.live h.code (enc101 _).1 (enc101 _).2 eq rfl rfl rfl (items := []) rfl after

def loopPath (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → Log
  | 0 => [(e.base+addr 23, op23 a.preset), (e.base+addr (off a.preset 27), op27), (e.base+addr (off a.preset 106), op106)] ++ exitPath e (off a.preset 109)
  | n+1 => [(e.base+addr 23, op23 a.preset), (e.base+addr (off a.preset 27), op27), (e.base+addr (off a.preset 29), op29), (e.base+addr (off a.preset 33), op33)] ++ hitPath e m a i ++
      [(e.base+addr (off a.preset 101), op101), (e.base+addr (off a.preset 104), op104 a.preset)] ++ loopPath e m a (i+1) n

def loopData (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => ⟨true,addr a.out,8⟩ :: returnData e
  | n+1 => ⟨false,addr (a.ptc+i*8),8⟩ :: (hitData m a i ++ loopData e m a (i+1) n)

theorem closeLoop (he : Entry m a) (ha : admitted e m a)
    (h : Ready e m a (size a) (count m a (size a)) s (off a.preset 106))
    (prog : Progress m a s.mem.read (size a)) :
    Runs e m a s ((e.base+addr (off a.preset 106), op106) :: exitPath e (off a.preset 109)) (⟨true,addr a.out,8⟩ :: returnData e) := by
  obtain ⟨u,eq⟩ : ∃ u, u = step op106 s := ⟨_,rfl⟩
  let buf := s.mem.writeSize .q (addr a.out) (addr (count m a (size a)))
  have H : At e u (off a.preset 109) buf := by
    rw [eq,storeStep _ _ h.live.live,h.out,h.total,show addr 0 = 0#64 from rfl,BitVec.add_zero]
    refine ⟨h.live.live,?_,rfl,h.live.regs,h.live.direction,h.live.fp⟩
    rw [Cpu.setRip_rip,h.live.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have acc : accessOf op106 s = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op106,storeAt,Ea.addr,Ea.offset,h.out]
  obtain ⟨img,w⟩ := writeWord ha h.code a.out _ he.outFit (countFits m a (size a)) (fun _ hp => .inr hp)
  have ok : Post m a 0 u.mem.read := by
    rw [H.memory]; exact after he prog w
  have run := finish he ha H.self (by rw [H.memory];exact img) (enc109 _) (enc111 _) ok
  exact prepend ha h.live h.code (enc106 _).1 (enc106 _).2 eq rfl rfl rfl acc run

end Lantern.X86_64.PtcVote

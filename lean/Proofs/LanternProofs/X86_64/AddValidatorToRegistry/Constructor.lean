import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem returnByte (ha : admitted e m a) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  rw [stack,stackLow,ha.2.2]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8 - 8)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64)]
  exact hj

theorem stackWord (ha : admitted e m a) (g : Ready e a s i) :
    s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  have top : s.regs.get .rsp = e.cpu.regs.get .rsp := g.slot
  rw [top]
  unfold Mem.readSize
  apply Mem.readN_congr
  intro j hj
  exact g.frame _ (ha.2.1.stackApart _ (returnByte ha j hj)).2.2

def enter (e : Env) (s : Cpu) (a : Args) : Env :=
  let pc := e.base + addr 313
  let v := newCap (profile a)
  let bytes := lantern_get_validator_from_deposit.imageBytes v
  { e with cpu := s, base := pc, textSize := 158, entryOffset := 0
           fetch := fetchAt bytes (lantern_get_validator_from_deposit.instrAt v) pc
           loaded := bytesLoaded bytes pc, valid := True, bound := 8 }

theorem subCode (ha : admitted e m a) (s : Cpu) (q : Val)
    (h : code (enter e s a) q) : code e q := by
  change (q - (e.base + addr 313)).toNat < 158 at h
  unfold code
  rw [ha.1.text]
  have eq : q - e.base = (q - (e.base+addr 313)) + addr 313 := by
    rw [← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [eq,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 313 < 2^64)]
  omega

theorem subSize (p : Bool) : (lantern_get_validator_from_deposit.imageBytes p).size = 158 := by cases p <;> rfl

theorem subByte (pr : Profile) (j : Nat) (hj : j < 158) :
    (imageBytes pr)[313+j]'(by rw [bodySize];omega) =
      (lantern_get_validator_from_deposit.imageBytes (newCap pr))[j]'(by rw [subSize];exact hj) := by
  have eq : (imageBytes pr).data.extract 313 471 = (lantern_get_validator_from_deposit.imageBytes (newCap pr)).data := by
    cases pr <;> decide +kernel
  have lt : j < (lantern_get_validator_from_deposit.imageBytes (newCap pr)).data.size := by
    change j < (lantern_get_validator_from_deposit.imageBytes _).size;rw [subSize];exact hj
  have v : j < ((imageBytes pr).data.extract 313 471).size := by rw [eq];exact lt
  exact (Array.getElem_extract v).symm.trans (by simp only [eq];rfl)

theorem tailLoaded (ha : admitted e m a) (h : Ready e a s 313) :
    (enter e s a).loaded s.mem := by
  obtain ⟨fit,load⟩ := h.loaded ha
  rw [bodySize] at fit
  change bytesLoaded (lantern_get_validator_from_deposit.imageBytes (newCap (profile a))) (e.base + addr 313) s.mem
  refine ⟨?_,?_⟩
  · rw [subSize,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 313 < 2^64)]
    omega
  · intro j
    have hj : j.val < 158 := Nat.lt_of_lt_of_eq j.isLt (subSize _)
    have ok : 313+j.val < (imageBytes (profile a)).size := by rw [bodySize];omega
    rw [BitVec.add_assoc,← BitVec.ofNat_add,← subByte (profile a) _ hj]
    exact load ⟨_,ok⟩

theorem enterOK (he : Entry m a) (ha : admitted e m a)
    (h : Ready e a s 313) (bank : Bank m a 9 s.mem.read)
    (key : s.regs.get .rdi = addr a.key) (cred : s.regs.get .rsi = addr a.credentials)
    (amt : s.regs.get .rdx = addr a.amount) (dst : s.regs.get .rcx = addr (vhEnd a)) :
    lantern_get_validator_from_deposit.admitted (enter e s a) s.mem.read a.deposit := by
  have hd := constructorEntry he bank.ok s.mem.read
  have sp : s.regs.get .rsp = e.cpu.regs.get .rsp := h.slot
  have stk (q : Val) (st : stack (enter e s a) q) : stack e q := by
    unfold stack stackLow
    rw [ha.2.2,← sp]
    exact st
  have wr := constructorWritable he bank.ok
  refine ⟨?_,?_⟩
  · rw [← profile_cap]
    exact ⟨rfl,(subSize _).symm,rfl,rfl,rfl,rfl⟩
  · refine ⟨True.intro,tailLoaded ha h,h.live,?_,fun _ => rfl,by simp [GetValidatorFromDeposit.argsList],
      ?_,?_,h.df,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact h.pc.trans (BitVec.add_zero _).symm
    · intro q hq
      simp only [GetValidatorFromDeposit.argsList,List.mem_cons,List.not_mem_nil,or_false] at hq
      have hk := hd.keyFit
      have hc := hd.credFit
      have ht := hd.amountFit
      have ho := hd.outFit
      unfold Fits at *
      omega
    · intro j hj
      change j < 4 at hj
      match j with
      | 0 => exact key
      | 1 => exact cred
      | 2 => exact amt
      | 3 => exact dst
      | _ + 4 => omega
    · change (s.regs.get .rsp).toNat%16 = 8
      rw [sp];exact ha.2.1.aligned
    · change 8 ≤ (s.regs.get .rsp).toNat+8 ∧ (s.regs.get .rsp).toNat+8 ≤ 2^64
      rw [sp];exact ⟨by omega,ha.2.1.stackFits.2⟩
    · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
      rw [stackWord ha h];exact ha.2.1.returnCanonical
    · intro q z
      obtain ⟨c,r,w⟩ := ha.2.1.stackApart q (stk q z)
      exact ⟨fun x => c (subCode ha s q x),fun x => r (.inr x),fun x => w (wr q x)⟩
    · exact fun q w z => ha.2.1.dataApart q (wr q w) (subCode ha s q z)
    · exact fun q c => ha.2.1.codePerm q (subCode ha s q c)
    · exact fun q z => ha.2.1.stackPerm q (stk q z)
    · exact fun q r => ha.2.1.readPerm q (.inr r)
    · exact fun q w => ha.2.1.writePerm q (wr q w)

end Lantern.Proofs.X86_64.AddValidatorToRegistry

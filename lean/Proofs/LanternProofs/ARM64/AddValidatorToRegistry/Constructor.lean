import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ARM64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

def enter (e : Env) (s : State) (a : Args) : Env :=
  let pc := atPC e 66
  { e with state := s, base := pc, textBytes := 164, entryOffset := 0, stackBytes := 0
           prog := .ofWords pc (lantern_get_validator_from_deposit.words (newCap (profile a))).toList
           mkEvent := event }

theorem tailCode (pr : Profile) (base : BitVec 64) :
    ((Program.ofWords base (words pr).toList).code.drop 264).take 164 =
      (Program.ofWords (base+addr 264) (lantern_get_validator_from_deposit.words (newCap pr)).toList).code := by
  cases pr <;> rfl

theorem tailLoaded (ha : admitted e m a) (h : Ready e 66 s) :
    (enter e s a).prog.CodeLoaded s.mem := by
  have full := h.loaded ha
  have len : (program e a).code.length = 436 := by
    rw [program,ofWords_code_length,Array.length_toList,size]
  have sz : (enter e s a).prog.code.length = 164 := by
    change (Program.ofWords _ _).code.length = _
    rw [ofWords_code_length,Array.length_toList]
    cases newCap (profile a) <;> rfl
  rw [Program.CodeLoaded] at full ⊢
  obtain ⟨al,hf,read⟩ := full
  change e.base.toNat%4 = 0 at al
  change e.base.toNat + _ ≤ 2^64 at hf
  have pc : (enter e s a).prog.base = e.base + addr 264 := rfl
  have pc' : (enter e s a).prog.base.toNat = e.base.toNat + 264 := by
    rw [pc,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 264 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  have idx : 264+j < (program e a).code.length := by omega
  have cell : (enter e s a).prog.code[j] = (program e a).code[264+j] := by
    have eq : (enter e s a).prog.code = ((program e a).code.drop 264).take 164 :=
      (tailCode (profile a) e.base).symm
    simp only [eq,List.getElem_take,List.getElem_drop]
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add,cell]
  exact read (264+j) idx

theorem enterOK (he : Entry m a) (ha : admitted e m a)
    (h : Ready e 66 s) (bank : Bank m a 9 s.mem.read8)
    (key : get s 0 = addr a.key) (cred : get s 1 = addr a.credentials)
    (amt : get s 2 = addr a.amount) (dst : get s 3 = addr (vhEnd a)) :
    lantern_get_validator_from_deposit.admitted (enter e s a) s.mem.read8 a.deposit := by
  have hd := constructorEntry he bank.ok s.mem.read8
  have room := ha.2.placed
  rw [ha.1.size] at room
  have sub : (enter e s a).base.toNat = e.base.toNat + 264 := by
    change (e.base + addr 264).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 264 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have empty (q : Lantern.Reference.Address) (sq : stack (enter e s a) q) : False := by
    change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at sq
    omega
  refine ⟨?_,?_⟩
  · rw [← profile_cap]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · refine ⟨tailLoaded ha h,?_,h.running,?_,fun _ => rfl,by simp [GetValidatorFromDeposit.argsList],
      ?_,?_,?_,rfl,Nat.zero_le _,fun q z => (empty q z).elim,?_,fun q z => (empty q z).elim,?_,?_⟩
    · change (enter e s a).base.toNat + 164 ≤ _
      omega
    · exact h.pc.trans (BitVec.add_zero _).symm
    · intro j hj
      change j < 4 at hj
      match j with
      | 0 => exact key
      | 1 => exact cred
      | 2 => exact amt
      | 3 => exact dst
      | _ + 4 => omega
    · intro q hq
      simp only [GetValidatorFromDeposit.argsList,List.mem_cons,List.not_mem_nil,or_false] at hq
      have hk := hd.keyFit
      have hc := hd.credFit
      have ht := hd.amountFit
      have ho := hd.outFit
      unfold Fits at *
      omega
    · change s.sp.toNat%16 = 0
      rw [h.sp];exact ha.2.spAligned
    · intro q hq im
      apply ha.2.dataApart _ (constructorWritable he bank.ok q hq)
      unfold image Within at im ⊢
      rw [ha.1.size]
      change _ ∧ q.toNat < (enter e s a).base.toNat + 164 at im
      omega
    · intro q r
      exact h.stable.read (ha.2.readPerm q (.inr r))
    · intro q w
      have z := ha.2.writePerm q (constructorWritable he bank.ok q w)
      exact ⟨h.stable.read z.1,h.stable.write z.2⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry

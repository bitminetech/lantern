import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.RISCV64.AddValidatorToRegistry.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.AddValidatorToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry hiding shift
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Profile}

theorem tailBytes (pr : Profile) (j : Fin 172) :
    linkedByte pr (244+j.val) = lantern_get_validator_from_deposit.linkedByte (newCap pr) j.val := by
  have eq : (rawImage pr).data.extract 244 416 = (lantern_get_validator_from_deposit.rawImage (newCap pr)).data := by
    cases pr <;> decide +kernel
  have lt : 244 + j.val < (rawImage pr).size := by rw [bodySize];omega
  have lt' : j.val < (lantern_get_validator_from_deposit.rawImage (newCap pr)).size := by rw [lantern_get_validator_from_deposit.bodySize];exact j.isLt
  have raw : (rawImage pr)[244+j.val] = (lantern_get_validator_from_deposit.rawImage (newCap pr))[j.val] := by
    change (rawImage pr).data[244+j.val]'lt = (lantern_get_validator_from_deposit.rawImage (newCap pr)).data[j.val]'lt'
    have v : j.val < ((rawImage pr).data.extract 244 416).size := by rw [eq];exact lt'
    exact (Array.getElem_extract (h:=v)).symm.trans (by simp only [eq])
  obtain ⟨k,hk⟩ := j
  change linkedByte pr (244+k) = lantern_get_validator_from_deposit.linkedByte (newCap pr) k
  by_cases h : k = 32 ∨ k = 33 ∨ k = 35 ∨ k = 44 ∨ k = 45 ∨ k = 47
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases pr <;> decide +kernel
  · dsimp only at lt lt' raw
    simp only [linkedByte,lantern_get_validator_from_deposit.linkedByte,dite_eq_left lt,raw,getElem!_pos (lantern_get_validator_from_deposit.rawImage (newCap pr)) k lt']
    repeat' rw [ite_eq_right (by omega)]

def enter (e : Env) (u : SailMachine) (s : CPU) (a : Args) : Env :=
  let p := newCap (profile a)
  let pc := e.base + addr 244
  { e with sail := u, cpu := s, base := pc, textBytes := 172, entryOffset := 0
           bound := 0, view := StateAgrees ramWindowPred u s, board := ScalarBoard u
           placed := lantern_get_validator_from_deposit.Placed p ramWindowPred pc s.mem
           imageRead := ∀ q, Within pc.toNat 172 q → ramWindowPred q 1 = true
           canRead := ramWindowPred, execRun := Walk }

theorem enterOK (he : Entry m a) (ha : admitted e m a)
    (h : Ready e (profile a) 244 u s) (saved : Held e s)
    (bank : Bank m a 9 s.mem)
    (key : s.reg 10 = addr a.key) (cred : s.reg 11 = addr a.credentials)
    (amt : s.reg 12 = addr a.amount) (dst : s.reg 13 = addr (vhEnd a)) :
    lantern_get_validator_from_deposit.admitted (enter e u s a) s.mem a.deposit := by
  have hd := constructorEntry he bank.ok s.mem
  have pc : (e.base + addr 244).toNat = e.base.toNat + 244 :=
    pcNat h.code (off:=244) (by decide)
  have sub (q : Addr) (hq : Within (e.base+addr 244).toNat 172 q) :
      Within e.base.toNat 424 q := by unfold Within at *;omega
  have mapped := fun q z => h.code.mapped q (sub q z)
  have pl : lantern_get_validator_from_deposit.Placed (newCap (profile a)) ramWindowPred (e.base+addr 244) s.mem := by
    refine ⟨h.code.window.offset (by decide : 244+172 ≤ 424),?_,?_,mapped⟩
    · have al : e.base.toNat%4 = 0 := h.code.aligned
      omega
    · intro j hj
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact (h.code.loaded (244+j) (by change j < 172 at hj;omega)).trans
        (tailBytes (profile a) ⟨j,hj⟩)
  have rd (q : Addr) (r : Input a q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact ha.2.readPerm q (.inr r)
  have wr := constructorWritable he bank.ok
  have sp : s.reg 2 = e.cpu.reg 2 := h.sp
  have ra : s.reg 1 = e.cpu.reg 1 := saved 1 (by simp) (by decide)
  have empty (q : Addr) (sq : stack (enter e u s a) q) : False := by
    change (s.reg 2).toNat - 0 ≤ q.toNat ∧ q.toNat < (s.reg 2).toNat at sq
    omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← profile_cap]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ z => decide_eq_true_eq.mp z,rfl⟩
  · refine ⟨h.board,h.agree,pl,mapped,fun _ => rfl,?_,by simp [GetValidatorFromDeposit.argsList],
      ?_,?_,?_,rfl,?_,?_,fun q z => (empty q z).elim,?_,fun q z => (empty q z).elim,rd,?_⟩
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
    · change (s.reg 2).toNat%16 = 0
      rw [sp];exact ha.2.spAligned
    · change 0x80000000 + 0 ≤ (s.reg 2).toNat ∧ (s.reg 2).toNat ≤ 0x100000000
      rw [sp];exact ha.2.stackRAM
    · change (s.reg 1).toNat%2 = 0
      rw [ra];exact ha.2.raEven
    · intro q hq im
      apply ha.2.dataApart _ (wr q hq)
      unfold image
      rw [ha.1.text];exact sub q im
    · intro q hq
      exact ⟨by change ramWindowPred q 1 = true; rw [← ha.1.read];exact (ha.2.writePerm q (wr q hq)).1,(ha.2.writePerm q (wr q hq)).2⟩
  · exact lantern_sha256_at.readWindow hd.keyFit (by decide) fun q w => rd q (.inl w)
  · exact lantern_sha256_at.readWindow hd.credFit (by decide) fun q w => rd q (.inr (.inl w))
  · exact lantern_sha256_at.readWindow hd.amountFit (by decide) fun q w => rd q (.inr (.inr w))
  · apply lantern_sha256_at.readWindow hd.outFit (by decide)
    intro q w
    rw [← ha.1.read];exact (ha.2.writePerm q (wr q w)).1

end Lantern.Proofs.RISCV64.AddValidatorToRegistry

import LanternProofs.ARM64.DbFindRoot.Pre

namespace Lantern.Proofs.ARM64.DbFindRoot

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFindRoot Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

open BaseReward (apart_of_not_both_within codeLoaded_of_mem_eq canRead_of_perm_mono canWrite_of_perm_eq)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s : State}
theorem inputEq (v : Admit e m a) (_ent : Entry m a) (pre : Pre e m a l s) :
    Inputs m s.mem.read8 a :=
  fun p hp =>
    (pre.frame.preserved p (fun u => (v.entry.stackApart p u).2.1 (.inl hp))).symm

theorem migrate {b : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    (loaded : (Arm64.Program.ofWords b ws).CodeLoaded e.state.mem)
    (len : 4 * ws.length = n) (valid : Fits b.toNat n)
    (apart : ∀ p, Within b.toNat n p → ¬stack e p) (v : Admit e m a) (pre : Pre e m a l s) :
    (Arm64.Program.ofWords b ws).CodeLoaded s.mem := by
  refine codeLoaded_of_mem_eq loaded (fun i hi => (pre.frame.preserved _ (apart _ ?_)).trans (v.entry.memory _).symm) pre.frame.perm pre.frame.lazy
  rw [ofWords_code_length] at hi
  unfold Fits at valid
  change Within b.toNat n (b + BitVec.ofNat 64 i)
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega


theorem enter (h : Layout e a l) (v : Admit e m a) (p : Pre e m a l s) :
    Lantern.ARM64.DbFind.admitted (child e l s) s.mem.read8 a := by
  have nil (q) (st : stack (child e l s) q) : False := by
    change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at st
    omega
  have load := migrate (ws:=Lantern.ARM64.DbFind.words.toList) h.loaded rfl h.fits
    (fun q hq => (h.apart q hq).1) v p
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,{
    loaded := load
    placed := h.fits
    running := p.run
    pc := by simp [child,p.pc]
    memory := fun _ => rfl
    argCount := v.entry.argCount
    argRegs := ?_
    argFit := v.entry.argFit
    spAligned := ?_
    stackBytes := rfl
    stackRoom := Nat.zero_le _
    stackApart := fun q st => (nil q st).elim
    dataApart := fun q w im => (h.apart q im).2.2 w
    stackPerm := fun q st => (nil q st).elim
    readPerm := fun q rd => p.frame.readPerm q (v.entry.readPerm q (.inl rd))
    writePerm := fun q wr => ⟨p.frame.readPerm q (v.entry.writePerm q wr).1,
      p.frame.writePerm q (v.entry.writePerm q wr).2⟩ }⟩
  · intro i hi
    change i < 3 at hi
    match i with
    | 0 => exact p.x0
    | 1 => exact p.x1
    | 2 => exact p.x2
    | _ + 3 => omega
  · change s.sp.toNat % 16 = 0
    have := room v
    have := e.state.sp.isLt
    rw [p.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : frameBase e a < 2^64)]
    exact frameAlign v

end Lantern.Proofs.ARM64.DbFindRoot

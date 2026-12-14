import LanternProofs.RISCV64.lantern_merkle_add.Setup

/-! Reuse the verified physical short SHA wrapper with caller-owned frame slots. -/
noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_merkle_add

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.RISCV64.lantern_sha256_short (CodeLoaded shaOffset)

theorem codeLoaded_of_image_frame {e : Env} {m a} (hr : RunEnv e m a)
    {after : Lantern.Reference.Memory}
    (frame : ∀ p, image e p → after p = e.cpu.mem p) :
    CodeLoaded e.base e.textBytes after := by
  have old := (hr.layout.imageRead ▸ hr.hadm.imageRead).2
  have span (j : Nat) (hj : j < e.textBytes) : image e (e.base + BitVec.ofNat 64 j) := by
    have fit := hr.placed.noWrap
    unfold image Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨old.room, fun j hj => ?_, fun j hj => ?_⟩
  · rw [frame _ (span j (by have := hr.layout.cryptoAfterEntry; change j < 60 at hj; omega)), old.caller j hj]
  · rw [frame _ (span _ (by
      have := hr.layout.cryptoAfterEntry
      change j < 1344 at hj
      change e.textBytes - 1344 + j < e.textBytes
      omega)), old.sha j hj]

private theorem endingAgreement {n : Nat} {b sb : Addr}
    {mA mB : SailMachine} {sA sB : CPU} {evs : List Event}
    (hw : Lantern.RISCV64.lantern_sha256_short.SailWalk n b sb mA sA mB sB evs) :
    StateAgrees ramWindowPred mB sB := by
  induction hw with
  | last _ _ _ hag => exact hag
  | step _ _ _ _ _ ih => exact ih
  | callSha _ _ _ _ ih => exact ih

set_option maxHeartbeats 450000 in
theorem shortAdmission {e : Env} {m a} (hr : RunEnv e m a)
    (start : SailMachine) (s : CPU)
    (hb : ScalarBoard start) (hag : StateAgrees ramWindowPred start s)
    (hload : CodeLoaded e.base e.textBytes s.mem)
    (hpc : s.pc = e.base) (hsp : s.reg 2#5 = e.cpu.reg 2#5 - 208#64)
    (hra : s.reg 1#5 = caller e + 0x90#64)
    (h0 : s.reg 10#5 = s.reg 2#5)
    (h1 : s.reg 11#5 = s.reg 2#5 + 96#64)
    (h2 : s.reg 12#5 = s.reg 2#5 + 64#64)
    (hLen : HoldsU64 s.mem ((s.reg 2#5).toNat + 96) 64) :
    let sh := shortEnv e start s
    let sa := shortArgs (s.reg 2#5)
    Lantern.Reference.Sha256Short.entry s.mem sa ∧
    Lantern.RISCV64.lantern_sha256_short.machine.admissible sh s.mem sa := by
  intro sh sa
  obtain ⟨heLo, heHi⟩ := runEnv_stackRAM hr
  have hs : (s.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 208 := by
    rw [hsp]
    simpa using stack_sub_add_toNat (e.cpu.reg 2#5) 208 0 (by omega) (by decide)
  have hmod : (s.reg 2#5).toNat % 16 = 0 := by rw [hs]; have h : (e.cpu.reg 2#5).toNat % 16 = 0 := hr.hadm.spAligned; omega
  have hcount : sa.byteCount s.mem = 64 := hLen.2
  have hstack p (hp : stack sh p) : stack e p := by
    have hbound := hr.hadm.stackBound
    change (s.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (s.reg 2#5).toNat at hp
    change (e.cpu.reg 2#5).toNat - e.bound ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat
    rw [hs] at hp
    omega
  have rd p (hp : Lantern.Reference.Sha256Short.readable s.mem sa p) :
      (s.reg 2#5).toNat ≤ p.toNat ∧ stack e p := by
    unfold Lantern.Reference.Sha256Short.readable at hp
    rw [hcount] at hp
    change Within (s.reg 2#5).toNat 64 p ∨ Within ((s.reg 2#5).toNat + 96) 8 p at hp
    have hc : Within ((e.cpu.reg 2#5 - 208#64).toNat + 0) 104 p := by
      rw [← hsp]
      unfold Within at *
      omega
    exact ⟨by unfold Within at hp; omega, within_sp1_stack hr (by decide) p hc⟩
  have wr p (hp : Lantern.Reference.Sha256Short.writable s.mem sa p) :
      (s.reg 2#5).toNat ≤ p.toNat ∧ stack e p := by
    change Within ((s.reg 2#5).toNat + 64) 32 p at hp
    exact ⟨by have := hp.1; omega,
      within_sp1_stack hr (off := 64) (len := 32) (by decide) p (hsp ▸ hp)⟩
  have addrEq (off : Nat) (ho : off ≤ 208) :
      addr ((s.reg 2#5).toNat + off) = s.reg 2#5 + BitVec.ofNat 64 off := by
    unfold addr
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨shortEntry _ _ (by omega) (by omega) hLen.2,
    ⟨rfl, ⟨hr.layout.cryptoAligned, hr.layout.cryptoEncodes⟩, hr.layout.baseAligned,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { board := hb
      view := hag
      placed := hr.placed
      imageRead := hload
      memory := fun _ => rfl
      pc := by simpa [sh, shortEnv] using hpc
      argCount := by change 3 ≤ 8; decide
      argRegs := ?_
      argFit := ?_
      spAligned := hmod
      stackBound := rfl
      stackRAM := by change 0x80000000 + 624 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat ≤ 0x100000000; omega
      raEven := ?_
      stackApart := ?_
      dataApart := fun p hp => (hr.hadm.stackApart p (wr p hp).2).1
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }
  · intro i h
    have hi : i < 3 := h
    interval_cases i
    · change s.reg 10#5 = addr ((s.reg 2#5).toNat + 0)
      rw [addrEq 0 (by decide), h0, BitVec.add_zero]
    · change s.reg 11#5 = addr ((s.reg 2#5).toNat + 96)
      rw [addrEq 96 (by decide)]; exact h1
    · change s.reg 12#5 = addr ((s.reg 2#5).toNat + 64)
      rw [addrEq 64 (by decide)]; exact h2
  · intro x hx
    simp only [Lantern.Reference.Sha256Short.argsList, sa, shortArgs,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · change (s.reg 1#5).toNat % 2 = 0
    have hfit := hr.callerPlaced.noWrap
    rw [hra, BitVec.toNat_add]
    change ((caller e).toNat + 144) % (2 ^ 64) % 2 = 0
    rw [Nat.mod_eq_of_lt (show (caller e).toNat + 144 < 2 ^ 64 by omega), Nat.add_mod, hr.callerEven]
  · intro p hp
    have hlow : p.toNat < (s.reg 2#5).toNat := hp.2
    exact ⟨(hr.hadm.stackApart p (hstack p hp)).1, fun h => by have := (rd p h).1; omega,
      fun h => by have := (wr p h).1; omega⟩
  · intro p hp
    have h := hr.hadm.stackPerm p (hstack p hp)
    rw [hr.layout.read, hr.layout.write] at h
    exact h
  · intro p hp
    have h := (hr.hadm.stackPerm p (rd p hp).2).1
    change ramWindowPred p 1 = true
    simpa only [hr.layout.read] using h
  · intro p hp
    have h := hr.hadm.stackPerm p (wr p hp).2
    rw [hr.layout.read, hr.layout.write] at h
    exact h

theorem runHash {e : Env} (start : SailMachine) (s : CPU)
    (left right : Root)
    (hLeft : HoldsRoot s.mem (s.reg 2#5).toNat left)
    (hRight : HoldsRoot s.mem ((s.reg 2#5).toNat + 32) right)
    (hLen : HoldsU64 s.mem ((s.reg 2#5).toNat + 96) 64)
    (entry : Lantern.Reference.Sha256Short.entry s.mem (shortArgs (s.reg 2#5)))
    (adm : Lantern.RISCV64.lantern_sha256_short.machine.admissible
      (shortEnv e start s) s.mem (shortArgs (s.reg 2#5))) :
    ∃ f evs, Lantern.RISCV64.lantern_sha256_short.SailWalk e.textBytes e.base (SHA e)
        start s f.sail f.cpu evs ∧ ScalarBoard f.sail ∧ StateAgrees ramWindowPred f.sail f.cpu ∧
      Returned (shortEnv e start s) f ∧
      HoldsRoot f.cpu.mem ((s.reg 2#5).toNat + 64) (EthLib.Consensus.DepositMerkleTree.hashPair left right) ∧
      (∀ p, ¬Within ((s.reg 2#5).toNat + 64) 32 p → ¬stack (shortEnv e start s) p → f.cpu.mem p = s.mem p) ∧
      Lantern.Reference.Sha256Short.spec.Guarantees .riscv64 Lantern.RISCV64.lantern_sha256_short.stepBound
        (stack (shortEnv e start s)) s.mem (shortArgs (s.reg 2#5)) (project (shortEnv e start s) f.cpu evs) := by
  obtain ⟨⟨f, run, executed⟩, all⟩ :=
    Lantern.RISCV64.lantern_sha256_short.equal _ _ _ entry adm
  have board := Lantern.RISCV64.lantern_sha256_short.exec_full_board entry adm executed
  obtain ⟨guar, ret⟩ := all f run executed
  obtain ⟨evs, walked, rfl⟩ := executed
  refine ⟨f, evs, walked, board, endingAgreement walked, ret, ?_, ?_, guar⟩
  · exact holdsRoot_of_sha256Short _ _ _ _ left right hLen.2 hLeft hRight _ guar.result.2
  · intro p hp hs
    exact guar.unchanged p hp (fun h => nomatch h) hs

end Lantern.Proofs.RISCV64.lantern_merkle_add

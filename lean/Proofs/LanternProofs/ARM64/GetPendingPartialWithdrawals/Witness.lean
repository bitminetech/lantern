import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.Equal

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.GetPendingPartialWithdrawals
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


private def start : BitVec 64 := 0x4ffe80
private def sample : Args := ⟨.gloas,3135296,.mainnet,0x100000,0x3fe000,0x3fe040,0x3fe080,0x3fe400,3135296,0,0,0,0,0,0,800⟩
private def ram (p : BitVec 64) : BitVec 8 :=
  if p == 0x100000 then 160
  else if p == 0x100001 then 215
  else if p == 0x100002 then 47
  else if p == 0x180128 then 64
  else if p == 0x180129 then 215
  else if p == 0x18012a then 47
  else if p == 0x180138 then 64
  else if p == 0x180139 then 215
  else if p == 0x18013a then 47
  else if p == 0x3fe080 then 32
  else if p == 0x3fe081 then 3
  else 0

private def binary (b : BitVec 64) (ws : Array (BitVec 32)) :=
  mkCodeMem b (Program.ofWords b ws.toList)

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if p.toNat < 0x4ffe80 then some (some Perm.rw,ram p)
      else (binary start (words .gloas)).cells p }

private def sampleEnv : Contract.Env :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr sample.state)
  let s2 := s1.writeReg64 (argReg 1) (addr sample.number)
  let s3 := s2.writeReg64 (argReg 2) (addr sample.prior)
  let s4 := s3.writeReg64 (argReg 3) (addr sample.scratch)
  let s5 := s4.writeReg64 (argReg 4) (addr sample.out)
  { state := { s5 with sp := 0x400000, pc := start, mem := wMem, status := .Running }
    base := start
    prog := Program.ofWords start (words .gloas).toList
    stackBytes := 0
    textBytes := 680
    entryOffset := 0
    mkEvent := mkEvent
    calleeName := fun _ => "" }

private theorem wLoaded_helper (b : BitVec 64) (words : Array (BitVec 32)) (bytes_sz : Nat) (hlen : 4 * words.size = bytes_sz)
    (hb : b.toNat + bytes_sz ≤ 2 ^ 64) (halign : b.toNat % 4 = 0)
    (hagree : ∀ i : Nat, i < bytes_sz →
      (wMem).cells (b + BitVec.ofNat 64 i) =
        (mkCodeMem b (Arm64.Program.ofWords b words.toList)).cells (b + BitVec.ofNat 64 i)) :
    (Arm64.Program.ofWords b words.toList).CodeLoaded (wMem) := by
  have hbaseLoad := mkCodeMem_codeLoaded b words halign (by omega)
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hic : i < bytes_sz := by
    have hcl : (Arm64.Program.ofWords b words.toList).code.length = bytes_sz := by
      rw [ofWords_code_length]; simpa using hlen
    rwa [hcl] at hi
  have hpt := hbaseLoad.2.2 i hi
  have hcell := hagree i hic
  change (wMem).read8 (b + BitVec.ofNat 64 i) = _ ∧
    (wMem).perm (b + BitVec.ofNat 64 i) = some Perm.rx ∧
    (wMem).isLazyFree (b + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩


private theorem wPerm (p : BitVec 64) (hp : p.toNat < 0x4ffe80) :
    (wMem).canRead p 1 = true ∧ (wMem).canWrite p 1 = true := by
  have cell : (wMem).cells p = some (some Perm.rw,ram p) := ite_eq_left hp
  simp only [Arm64.Memory.canRead,Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm,Arm64.Memory.isLazyFree,cell]
  exact ⟨rfl,rfl⟩

private theorem occupied (b : BitVec 64) (i n : Nat) (hi : i < n) (fits : b.toNat + n ≤ 2^64) :
    b.toNat ≤ (b + BitVec.ofNat 64 i).toNat ∧ (b + BitVec.ofNat 64 i).toNat < b.toNat + n := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem loadedParent :
    (Program.ofWords start (words .gloas).toList).CodeLoaded wMem := by
  refine wLoaded_helper start _ 680 rfl (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied start i 680 hi (by decide)
  rw [show start.toNat = 0x4ffe80 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rfl

private theorem validEntry : Entry wMem.read8 sample := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | decide | unfold Fits; decide | intro q r; simp only [Readable,field,base,Writable,extent,show GetBuilderWithdrawals.listBytes .mainnet = 792 from rfl,show validatorsOffset .mainnet = 0x80128 from rfl,pool,queueBase,cursorAddr,show cursorOffset .mainnet .gloas = 0x29c2d8 from rfl,Within,sample] at *; omega


private theorem bounds (p : Reference.Address) (h : Readable sample p ∨ Writable sample p) :
    p.toNat < 0x4ffe80 := by
  simp only [Readable,field,base,Writable,extent,show GetBuilderWithdrawals.listBytes .mainnet = 792 from rfl,show validatorsOffset .mainnet = 0x80128 from rfl,pool,queueBase,cursorAddr,show cursorOffset .mainnet .gloas = 0x29c2d8 from rfl,Within,sample] at h
  omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv,wMem.read8,sample,validEntry,?_,?_⟩
  · exact ⟨rfl,rfl,rfl,rfl,loadedParent⟩
  refine ⟨loadedParent,by change 0x4ffe80+680 ≤ 2^64;decide,rfl,rfl,fun _ => rfl,
    by change 5 ≤ 8;decide,?_,?_,by change 0x400000 % 16 = 0;decide,rfl,Nat.zero_le _,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 5 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro z hz
    change z ∈ [0x100000,0x3fe000,0x3fe040,0x3fe080,0x3fe400] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    omega
  · intro p hp
    change 0x400000 - 0 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    omega
  · intro p hp
    have := bounds p (.inr hp)
    change ¬Within 0x4ffe80 680 p
    unfold Within;omega
  · intro p hp
    change 0x400000 - 0 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
    omega
  · exact fun p hp => (wPerm p (bounds p (.inl hp))).1
  · exact fun p hp => wPerm p (bounds p (.inr hp))




end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

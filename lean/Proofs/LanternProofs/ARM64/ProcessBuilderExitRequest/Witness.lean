import LanternProofs.ARM64.ProcessBuilderExitRequest.Equal

namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.ProcessBuilderExitRequest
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
private def ram (p : BitVec 64) : BitVec 8 :=
  if p == 0x100000 then 64
  else if p == 0x100001 then 220
  else if p == 0x100002 then 47
  else if p == 0x39c4f8 then 64
  else if p == 0x39c4f9 then 215
  else if p == 0x39c4fa then 47
  else if p == 0x39d710 then 64
  else if p == 0x39d711 then 215
  else if p == 0x39d712 then 47
  else if p == 0x39d720 then 64
  else if p == 0x39d721 then 220
  else if p == 0x39d722 then 47
  else if p == 0x3fe802 then 16
  else 0

private def binary (b : BitVec 64) (ws : Array (BitVec 32)) :=
  mkCodeMem b (Program.ofWords b ws.toList)

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if p.toNat < 0x4ffe80 then some (some Perm.rw,ram p)
      else (binary start (words .mainnet)).cells p }

private def sample : Args := ⟨.mainnet,0x100000,0x3fdd40,0x3fe000,0x3fe800,0x3fdd00,
  3136576,1048576,3135296,0,3135296,0,0,0,0,
  fun _ => ⟨⟨Vector.replicate 48 0⟩,0,Vector.replicate 20 0,0,0,0⟩,
  ⟨Vector.ofFn (fun i => byteAt wMem.read8 (0x3fdd40 + i.val)),
    ⟨Vector.ofFn (fun i => byteAt wMem.read8 (0x3fdd40+20 + i.val))⟩⟩,
  fun _ => ⟨Vector.replicate 20 0,0,0⟩,
  fun i => ⟨0,⟨Vector.replicate 20 0,
    UInt64.ofNat (u64At wMem.read8 (0x100000+0x29c910+56 * i+8+24)),
    UInt64.ofNat (u64At wMem.read8 (0x100000+0x29c910+56 * i+8+32))⟩,0⟩⟩

private def sampleEnv : Contract.Env :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr sample.state)
  let s1a := s1.writeReg64 (argReg 1) (addr sample.request)
  let s2 := s1a.writeReg64 (argReg 2) (addr sample.config)
  let s3 := s2.writeReg64 (argReg 3) (addr sample.scratch)
  let s4 := s3.writeReg64 (argReg 4) (addr sample.out)
  { state := { s4 with sp := 0x4ff000, pc := start, mem := wMem, status := .Running }
    base := start
    prog := Program.ofWords start (words .mainnet).toList
    stackBytes := 0
    textBytes := 348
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
    (Program.ofWords start (words .mainnet).toList).CodeLoaded wMem := by
  refine wLoaded_helper start _ 348 rfl (by decide) (by decide) ?_
  intro i hi
  have bounds := occupied start i 348 hi (by decide)
  rw [show start.toNat = 0x4ffe80 from rfl] at bounds
  unfold wMem
  dsimp only
  rw [ite_eq_right (by omega)]
  rfl

private theorem validEntry : Entry wMem.read8 sample := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_35 =>
    intro i hi
    simp only [sample,Vector.getElem_ofFn]
  case refine_36 =>
    intro i hi
    simp only [sample,Vector.getElem_ofFn]
  case refine_41 =>
    intro pay i hi
    cases pay
    · exact (Nat.not_lt_zero i hi).elim
    · constructor <;> exact (UInt64.toNat_ofNat_of_lt' (GetTotalActiveBalance.u64At_lt _ _)).symm
  all_goals first | decide | unfold Fits; decide | unfold Apart; decide | intro j hj; exact (Nat.not_lt_zero j hj).elim


private theorem bounds (p : Reference.Address) (h : Readable sample p ∨ Writable sample p) :
    p.toNat < 0x4ffe80 := by
  simp only [Readable,Writable,Within,sample] at h
  omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv,wMem.read8,sample,validEntry,?_,?_⟩
  · exact ⟨rfl,rfl,rfl,rfl,loadedParent⟩
  refine ⟨loadedParent,by change 0x4ffe80+348 ≤ 2^64;decide,rfl,rfl,fun _ => rfl,
    by change 5 ≤ 8;decide,?_,?_,by change 0x4ff000 % 16 = 0;decide,rfl,Nat.zero_le _,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 5 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro z hz
    change z ∈ [0x100000,0x3fdd40,0x3fe000,0x3fe800,0x3fdd00] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    omega
  · intro p hp
    change 0x4ff000 - 0 ≤ p.toNat ∧ p.toNat < 0x4ff000 at hp
    omega
  · intro p hp
    have := bounds p (.inr hp)
    change ¬Within 0x4ffe80 348 p
    unfold Within;omega
  · intro p hp
    change 0x4ff000 - 0 ≤ p.toNat ∧ p.toNat < 0x4ff000 at hp
    omega
  · exact fun p hp => (wPerm p (bounds p (.inl hp))).1
  · exact fun p hp => wPerm p (bounds p (.inr hp))





end Lantern.Proofs.ARM64.ProcessBuilderExitRequest

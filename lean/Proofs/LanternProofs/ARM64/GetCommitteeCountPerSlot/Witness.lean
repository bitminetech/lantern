import LanternProofs.GetCommitteeCountPerSlot.Sample
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Machine

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

private def loc : Layout := ⟨0x82000000,128,256,384,576,896,1536 + 896⟩

private theorem ordered : Ordered loc .minimal := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> first | decide | unfold Fits;decide
private theorem targets : Targets loc .minimal := by
  refine ⟨?_,?_,?_⟩ <;> decide

private def codeMix : Program := Program.ofWords loc.mix (lantern_get_seed.mixWords .minimal) [] Arm64.noSyscalls
private def codeShort : Program := lantern_get_seed.shortProg (seedBase loc default)
private def codeSeed : Program := (seedEnv loc .minimal default).prog
private def codeKey : Program := keyProgram loc .minimal
private def codeFind : Program := findProgram loc
private def codeCount : Program := countProgram loc .minimal
private def codeCrypto : Program := Crypto.ARM64.Imported.program (loc.crypto .arm64)

private def ram : Arm64.Memory :=
  {cells := fun p =>
    if p.toNat < 0x82000000 then some (some Perm.rw,sampleData p)
    else if p.toNat < 0x8200002c then some (some Perm.rx,codeMix.code[p.toNat-0x82000000]!)
    else if p.toNat < 0x820000d4 then some (some Perm.rx,codeShort.code[p.toNat-0x82000080]!)
    else if p.toNat < 0x82000168 then some (some Perm.rx,codeSeed.code[p.toNat-0x82000100]!)
    else if p.toNat < 0x82000234 then some (some Perm.rx,codeKey.code[p.toNat-0x82000180]!)
    else if p.toNat < 0x82000354 then some (some Perm.rx,codeFind.code[p.toNat-0x82000240]!)
    else if p.toNat < 0x82000554 then some (some Perm.rx,codeCount.code[p.toNat-0x82000380]!)
    else if p.toNat < 0x82000980 then some (some Perm.rx,codeCrypto.code[p.toNat-0x82000600]!)
    else none}

private theorem mem_loaded_rx_of_cells (m : Arm64.Memory) (a : BitVec 64) (b : BitVec 8)
    (h : m.cells a = some (some Arm64.Perm.rx, b)) :
    m.read8 a = b ∧ m.perm a = some Arm64.Perm.rx ∧ m.isLazyFree a = false := by
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, h]
  exact ⟨trivial, rfl, rfl⟩

private theorem codeLoaded_of_cells_fn (prog : Arm64.Program) (m : Arm64.Memory) (n : Nat)
    (hbase : prog.base.toNat % 4 = 0)
    (hlen : prog.code.length = n)
    (hfit : prog.base.toNat + n ≤ 2 ^ 64)
    (hcells : ∀ i, i < n → m.cells (prog.base + BitVec.ofNat 64 i) = some (some Perm.rx, prog.code[i]!)) :
    prog.CodeLoaded m := by
  rw [Arm64.Program.CodeLoaded]
  refine ⟨hbase, by rw [hlen]; exact hfit, fun i hi => ?_⟩
  have hres := mem_loaded_rx_of_cells m (prog.base + BitVec.ofNat 64 i) prog.code[i]!
    (hcells i (by rw [← hlen]; exact hi))
  rwa [getElem!_pos prog.code i hi] at hres

private theorem mixLoaded : codeMix.CodeLoaded ram := by
  apply codeLoaded_of_cells_fn codeMix ram 44 (by decide) (by decide) (by decide)
  intro i hi
  have atByte : (codeMix.base + addr i).toNat = 0x82000000+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      show codeMix.base.toNat = 0x82000000 from rfl]
    omega
  unfold addr at atByte
  unfold ram
  dsimp only
  simp (disch := omega) only [atByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem shortLoaded : codeShort.CodeLoaded ram := by
  apply codeLoaded_of_cells_fn codeShort ram 84 (by decide) (by decide) (by decide)
  intro i hi
  have atByte : (codeShort.base + addr i).toNat = 0x82000080+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      show codeShort.base.toNat = 0x82000080 from rfl]
    omega
  unfold addr at atByte
  unfold ram
  dsimp only
  simp (disch := omega) only [atByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem seedLoaded : codeSeed.CodeLoaded ram := by
  apply codeLoaded_of_cells_fn codeSeed ram 104 (by decide) (by decide) (by decide)
  intro i hi
  have atByte : (codeSeed.base + addr i).toNat = 0x82000100+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      show codeSeed.base.toNat = 0x82000100 from rfl]
    omega
  unfold addr at atByte
  unfold ram
  dsimp only
  simp (disch := omega) only [atByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem keyLoaded : codeKey.CodeLoaded ram := by
  apply codeLoaded_of_cells_fn codeKey ram 180 (by decide) (by decide) (by decide)
  intro i hi
  have atByte : (codeKey.base + addr i).toNat = 0x82000180+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      show codeKey.base.toNat = 0x82000180 from rfl]
    omega
  unfold addr at atByte
  unfold ram
  dsimp only
  simp (disch := omega) only [atByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem findLoaded : codeFind.CodeLoaded ram := by
  apply codeLoaded_of_cells_fn codeFind ram 276 (by decide) (by decide) (by decide)
  intro i hi
  have atByte : (codeFind.base + addr i).toNat = 0x82000240+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      show codeFind.base.toNat = 0x82000240 from rfl]
    omega
  unfold addr at atByte
  unfold ram
  dsimp only
  simp (disch := omega) only [atByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem countLoaded : codeCount.CodeLoaded ram := by
  apply codeLoaded_of_cells_fn codeCount ram 468 (by decide) (by decide) (by decide)
  intro i hi
  have atByte : (codeCount.base + addr i).toNat = 0x82000380+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      show codeCount.base.toNat = 0x82000380 from rfl]
    omega
  unfold addr at atByte
  unfold ram
  dsimp only
  simp (disch := omega) only [atByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]

private theorem cryptoLoaded : codeCrypto.CodeLoaded ram := by
  apply codeLoaded_of_cells_fn codeCrypto ram 896 (by decide) (by decide) (by decide)
  intro i hi
  have atByte : (codeCrypto.base + addr i).toNat = 0x82000600+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      show codeCrypto.base.toNat = 0x82000600 from rfl]
    omega
  unfold addr at atByte
  unfold ram
  dsimp only
  simp (disch := omega) only [atByte,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left]


private theorem dataAt (p : BitVec 64) (h : p.toNat < 0x82000000) :
    ram.cells p = some (some Perm.rw,sampleData p) := ite_eq_left h

private theorem perm (p : BitVec 64) (h : p.toNat < 0x82000000) :
    ram.canRead p 1 = true ∧ ram.canWrite p 1 = true := by
  simp only [Arm64.Memory.canRead,Arm64.Memory.canWrite,Arm64.Memory.allPerm,
    Arm64.Memory.allNoLazyFree,Arm64.Memory.perm,Arm64.Memory.isLazyFree,dataAt p h]
  exact ⟨rfl,rfl⟩

private def setup : Setup :=
  let s : State := default
  let s := s.writeReg64 (argReg 0) (addr sample.state)
  let s := s.writeReg64 (argReg 1) (addr sample.epoch)
  let s := s.writeReg64 (argReg 2) 0
  let s := s.writeReg64 (argReg 3) (addr sample.scratch)
  let s := s.writeReg64 (argReg 4) (addr sample.out)
  let s := s.writeReg64 (argReg 30) 0x84000000
  ⟨loc,.minimal,{s with sp := 0x81800000, pc := loc.entry, mem := ram, status := .Running}⟩

private theorem codeReady : Loaded loc .minimal setup.state :=
  ⟨countLoaded,keyLoaded,findLoaded,seedLoaded,
   ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,
    mixLoaded,shortLoaded,cryptoLoaded,by decide⟩⟩

private theorem valid : Entry ram.read8 sample := by
  apply sampleEntry
  intro p _ hi
  rw [Arm64.Memory.read8,dataAt p (by omega)]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨setup,ram.read8,sample,valid,rfl,ordered,targets,codeReady,?_,?_,?_⟩
  · refine ⟨countLoaded,by decide,rfl,rfl,fun _ => rfl,by decide,?_,?_,
      by decide,rfl,by decide,?_,?_,?_,?_,?_⟩
    · intro i hi
      change i < 5 at hi
      have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
    · intro x hx
      simp only [argsList,sample,List.mem_cons,List.not_mem_nil,or_false] at hx
      omega
    · intro p h
      change 0x81800000 - 976 ≤ p.toNat ∧ p.toNat < 0x81800000 at h
      refine ⟨?_,fun r => ?_,fun w => ?_⟩
      · change ¬Within 0x82000000 2432 p
        unfold Within; omega
      · have := sampleBounds p (.inl r); omega
      · have := sampleBounds p (.inr (.inl w)); omega
    · intro p h
      have := sampleBounds p (.inr (.inl h))
      change ¬Within 0x82000000 2432 p
      unfold Within; omega
    · intro p h
      change 0x81800000 - 976 ≤ p.toNat ∧ p.toNat < 0x81800000 at h
      exact perm p (by omega)
    · intro p h
      have := sampleBounds p (.inl h)
      exact (perm p (by omega)).1
    · intro p h
      have := sampleBounds p (.inr (.inl h))
      exact perm p (by omega)
  · intro p h
    have := sampleBounds p (.inr (.inr h))
    change ¬(0x81800000 - 976 ≤ p.toNat ∧ p.toNat < 0x81800000) ∧ ¬Within 0x82000000 2432 p
    unfold Within; omega
  · intro p h
    change Within 0 0 p at h
    unfold Within at h; omega

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

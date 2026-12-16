import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Trace


namespace Lantern.Proofs.X86_64.SidecarFulu

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x583950
  let dest : Val := 0x583900
  let bs := linkedBytes true (dest - (base + addr 63))

  let args : Args := ⟨.minimal,.fulu,0x20038,0x24000,0x30000⟩
  let mem : Mem := { bytes := (mkCodeMem base bs).bytes ++ (mkCodeMem dest lantern_get_blob_parameters.bytes0).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem

    regs := (((Regs.set default .rdi (addr args.sidecar)).set .rsi (addr args.source)).set .rdx
      (addr args.out)).set .rsp 0x10008 }
  let aux : Contract.Env := ⟨base,110,fun _ => none,fun _ => True,
    True, fun _ => "lantern_get_blob_parameters", c, ⟨fun _ => True, fun q => ¬(q - dest).toNat < 77, fun _ => True⟩, 72, 0⟩
  let e : Contract.Env := {aux with
    fetch := fetch true aux args dest
    loaded := fun mem => bytesLoaded bs base mem ∧ bytesLoaded lantern_get_blob_parameters.bytes0 dest mem}
  have layout : Layout true e args dest := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,by decide,rfl,by decide,?_,?_,rfl,rfl⟩
    · intro q hq
      exact ⟨trivial,trivial,fun q => q hq⟩
    · intro q hq
      change (q - 0x583950#64).toNat < 110 at hq
      change ¬(q - 0x583900#64).toNat < 77
      bv_omega
  have ent : Entry mem.read args := by

    constructor
    · decide
    · decide
    · decide
    · unfold Fits;decide
    · unfold Fits;decide
    · unfold Fits;decide
    · unfold Apart;decide
    · unfold Apart;decide
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro _;decide +kernel
    intro _ i j lt less
    have z : GetBlobParameters.blobScheduleCount mem.read args.source = 0 := by decide +kernel
    rw [z] at less
    omega
  have hload : e.loaded mem := by
    exact ⟨⟨by decide, by decide⟩,⟨by decide, by decide⟩⟩
  have hstack (q : Val) (h : stack e q) : 0xffc8 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 72#64)).toNat < 72 at h
    rw [show (0x10008#64 + 8 - 72#64 : Val) = 0xffc8#64 from rfl] at h
    bv_omega
  refine ⟨⟨e,dest⟩,mem.read,args,⟨rfl,ent⟩,true,layout,?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by rfl
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := ?_
             readPerm := fun _ _ => trivial
             writePerm := ?_ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x583950#64).toNat < 110)
        bv_omega
      · change ¬(Within 0x20038 72 p ∨ Within 0x24000 1928 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x583950#64).toNat < 110)
      bv_omega


    · intro q hq
      have := hstack q hq
      refine ⟨trivial,?_⟩
      change ¬(q - 0x583900#64).toNat < 77
      bv_omega
    · intro q hq
      change Within 0x30000 8 q at hq
      unfold Within at hq
      refine ⟨trivial,?_⟩
      change ¬(q - 0x583900#64).toNat < 77
      bv_omega

end Lantern.Proofs.X86_64.SidecarFulu

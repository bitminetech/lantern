import LanternProofs.ARM64.StorePrune.Equal

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


structure Together (e d : Setup) : Prop where
  base : e.base = d.base
  pr : e.pr = d.pr
  sp : e.state.sp = d.state.sp

variable {d : Setup} {b : Lantern.Reference.Memory}

theorem related (ha : Admitted e m a) (hb : Admitted d b a) (pub : machine.samePublic e d) :
    Together e d :=
  ⟨pub.1,ha.preset.trans hb.preset.symm,pub.2.2.2.2.2.1⟩

theorem sameEvents (h : Together e d) (hp : path m a = path b a) (ho : outcome m a = outcome b a) :
    events e m a = events d b a := by
  have words (i j n k : Nat) : copyLog e a i j n k = copyLog d a i j n k := by
    induction n generalizing k with
    | zero => simp only [copyLog,ev,atPC,frame,top,h.base,h.sp]
    | succ n ih => simp only [copyLog,ih,ev,atPC,frame,top,h.base,h.sp]
  have chunk (x : Chunk) : chunkLog e a x = chunkLog d a x := by
    cases x <;> simp only [chunkLog,words,ev,atPC,frame,top,h.base,h.pr,h.sp]
  have same : chunkLog e a = chunkLog d a := funext chunk
  simp only [events,tapeLog,same,hp,ho,saveLog,restoreLog,firstLog,returnEvent,slot,ev,atPC,frame,top,h.base,h.pr,h.sp]

theorem sameStack (h : Together e d) (q : Lantern.Reference.Address) :
    stack e.env q = stack d.env q := by
  simp only [stack,Setup.env,h.sp]

theorem sameImage (h : Together e d) (q : Lantern.Reference.Address) :
    image e.env q = image d.env q := by
  simp only [image,Setup.env,h.base]

theorem sameData (h : Together e d) (w : Bool) {l k : List Event}
    (eq : l = k) :
    dataBytes e.env w l = dataBytes d.env w k := by
  unfold dataBytes
  rw [eq]
  congr 1
  funext q
  simp only [sameStack h,sameImage h]

end Lantern.Proofs.ARM64.StorePrune

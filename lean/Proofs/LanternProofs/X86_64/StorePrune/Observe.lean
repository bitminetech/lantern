import LanternProofs.X86_64.StorePrune.Equal

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


structure Together (e d : Setup) : Prop where
  base : e.base = d.base
  pr : e.pr = d.pr
  sp : e.cpu.regs.get .rsp = d.cpu.regs.get .rsp

variable {d : Setup} {b : Lantern.Reference.Memory}

theorem related (ha : Admitted e m a) (hb : Admitted d b a) (pub : machine.samePublic e d) :
    Together e d :=
  ⟨pub.1,ha.preset.trans hb.preset.symm,pub.2.2.2.2.2.1⟩

theorem sameEvents (h : Together e d) (hp : path m a = path b a) (ho : outcome m a = outcome b a) :
    events e m a = events d b a := by
  have words (i j n k : Nat) : copyLog e a i j n k = copyLog d a i j n k := by
    induction n generalizing k with
    | zero => simp only [copyLog,entry,origin,h.base,h.sp]
    | succ n ih => simp only [copyLog,ih,entry,origin,h.base,h.sp]
  have chunk (x : Chunk) : chunkLog e a x = chunkLog d a x := by
    cases x <;> simp only [chunkLog,words,entry,origin,h.base,h.pr,h.sp]
  have same : chunkLog e a = chunkLog d a := funext chunk
  simp only [events,tapeLog,same,hp,ho,saveLog,restoreLog,returnLog,entry,origin,h.base,h.pr,h.sp]

theorem sameAccess (h : Together e d) (hp : path m a = path b a) :
    accesses e m a = accesses d b a := by
  simp only [accesses,hp,saveAccess,restoreAccess,returnAccess,slot,frame,top,h.sp]

theorem sameStack (h : Together e d) (q : Lantern.Reference.Address) :
    stack e.env q = stack d.env q := by
  simp only [stack,stackLow,Setup.env,h.sp]

theorem sameImage (h : Together e d) (q : Lantern.Reference.Address) :
    Contract.code e.env q = Contract.code d.env q := by
  simp only [Contract.code,Setup.env,h.base]

theorem sameData (h : Together e d) (w : Bool) {l k : Log}
    (eq : fnAccessList (obs e.cpu l) = fnAccessList (obs d.cpu k)) :
    lantern_get_seed.fnDataBytes e.env w (obs e.cpu l) = lantern_get_seed.fnDataBytes d.env w (obs d.cpu k) := by
  unfold lantern_get_seed.fnDataBytes
  rw [eq]
  congr 1
  funext q
  simp only [sameStack h,sameImage h]

end Lantern.Proofs.X86_64.StorePrune

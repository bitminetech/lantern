import LanternProofs.RISCV64.StorePrune.Equal

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


structure Together (e d : Setup) : Prop where
  base : e.base = d.base
  pr : e.pr = d.pr
  sp : e.cpu.reg 2 = d.cpu.reg 2

variable {d : Setup} {b : Lantern.Reference.Memory}

theorem related (ha : Admitted e m a) (hb : Admitted d b a) (pub : machine.samePublic e d) :
    Together e d :=
  ⟨pub.1,ha.preset.trans hb.preset.symm,pub.2.2.2.2.2.2.1⟩

theorem sameEvents (h : Together e d) (hp : path m a = path b a) (ho : outcome m a = outcome b a) :
    events e m a = events d b a := by
  have words (i j n k : Nat) : copyLog e a i j n k = copyLog d a i j n k := by
    induction n generalizing k with
    | zero => simp only [copyLog,quiet,rwEvent,eventAt,start,frame,top,h.base,h.sp]
    | succ n ih => simp only [copyLog,ih,quiet,rwEvent,eventAt,start,frame,top,h.base,h.sp]
  have chunk (x : Chunk) : chunkLog e a x = chunkLog d a x := by
    cases x <;> simp only [chunkLog,words,quiet,rwEvent,eventAt,start,frame,top,h.base,h.pr,h.sp]
  have same : chunkLog e a = chunkLog d a := funext chunk
  simp only [events,tapeLog,same,hp,ho,saveLog,restoreLog,entryEvent,returnEvent,slot,quiet,rwEvent,eventAt,start,frame,top,h.base,h.pr,h.sp]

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

end Lantern.Proofs.RISCV64.StorePrune

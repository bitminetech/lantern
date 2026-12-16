import LanternProofs.ARM64.AppLineIp4.Branch

namespace Lantern.ARM64.AppLineIp4

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i n k : Nat} {bs : List Byte}

theorem publishSize (he : Entry m a) (ha : admitted e m a) (h : At e a s 26)
    (loc : get s 1 = addr a.line) (val : get s 11 = addr (a.used+n))
    (pr : Progress m a s.mem.read8 n bs) (stop : bs = [] ∨ 512 ≤ a.used+n) :
    Play e m a s (lastLog e a) := by
  have fit : Fits a.line 8 := by have := bounds he;unfold Fits;omega
  have bound : a.used+n < 2^64 := by have := bounds he;have := pr.le;unfold total at *;omega
  obtain ⟨f,code,w⟩ := emit ha h.code h.run h.sp 26 (r 11) 1 0 a.line (a.used+n) h.pc
    (by decide) ((BitVec.add_zero _).trans loc) val bound fit h.write (fun _ hq => .inl hq)
  let b := (s.setMem (s.mem.write64 (addr a.line) (addr (a.used+n)))).advancePC
  have pc : b.pc = pcAt e 27 := advancePcAt (s := s.setMem _) h.pc
  obtain ⟨t,wk,res⟩ := finish ha (c := b) h.run pc code h.sp h.fp h.saved 0
    (by decide) (by decide) (pr.finish he (pr.done stop) w)
  exact ⟨t,f _ _ wk,res⟩

end Lantern.ARM64.AppLineIp4

import LanternProofs.ARM64.AppLineIp4.Digits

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

theorem At.memNext (h : At e a s k) (buf : Arm64.Memory) (code : e.prog.CodeLoaded buf)
    (read : ∀ q, Readable a q → buf.canRead q 1 = true)
    (write : ∀ q, Writable a q → buf.canWrite q 1 = true) :
    At e a (s.setMem buf).advancePC (k+1) := by
  refine ⟨advancePcAt (s := s.setMem buf) h.pc,code,h.run,h.sp,h.fp,?_,read,write⟩
  intro j l u
  simp only [getNext,memGet,h.saved j l u]

theorem storeByte (he : Entry m a) (ha : admitted e m a) (h : At e a s 20)
    (x : Byte) (xs : List Byte) (hi : n < count a) (pr : Progress m a s.mem.read8 n (x::bs))
    (loc : get s 14 + 8 = addr (dst a+n))
    (val : get s 13 = addr (pack (x::xs))) (tail : Trail)
    (next : ∀ b, At e a b 21 → (∀ r, get b r = get s r) →
      Progress m a b.mem.read8 (n+1) bs → Play e m a b tail) :
    Play e m a s (⟨pcAt e 20,e.state.sp,[⟨true,addr (dst a+n),1⟩],none⟩ :: tail) := by
  have bd := bounds he
  have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) hi)
  let buf := s.mem.write8 (addr (dst a+n)) x
  let b := (s.setMem buf).advancePC
  have f : Fragment e s b (octetLog e 20 true (dst a+n)) := by
    apply one (op := emitByte) (i := 20) ha.1 (by decide) h.code h.run h.pc rfl rfl
    · have hc : s.mem.canWrite (get s 14 + 8) 1 = true := by rw [loc];exact h.write _ hw
      rw [byteStep _ _ _ val hc,loc,packByte]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 1]) loc,rfl⟩
  have code : e.prog.CodeLoaded buf :=
    codeAfterByte ha.1 (by unfold Fits;omega) x (fun p w => ha.2.dataApart p
      (.inr (by unfold Within at *;omega))) h.code
  obtain ⟨rd,wr⟩ := bytePerm (addr (dst a+n)) x h.read h.write
  have done : Progress m a b.mem.read8 (n+1) bs :=
    pr.advance he hi (read8_write8_eq _ _ _) (fun _ hp => read8_write8_ne _ _ hp)
  obtain ⟨t,w,rest⟩ := next b (h.memNext buf code rd wr) (fun _ => rfl) done
  exact ⟨t,f _ _ w,rest⟩

end Lantern.ARM64.AppLineIp4

import LanternProofs.RISCV64.AppLineIp4.Digits

noncomputable section

namespace Lantern.Proofs.RISCV64.AppLineIp4

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 110000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i n k : Nat} {bs : List Byte}

theorem storeByte (he : Entry m a) (ha : admitted e m a) (h : Ready e 84 u s)
    (x : Byte) (xs : List Byte) (hi : n < count a) (pr : Progress m a s.mem n (x::bs))
    (loc : s.reg 30 + (8 : BitVec 12).signExtend 64 = addr (dst a+n))
    (val : s.reg 29 = addr (pack (x::xs))) (tail : Trail)
    (next : ∀ v b, Ready e 88 v b → (∀ r, b.reg r = s.reg r) →
      Progress m a b.mem (n+1) bs → Play e m a v b tail) :
    Play e m a u s (⟨pcAt e 84,e.cpu.reg 2,[⟨true,addr (dst a+n),1⟩],none⟩ :: tail) := by
  have bd := bounds he
  have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) hi)
  have ram : RAMWindow (s.reg 30 + (8 : BitVec 12).signExtend 64) 1 := by
    rw [loc,show dst a+n = a.line+(8+a.used+n) by unfold dst;omega,
      show addr (a.line+(8+a.used+n)) = addr a.line+addr (8+a.used+n) from BitVec.ofNat_add ..]
    exact ha.2.2.2.offset (k := 8+a.used+n) (by unfold dst at bd;omega)
  obtain ⟨w,rw',bw,aw,sys'⟩ := retireByte u s h.agree h.board 30 29 8 ram
  have st : Retired e.canRead u s 4 emitByte := ⟨w,rw',bw,aw,sys'⟩
  let post := writeMem1 s.mem (addr (dst a+n)) x
  let c := {cpuAdvance s 4 with mem := post}
  have cpu' : cpuStep s emitByte = c := by
    change {cpuAdvance s 4 with mem := writeMem1 s.mem (s.reg 30 + (8 : BitVec 12).signExtend 64) ((s.reg 29).setWidth 8)} = _
    rw [loc,val,packByte]
  have frame : ∀ q, q ≠ addr (dst a+n) → post q = s.mem q :=
    fun q hn => by simp [post,writeMem1,hn,Ne.symm hn]
  have done : Progress m a post (n+1) bs :=
    pr.advance he hi (by simp [post,writeMem1]) frame
  have code : Placed e.canRead e.base post := by
    refine ⟨h.code.window,h.code.aligned,?_,h.code.mapped⟩
    intro j hj
    have im : image e (e.base + addr j) := by
      have hw := h.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (frame _ (fun eq => ha.2.1.dataApart _ (eq.symm ▸ hw) im)).trans (h.code.loaded j hj)

  obtain ⟨z,f,Z⟩ := exec32 h (by decide) (by decide) emitByte
    (by decide) (decode84 _ h.board) st rfl cpu'
    (ev := wb e 84 (dst a+n)) (Event.mk.injEq .. |>.mpr
      ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk true x 1]) loc,rfl⟩) (j := 88)
    (advanceAt (s := s) h.pc 4) code h.saved
  exact f.pre (next z c Z (fun _ => rfl) done)

end Lantern.Proofs.RISCV64.AppLineIp4

import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Resume

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open ShuffledIndex (Same)
def setupEvents (e : Env) := [rwEvent e 160 true (low e+8) 8,quiet e 164,quiet e 168,quiet e 172,
  quiet e 176,quiet e 180,quiet e 184,linkEvent e 188]
theorem shuffle (l : Layout m a) (hi : j < width m a) (ha : admitted e m a) (p : Loop e m a u s 160 j) :
    ∃ v t, ∃ f : Final, ∃ log, Loop e m a f.sail f.cpu 192 j ∧ f.cpu.reg 10 = 0#64 ∧
      u64At f.cpu.mem (low e+16) = selected m a j ∧ Segment e u s f.sail f.cpu (setupEvents e++log) ∧
      ChildTrace e a m j v t log := by
  have small := curLt (m := m) (a := a) ⟨l.valid.1,l.valid.2.1⟩ hi.le
  obtain ⟨u164,s164,h164,w160,r160,wr⟩ := save ha p.toReady (by decide) (by decide) (by decide)
    19 8 (by cases a.preset <;> decide) (decode160 a.preset _ p.board) 8 (by decide) (by decide)
    (by rw [p.sp];exact (BitVec.ofNat_add (low e) 8).symm)
  obtain ⟨u168,s168,h168,w164,z164⟩ := writeReg h164 (by decide) (by decide) (addi 10 2 8) (by cases a.preset <;> decide) (decode164 a.preset _ h164.board)
    (lantern_store_size.retireAddi _ _ h164.agree h164.board 10 2 8) rfl 10 (by decide) (s164.reg 2 + (8#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  obtain ⟨u172,s172,h172,w168,z168⟩ := writeReg h168 (by decide) (by decide) (addi 11 2 0) (by cases a.preset <;> decide) (decode168 a.preset _ h168.board)
    (lantern_store_size.retireAddi _ _ h168.agree h168.board 11 2 0) rfl 11 (by decide) (s168.reg 2) (by change cpuPut (cpuAdvance s168 4) 11 (s168.reg 2 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  obtain ⟨u176,s176,h176,w172,z172⟩ := writeReg h172 (by decide) (by decide) (addi 12 18 0) (by cases a.preset <;> decide) (decode172 a.preset _ h172.board)
    (lantern_store_size.retireAddi _ _ h172.agree h172.board 12 18 0) rfl 12 (by decide) (s172.reg 18) (by change cpuPut (cpuAdvance s172 4) 12 (s172.reg 18 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  obtain ⟨u180,s180,h180,w176,z176⟩ := writeReg h176 (by decide) (by decide) (addi 13 21 0) (by cases a.preset <;> decide) (decode176 a.preset _ h176.board)
    (lantern_store_size.retireAddi _ _ h176.agree h176.board 13 21 0) rfl 13 (by decide) (s176.reg 21) (by change cpuPut (cpuAdvance s176 4) 13 (s176.reg 21 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  obtain ⟨u184,s184,h184,w180,z180⟩ := writeReg h180 (by decide) (by decide) (addi 14 2 16) (by cases a.preset <;> decide) (decode180 a.preset _ h180.board)
    (lantern_store_size.retireAddi _ _ h180.agree h180.board 14 2 16) rfl 14 (by decide) (s180.reg 2 + (16#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)

  obtain ⟨v,t,h,w184,mem,regs⟩ := invokeStep ha h184
    (by rw [z180.other _ (by decide),z176.other _ (by decide),z172.other _ (by decide),z168.other _ (by decide),z164.value,h164.sp];exact (BitVec.ofNat_add (low e) 8).symm)
    (by rw [z180.other _ (by decide),z176.other _ (by decide),z172.other _ (by decide),z168.value,h168.sp];rfl)
    (by rw [z180.other _ (by decide),z176.other _ (by decide),z172.value,z168.other _ (by decide),z164.other _ (by decide),r160,p.seed])
    (by rw [z180.other _ (by decide),z176.value,z172.other _ (by decide),z168.other _ (by decide),z164.other _ (by decide),r160,p.work])
    (by rw [z180.value,h180.sp];exact (BitVec.ofNat_add (low e) 16).symm)

  have eq : t.mem = s164.mem := by rw [mem,z180.mem,z176.mem,z172.mem,z168.mem,z164.mem]
  have keep : Same s s184 := (show Same s s164 from fun d _ => r160 d)
    |>.put z164 (by decide) |>.put z168 (by decide) |>.put z172 (by decide) |>.put z176 (by decide) |>.put z180 (by decide)
  have same (q) (ns : ¬stack e q) : t.mem q = s.mem q := by
    rw [eq];exact wr.frame q (fun sk => ns (localByte ha (by decide) sk))
  have val := wr.value
  rw [p.cursor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at val
  obtain ⟨f,log,q,ok,out,walk,tr⟩ := p.runChild l hi ha h (fun d hd => (regs d hd).trans (keep d hd))
    (fun q nw ns => (same q ns).trans (p.frame q nw ns))
    (by rw [eq];exact val) (by
      intro q hq
      rcases hq with r|r|ns
      · rw [eq];exact wr.frame q (by unfold Within at *;omega)
      · rw [eq];exact wr.frame q (by unfold Within at *;omega)
      · exact same q ns)
  exact ⟨_,_,f,log,q,ok,out,((((((w160.join w164).join w168).join w172).join w176).join w180).join w184).join walk,tr⟩

end Lantern.Proofs.RISCV64.ComputeCommittee

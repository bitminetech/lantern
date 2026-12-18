import LanternProofs.RISCV64.ShuffledIndex.PivotCall
import LanternProofs.RISCV64.ShuffledIndex.Arithmetic

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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


variable {x : Nat}
theorem Round.put {d : Reg} {value : Addr} (h : Round e m a u s i x j) (ht : Ready e a.preset k v t)
    (z : ForkDataRoot.Put s t d value)
    (ne : ¬(Guard d ∨ d = 9 ∨ d = 18 ∨ d = 21 ∨ d = 19)) : Round e m a v t k x j :=
  h.carry ht z.mem (fun q hq => z.other q (by intro r;subst q;contradiction))

theorem subAddr {a b : Nat} (h : b ≤ a) : addr a - addr b = addr (a-b) := by
  have eq : addr a = addr (a-b) + addr b := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  rw [eq,BitVec.add_sub_cancel]

def reduceEvents (e : Env) := [rwEvent e 156 false (low e+40) 8,quiet e 160,quiet e 164,quiet e 168]

theorem reducePivot (ha : admitted e m a) (h : Round e m a u s 156 x j)
    (cnt : u64At m a.count = n) (lt : x < n)
    (digest : u64At s.mem (low e+40) % n = p) :
    ∃ v t, Round e m a v t 172 x j ∧ Segment e u s v t (reduceEvents e) ∧
      t.reg 20 = addr (p+n-x) := by
  have hn : n < 2^64 := cnt ▸ GetRandaoMix.u64At_lt _ _
  let s156 := s
  have h156 : Ready e a.preset 156 u s156 := h.toReady
  obtain ⟨u160,s160,h160,w156,z156⟩ := load8 h156 (by decide) (by decide) (by decide)
    5 (by decide) 2 40 (by cases a.preset <;> decide) (decode156 a.preset _ h156.board)
    (low e+40) (localFit ha (by decide)) (by have := lowAligned ha;omega)
    (fun q hq => by rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha (i := 40) (n := 8) (by decide) hq)).1)
    (by rw [h156.sp];exact (BitVec.ofNat_add (low e) 40).symm)
  have eq : s160.reg 18 = addr n := by rw [z156.other _ (by decide),h.count,cnt]
  have nz : s160.reg 18 ≠ 0#64 := by
    rw [eq,Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn];change n ≠ 0;omega
  obtain ⟨u164,s164,h164,w160,z160⟩ := writeReg h160 (by decide) (by decide) remu (by cases a.preset <;> decide) (decode160 a.preset _ h160.board)
    (remRetired h160 nz) rfl 5 (by decide) (addr ((s160.reg 5).toNat % (s160.reg 18).toNat)) rfl rfl (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  have val : s164.reg 5 = addr p := by
    rw [z160.value,eq,z156.value,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
    change addr ((u64At s.mem (low e+40) % 2^64) % n) = _
    rw [Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),digest]
  obtain ⟨u168,s168,h168,w164,z164⟩ := writeReg h164 (by decide) (by decide) (alu 20 5 18 .ADD) (by cases a.preset <;> decide) (decode164 a.preset _ h164.board)
    (lantern_validator_room.retireAdd _ _ h164.agree h164.board 20 5 18) rfl 20 (by decide) (s164.reg 5 + s164.reg 18) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  obtain ⟨u172,s172,h172,w168,z168⟩ := writeReg h168 (by decide) (by decide) (alu 20 20 9 .SUB) (by cases a.preset <;> decide) (decode168 a.preset _ h168.board)
    (lantern_validator_room.retireSub _ _ h168.agree h168.board 20 20 9) rfl 20 (by decide) (s168.reg 20 - s168.reg 9) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have a160 := h.put h160 z156 (by decide)
  have a164 := a160.put h164 z160 (by decide)
  have a168 := a164.put h168 z164 (by decide)
  refine ⟨_,_,a168.put h172 z168 (by decide),(((w156.join w160).join w164).join w168),?_⟩
  rw [z168.value,z164.value,val,a164.count,cnt,a168.idx,← BitVec.ofNat_add,subAddr (by omega)]

end Lantern.Proofs.RISCV64.ShuffledIndex

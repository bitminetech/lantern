import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Stage33
import LanternProofs.RISCV64.ShuffledPermutation.Stage37
import LanternProofs.RISCV64.ShuffledPermutation.Resume
import LanternProofs.RISCV64.ShuffledPermutation.Arithmetic

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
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


open EthLib.Consensus.Shuffle

theorem testRounds {x : Nat} (h : Round e m a u s 204 x j) (hj : j ≤ rounds a.preset) :
    ∃ v t, Round e m a v t (if rounds a.preset ≤ j then 408 else 212) x j ∧ t.mem = s.mem ∧
      Segment e u s v t [quiet e 204,quiet e 208] := by
  let s204 := s
  have h204 : Ready e a.preset 204 u s204 := h.toReady
  have hr := roundBound a.preset
  obtain ⟨u208,s208,h208,w204,z204⟩ := writeReg h204 (by decide) (by decide) (addi 5 0 (BitVec.ofNat 12 (rounds a.preset))) (by cases a.preset <;> decide) (decode204 a.preset _ h204.board)
    (lantern_store_size.retireAddi _ _ h204.agree h204.board 5 0 (BitVec.ofNat 12 (rounds a.preset))) rfl 5 (by decide) ((addr (rounds a.preset))) (by cases ha0 : a.preset <;> rfl) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  obtain ⟨v,t,h212,w208,mm,rr⟩ := jump208 h208 (rounds a.preset ≤ j) (by
    rw [z204.value,z204.other _ (by decide),h.number,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rounds a.preset < 2^64),Nat.mod_eq_of_lt (by omega : j < 2^64)])
  have same : Same s t := ((show Same s s from fun _ _ => rfl).put z204 (by decide)).regs rr
  exact ⟨_,_,h.carry h212 (mm.trans z204.mem) (fun d hd _ _ => same d hd),mm.trans z204.mem,w204.join w208⟩

theorem subAddr {a b : Nat} (h : b ≤ a) : addr a - addr b = addr (a-b) := by
  have eq : addr a = addr (a-b) + addr b := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  rw [eq,BitVec.add_sub_cancel]


def reduceEvents (e : Env) := [rwEvent e 244 false (low e+40) 8,quiet e 248,quiet e 252]

theorem reducePivot (ha : admitted e m a) (h : Round e m a u s 244 n j)
    (hn : n < 2^64) (pos : 0 < n) (digest : u64At s.mem (low e+40) % n = p) :
    ∃ v t, Round e m a v t 256 n j ∧ Segment e u s v t (reduceEvents e) ∧
      t.reg 23 = addr p ∧ t.reg 26 = addr 0 ∧ t.mem = s.mem := by
  let s244 := s
  have h244 : Ready e a.preset 244 u s244 := h.toReady
  obtain ⟨u248,s248,h248,w244,z244⟩ := load8 h244 (by decide) (by decide) (by decide)
    5 (by decide) 2 40 (by cases a.preset <;> decide) (decode244 a.preset _ h244.board)
    (low e+40) (localFit ha (by decide)) (by have := lowAligned ha;omega)
    (fun q hq => by rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha (i := 40) (n := 8) (by decide) hq)).1)
    (by rw [h244.sp];exact (BitVec.ofNat_add (low e) 40).symm)
  have eq : s248.reg 9 = addr n := by rw [z244.other _ (by decide),h.count]
  have nz : s248.reg 9 ≠ 0#64 := by
    rw [eq,Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn];change n ≠ 0;omega
  obtain ⟨u252,s252,h252,w248,z248⟩ := writeReg h248 (by decide) (by decide) remu (by cases a.preset <;> decide) (decode248 a.preset _ h248.board)
    (remRetired h248 nz) rfl 23 (by decide) (addr ((s248.reg 5).toNat % (s248.reg 9).toNat)) rfl rfl (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
  have val : s252.reg 23 = addr p := by
    rw [z248.value,eq,z244.value,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
    change addr ((u64At s.mem (low e+40) % 2^64) % n) = _
    rw [Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),digest]
  obtain ⟨u256,s256,h256,w252,z252⟩ := writeReg h252 (by decide) (by decide) (addi 26 0 0) (by cases a.preset <;> decide) (decode252 a.preset _ h252.board)
    (lantern_store_size.retireAddi _ _ h252.agree h252.board 26 0 0) rfl 26 (by decide) (s252.reg 0) (by change cpuPut (cpuAdvance s252 4) 26 (s252.reg 0 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h252.pc,h252.sp,rfl,rfl⟩)

  have mm : s256.mem = s.mem := by rw [z252.mem,z248.mem,z244.mem]
  refine ⟨_,_,h.carry h256 mm ?_,(w244.join w248).join w252,
    (z252.other _ (by decide)).trans val,z252.value,mm⟩
  intro d hd n23 n26
  rw [z252.other _ n26,z248.other _ n23,z244.other _ (by
    intro eq;subst d;exact (by decide : ¬Keep 5) hd)]

def pivotEvents (e : Env) (l : List Event) := ((prepareEvents e 212 ++ setupEvents e 228) ++ l) ++ reduceEvents e

theorem startRound (l : Layout m a n) (ha : admitted e m a) (h : Round e m a u s 212 n j)
    (hj : j < 256) (pos : 0 < n) (arr : Table a s.mem (seedAt m a.seed) n j 0) :
    ∃ v t f log w r, HashRun e a 33 (low e+40) v t f log ∧ Round e m a w r 256 n j ∧
      Segment e u s w r (pivotEvents e log) ∧ r.reg 23 = addr (pivot (seedAt m a.seed) j n) ∧
      r.reg 26 = addr 0 ∧ Table a r.mem (seedAt m a.seed) n j 0 := by
  obtain ⟨z,b,prep,pre,_,outside,first,last,len⟩ := prepare33 l ha h h.number (by omega)
  obtain ⟨v,t,call,cpu,mem,keep⟩ := setup33 ha prep.toReady first
  have orig : Frame e a m t.mem := mem.symm ▸ prep.frame
  have seed : seedAt t.mem (low e) = seedAt m a.seed := mem.symm ▸ prep.copied
  rw [← mem] at last len
  obtain ⟨f,log,hash⟩ := call.run ha (pivotDest ha) orig len (by decide)
  obtain ⟨ret,_,path,out,_⟩ := hash.resume l ha prep keep mem
  have dg : u64At f.cpu.mem (low e+40) % n = pivot (seedAt m a.seed) j n :=
    ShuffledIndex.pivotValue (f := f.cpu.mem) (j := (f.cpu.reg 10).toNat) seed hj last len hash.result.result
  obtain ⟨w,r,hr,reduce,pv,bc,mm⟩ := reducePivot ha ret (by have := l.limit;omega) pos dg
  exact ⟨_,_,_,_,_,_,hash,hr,((pre.join cpu).join path).join reduce,pv,bc,by
    rw [mm];exact arr.keep l (fun q hq => (out q hq).trans (outside.keep ha q (.inr hq)))⟩

end Lantern.Proofs.RISCV64.ShuffledPermutation

import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Read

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


structure Base (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (i : Nat) : Prop extends Ready e a.preset i u s where
  input : s.reg 9 = addr a.input
  seed : s.reg 18 = addr a.seed
  work : s.reg 21 = addr a.work
  out : s.reg 15 = addr a.out
  saved : Saved e s.mem
  original : Original e m s.mem
  held : Held e s
  count : u64At s.mem (low e) = len m a

def prefixEvents (e : Env) (a : Args) :=
  opening e ++ [quiet e 48,quiet e 52,quiet e 56,rwEvent e 60 false (a.input+16) 8,
    rwEvent e 64 true (low e+0) 8,rwEvent e 68 false a.index 8,rwEvent e 72 false a.count 8]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ v t, Base e m a v t 76 ∧ Segment e e.sail e.cpu v t (prefixEvents e a) ∧
      t.reg 5 = addr (len m a) ∧ t.reg 6 = addr (u64At m a.index) ∧ t.reg 7 = addr (u64At m a.count) := by
  obtain ⟨u48,s48,h48,path,saved,mem,eq⟩ := beginRun ha
  have orig : Original e m s48.mem := mem
  have held : Held e s48 := fun j hj => eq j (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
  obtain ⟨u52,s52,h52,w48,z48⟩ := writeReg h48 (by decide) (by decide) (addi 9 10 0) (by cases a.preset <;> decide) (decode48 a.preset _ h48.board)
    (lantern_store_size.retireAddi _ _ h48.agree h48.board 9 10 0) rfl 9 (by decide) (s48.reg 10) (by change cpuPut (cpuAdvance s48 4) 9 (s48.reg 10 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  obtain ⟨u56,s56,h56,w52,z52⟩ := writeReg h52 (by decide) (by decide) (addi 18 11 0) (by cases a.preset <;> decide) (decode52 a.preset _ h52.board)
    (lantern_store_size.retireAddi _ _ h52.agree h52.board 18 11 0) rfl 18 (by decide) (s52.reg 11) (by change cpuPut (cpuAdvance s52 4) 18 (s52.reg 11 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  obtain ⟨u60,s60,h60,w56,z56⟩ := writeReg h56 (by decide) (by decide) (addi 21 14 0) (by cases a.preset <;> decide) (decode56 a.preset _ h56.board)
    (lantern_store_size.retireAddi _ _ h56.agree h56.board 21 14 0) rfl 21 (by decide) (s56.reg 14) (by change cpuPut (cpuAdvance s56 4) 21 (s56.reg 14 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have inp : s60.reg 9 = addr a.input := by
    rw [z56.other _ (by decide),z52.other _ (by decide),z48.value,eq _ (by decide)]
    exact ha.2.argRegs 0 (by simp [argsList])
  obtain ⟨u64,s64,h64,w60,z60⟩ := load8 h60 (by decide) (by decide) (by decide)
    5 (by decide) 9 16 (by cases a.preset <;> decide) (decode60 a.preset _ h60.board)
    (a.input+16) he.inputCount (by have := he.inputAlign;omega) (fun q h => readRam ha (he.inputRead h))
    (by rw [inp];exact (BitVec.ofNat_add _ 16).symm)
  have count : s64.reg 5 = addr (len m a) := by
    rw [z60.value,z56.mem,z52.mem,z48.mem]
    exact congrArg addr (orig.input ha he.inputCount (fun _ => he.inputRead))
  obtain ⟨u68,s68,h68,w64,r64,write⟩ := save ha h64 (by decide) (by decide) (by decide)
    5 0 (by cases a.preset <;> decide) (decode64 a.preset _ h64.board) 0 (by decide) (by decide)
    (by rw [h64.sp];exact (BitVec.ofNat_add (low e) 0).symm)
  have current : Original e m s68.mem := by
    intro q ns
    rw [write.frame q (fun z => ns (localByte ha (by decide) z)),z60.mem,z56.mem,z52.mem,z48.mem]
    exact mem q ns
  have ix (q) (hq : Within a.index 8 q) : Readable a q := .inr (.inr (.inl hq))
  have ct (q) (hq : Within a.count 8 q) : Readable a q := .inr (.inr (.inr (.inl hq)))
  obtain ⟨u72,s72,h72,w68,z68⟩ := load8 h68 (by decide) (by decide) (by decide)
    6 (by decide) 12 0 (by cases a.preset <;> decide) (decode68 a.preset _ h68.board)
    a.index he.indexFit he.indexAlign (fun q h => readRam ha (ix q h))
    (by change s68.reg 12 + 0#64 = _
        rw [BitVec.add_zero,r64 _,z60.other _ (by decide),z56.other _ (by decide),z52.other _ (by decide),z48.other _ (by decide),eq _ (by decide)]
        exact ha.2.argRegs 2 (by simp [argsList]))
  obtain ⟨u76,s76,h76,w72,z72⟩ := load8 h72 (by decide) (by decide) (by decide)
    7 (by decide) 13 0 (by cases a.preset <;> decide) (decode72 a.preset _ h72.board)
    a.count he.countFit he.countAlign (fun q h => readRam ha (ct q h))
    (by change s72.reg 13 + 0#64 = _
        rw [BitVec.add_zero,z68.other _ (by decide),r64 _,z60.other _ (by decide),z56.other _ (by decide),z52.other _ (by decide),z48.other _ (by decide),eq _ (by decide)]
        exact ha.2.argRegs 3 (by simp [argsList]))
  refine ⟨_,_,⟨h76,?_,?_,?_,?_,?_,?_,?_,?_⟩,path.join (((((((w48.join w52).join w56).join w60).join w64).join w68).join w72)),?_,?_,?_⟩
  · rw [z72.other _ (by decide),z68.other _ (by decide),r64 _,z60.other _ (by decide),inp]
  · rw [z72.other _ (by decide),z68.other _ (by decide),r64 _,z60.other _ (by decide),z56.other _ (by decide),z52.value,z48.other _ (by decide),eq _ (by decide)]
    exact ha.2.argRegs 1 (by simp [argsList])
  · rw [z72.other _ (by decide),z68.other _ (by decide),r64 _,z60.other _ (by decide),z56.value,z52.other _ (by decide),z48.other _ (by decide),eq _ (by decide)]
    exact ha.2.argRegs 4 (by simp [argsList])
  · rw [z72.other _ (by decide),z68.other _ (by decide),r64 _,z60.other _ (by decide),z56.other _ (by decide),z52.other _ (by decide),z48.other _ (by decide),eq _ (by decide)]
    exact ha.2.argRegs 5 (by simp [argsList])
  · rw [z72.mem,z68.mem]
    apply Saved.keep ha (b := s64.mem) (by rw [z60.mem,z56.mem,z52.mem,z48.mem];exact saved) (by decide)
    intro q z;exact write.frame q (by unfold Within at *;omega)
  · rw [z72.mem,z68.mem];exact current
  · have live : Held e s64 := held |>.put z48 (by decide) |>.put z52 (by decide) |>.put z56 (by decide) |>.put z60 (by decide)
    have live' : Held e s68 := fun j h => (r64 j).trans (live j h)
    exact live' |>.put z68 (by decide) |>.put z72 (by decide)
  · rw [z72.mem,z68.mem]
    exact write.value.trans (by rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show len m a < 2^64 from GetRandaoMix.u64At_lt _ _)])
  · rw [z72.other _ (by decide),z68.other _ (by decide),r64 _,count]
  · rw [z72.other _ (by decide),z68.value]
    exact congrArg addr (current.input ha he.indexFit ix)
  · rw [z72.value,z68.mem]
    exact congrArg addr (current.input ha he.countFit ct)

end Lantern.Proofs.RISCV64.ComputeCommittee

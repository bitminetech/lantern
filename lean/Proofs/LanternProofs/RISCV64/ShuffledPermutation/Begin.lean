import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Branch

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


structure Base (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (i n : Nat) : Prop extends Ready e a.preset i u s where
  saved : Saved e s.mem
  original : Original e m s.mem
  held : Held e s
  count : s.reg 9 = addr n
  seed : s.reg 18 = addr a.seed
  work : s.reg 19 = addr a.work
  out : s.reg 20 = addr a.out

abbrev BaseReg (d : Reg) := Guard d ∨ d = 9 ∨ d = 18 ∨ d = 19 ∨ d = 20
theorem Base.carry (h : Base e m a u s i n) (ht : Ready e a.preset j v t)
    (mem : t.mem = s.mem) (regs : ∀ d, BaseReg d → t.reg d = s.reg d) :
    Base e m a v t j n :=
  ⟨ht,mem.symm ▸ h.saved,mem.symm ▸ h.original,fun d hd => (regs d (.inl hd)).trans (h.held d hd),
    (regs 9 (by decide)).trans h.count,(regs 18 (by decide)).trans h.seed,
    (regs 19 (by decide)).trans h.work,(regs 20 (by decide)).trans h.out⟩

def total (m : Reference.Memory) (a : Args) := u64At m a.count
def prefixEvents (e : Env) (a : Args) :=
  opening e ++ [rwEvent e 48 false a.count 8,quiet e 52,quiet e 56,quiet e 60,quiet e 64,quiet e 68,quiet e 72]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ v t, Base e m a v t (if 2^40 < total m a then 464 else 76) (total m a) ∧
      Segment e e.sail e.cpu v t (prefixEvents e a) := by
  obtain ⟨u48,s48,h48,path,saved,mem,eq⟩ := beginRun ha
  have orig : Original e m s48.mem := mem
  have held : Held e s48 := fun j hj => eq j (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
  have ct (q) (hq : Within a.count 8 q) : Readable a q := .inl hq
  obtain ⟨u52,s52,h52,w48,z48⟩ := load8 h48 (by decide) (by decide) (by decide)
    9 (by decide) 10 0 (by cases a.preset <;> decide) (decode48 a.preset _ h48.board)
    a.count he.countFit he.countAlign (fun q h => readRam ha (ct q h))
    (by change s48.reg 10 + 0#64 = _
        rw [BitVec.add_zero,eq _ (by decide)]
        exact ha.2.argRegs 0 (by simp [argsList]))
  obtain ⟨u56,s56,h56,w52,z52⟩ := writeReg h52 (by decide) (by decide) (addi 18 11 0) (by cases a.preset <;> decide) (decode52 a.preset _ h52.board)
    (lantern_store_size.retireAddi _ _ h52.agree h52.board 18 11 0) rfl 18 (by decide) (s52.reg 11) (by change cpuPut (cpuAdvance s52 4) 18 (s52.reg 11 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  obtain ⟨u60,s60,h60,w56,z56⟩ := writeReg h56 (by decide) (by decide) (addi 19 12 0) (by cases a.preset <;> decide) (decode56 a.preset _ h56.board)
    (lantern_store_size.retireAddi _ _ h56.agree h56.board 19 12 0) rfl 19 (by decide) (s56.reg 12) (by change cpuPut (cpuAdvance s56 4) 19 (s56.reg 12 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  obtain ⟨u64,s64,h64,w60,z60⟩ := writeReg h60 (by decide) (by decide) (addi 20 13 0) (by cases a.preset <;> decide) (decode60 a.preset _ h60.board)
    (lantern_store_size.retireAddi _ _ h60.agree h60.board 20 13 0) rfl 20 (by decide) (s60.reg 13) (by change cpuPut (cpuAdvance s60 4) 20 (s60.reg 13 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  obtain ⟨u68,s68,h68,w64,z64⟩ := writeReg h64 (by decide) (by decide) (addi 5 0 1) (by cases a.preset <;> decide) (decode64 a.preset _ h64.board)
    (lantern_store_size.retireAddi _ _ h64.agree h64.board 5 0 1) rfl 5 (by decide) ((1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  obtain ⟨u72,s72,h72,w68,z68⟩ := writeReg h68 (by decide) (by decide) (shift 5 5 40 .SLLI) (by cases a.preset <;> decide) (decode68 a.preset _ h68.board)
    (lantern_store_size.retireSll _ _ h68.agree h68.board 5 5 40) rfl 5 (by decide) (s68.reg 5 <<< 40) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have cnt : s72.reg 9 = addr (total m a) := by
    rw [z68.other _ (by decide),z64.other _ (by decide),z60.other _ (by decide),z56.other _ (by decide),z52.other _ (by decide),z48.value]
    exact congrArg addr (orig.input ha he.countFit ct)
  obtain ⟨v,t,h,w72,mm,rr⟩ := jump72 h72 (2^40 < total m a) (by
    rw [z68.value,z64.value,cnt,total,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt m a.count)]
    rfl)
  have same : t.mem = s48.mem := by rw [mm,z68.mem,z64.mem,z60.mem,z56.mem,z52.mem,z48.mem]
  refine ⟨_,_,⟨h,same.symm ▸ saved,same.symm ▸ orig,?_,(rr _).trans cnt,?_,?_,?_⟩,path.join ((((((w48.join w52).join w56).join w60).join w64).join w68).join w72)⟩
  · exact fun d hd => (rr d).trans ((held |>.put z48 (by decide) |>.put z52 (by decide) |>.put z56 (by decide) |>.put z60 (by decide) |>.put z64 (by decide) |>.put z68 (by decide)) d hd)
  · rw [rr,z68.other _ (by decide),z64.other _ (by decide),z60.other _ (by decide),z56.other _ (by decide),z52.value,z48.other _ (by decide),eq _ (by decide)]
    exact ha.2.argRegs 1 (by simp [argsList])
  · rw [rr,z68.other _ (by decide),z64.other _ (by decide),z60.other _ (by decide),z56.value,z52.other _ (by decide),z48.other _ (by decide),eq _ (by decide)]
    exact ha.2.argRegs 2 (by simp [argsList])
  · rw [rr,z68.other _ (by decide),z64.other _ (by decide),z60.value,z56.other _ (by decide),z52.other _ (by decide),z48.other _ (by decide),eq _ (by decide)]
    exact ha.2.argRegs 3 (by simp [argsList])

end Lantern.Proofs.RISCV64.ShuffledPermutation

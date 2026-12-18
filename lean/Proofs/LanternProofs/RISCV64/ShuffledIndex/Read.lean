import LanternProofs.RISCV64.ShuffledIndex.Branch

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

abbrev Guard (j : Reg) := j = 3 ∨ j = 4 ∨ j = 8 ∨ j = 27
def Held (e : Env) (s : CPU) := ∀ j, Guard j → s.reg j = e.cpu.reg j

theorem Held.put {d : Reg} {x : Addr} (h : Held e s) (z : ForkDataRoot.Put s t d x)
    (ne : ¬Guard d) : Held e t :=
  fun j hj => (z.other j (by intro eq;subst j;contradiction)).trans (h j hj)

def Original (e : Env) (m b : Reference.Memory) :=
  ∀ q, ¬stack e q → b q = m q

theorem readRam (ha : admitted e m a) {q : Addr} (h : Readable a q) : ramWindowPred q 1 = true := by
  rw [← ha.1.read]; exact ha.2.readPerm q h

theorem Original.input (ha : admitted e m a) {b : Reference.Memory} (h : Original e m b)
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → Readable a q) : u64At b p = u64At m p :=
  wordEq fit fun q hq => h q fun stack => (ha.2.stackApart q stack).2.1 (rd q hq)


variable {x : Nat}
structure Base (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (i x : Nat) : Prop extends Ready e a.preset i u s where
  saved : Saved e s.mem
  original : Original e m s.mem
  held : Held e s
  idx : s.reg 9 = addr x
  count : s.reg 18 = addr (u64At m a.count)
  out : s.reg 21 = addr a.out

theorem Base.carry (h : Base e m a u s i x) (ht : Ready e a.preset j v t)
    (mem : t.mem = s.mem) (regs : ∀ d, Guard d ∨ d = 9 ∨ d = 18 ∨ d = 21 → t.reg d = s.reg d) :
    Base e m a v t j x :=
  ⟨ht,mem.symm ▸ h.saved,mem.symm ▸ h.original,fun d hd => (regs d (.inl hd)).trans (h.held d hd),
    (regs 9 (by decide)).trans h.idx,(regs 18 (by decide)).trans h.count,(regs 21 (by decide)).trans h.out⟩

def ix (m : Reference.Memory) (a : Args) := u64At m a.index
def total (m : Reference.Memory) (a : Args) := u64At m a.count
def prefixEvents (e : Env) (a : Args) :=
  opening e ++ [rwEvent e 48 false a.index 8,rwEvent e 52 false a.count 8,quiet e 56,quiet e 60]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ v t, Base e m a v t (if total m a ≤ ix m a then 336 else 64) (ix m a) ∧
      Segment e e.sail e.cpu v t (prefixEvents e a) ∧ t.reg 12 = addr a.seed := by
  obtain ⟨u48,s48,h48,path,saved,mem,eq⟩ := beginRun ha
  have orig : Original e m s48.mem := mem
  have held : Held e s48 := fun j hj => eq j (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
  have ct (q) (hq : Within a.count 8 q) : Readable a q := .inr (.inl hq)
  have idx (q) (hq : Within a.index 8 q) : Readable a q := .inl hq
  obtain ⟨u52,s52,h52,w48,z48⟩ := load8 h48 (by decide) (by decide) (by decide)
    9 (by decide) 10 0 (by cases a.preset <;> decide) (decode48 a.preset _ h48.board) a.index he.indexFit he.indexAlign (fun q h => readRam ha (idx q h))
    (by change s48.reg 10 + 0#64 = _
        rw [BitVec.add_zero,eq _ (by decide)]
        exact ha.2.argRegs 0 (by simp [argsList]))
  obtain ⟨u56,s56,h56,w52,z52⟩ := load8 h52 (by decide) (by decide) (by decide)
    18 (by decide) 11 0 (by cases a.preset <;> decide) (decode52 a.preset _ h52.board) a.count he.countFit he.countAlign (fun q h => readRam ha (ct q h))
    (by change s52.reg 11 + 0#64 = _
        rw [BitVec.add_zero,z48.other _ (by decide),eq _ (by decide)]
        exact ha.2.argRegs 1 (by simp [argsList]))
  obtain ⟨u60,s60,h60,w56,z56⟩ := writeReg h56 (by decide) (by decide) (addi 21 14 0) (by cases a.preset <;> decide) (decode56 a.preset _ h56.board)
    (lantern_store_size.retireAddi _ _ h56.agree h56.board 21 14 0) rfl 21 (by decide) (s56.reg 14) (by change cpuPut (cpuAdvance s56 4) 21 (s56.reg 14 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have val : s60.reg 9 = addr (ix m a) := by
    rw [z56.other _ (by decide),z52.other _ (by decide),z48.value]
    exact congrArg addr (orig.input ha he.indexFit idx)
  have cnt : s60.reg 18 = addr (total m a) := by
    rw [z56.other _ (by decide),z52.value,z48.mem]
    exact congrArg addr (orig.input ha he.countFit ct)
  obtain ⟨v,t,h,w60,mm,rr⟩ := jump60 h60 (total m a ≤ ix m a) (by
    rw [val,cnt,total,ix,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),
      Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)])
  have same : t.mem = s48.mem := by rw [mm,z56.mem,z52.mem,z48.mem]
  refine ⟨_,_,⟨h,same.symm ▸ saved,same.symm ▸ orig,?_,(rr _).trans val,(rr _).trans cnt,?_⟩,
    path.join (((w48.join w52).join w56).join w60),?_⟩
  · exact fun d hd => (rr d).trans ((held |>.put z48 (by decide) |>.put z52 (by decide) |>.put z56 (by decide)) d hd)
  · rw [rr,z56.value,z52.other _ (by decide),z48.other _ (by decide),eq _ (by decide)]
    exact ha.2.argRegs 4 (by simp [argsList])
  · rw [rr,z56.other _ (by decide),z52.other _ (by decide),z48.other _ (by decide),eq _ (by decide)]
    exact ha.2.argRegs 2 (by simp [argsList])

end Lantern.Proofs.RISCV64.ShuffledIndex

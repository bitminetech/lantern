import LanternProofs.RISCV64.MerkleRoot.Decode1
import LanternProofs.RISCV64.MerkleRoot.Decode2
import LanternProofs.RISCV64.MerkleRoot.Enter

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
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

theorem Original.root (ha : admitted e m a) {b : Reference.Memory} (h : Original e m b)
    (fit : Fits p 32) (rd : ∀ q, Within p 32 q → Readable a q) : rootAt b p = rootAt m p :=
  rootExt fun _ hi => congrArg UInt8.ofBitVec (h _ fun stack =>
    (ha.2.stackApart _ stack).2.1 (rd _ (Reference.MerkleRoot.inside fit hi)))

structure Loop (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (p idx n cur : Nat) (value : Reference.MerkleRoot.Root) : Prop where
  ready : Ready e 88 u s
  held : Held e s
  saved : Saved e s.mem
  original : Original e m s.mem
  branch : s.reg 9 = addr p
  depth : s.reg 18 = addr n
  index : s.reg 19 = addr idx
  root : s.reg 20 = addr (a.z p)
  out : s.reg 21 = addr a.out
  node : s.reg 22 = addr cur
  range : a.branch ≤ p ∧ p + 32*n = a.branch + 32*a.count
  even : p%8 = 0
  idxFit : idx < 2^64
  loc : cur = a.leaf ∨ cur = low e + 96
  length : rootAt s.mem (low e+128) = countBytes a.position
  val : rootAt s.mem cur = value

def prefixEvents (e : Env) (a : Args) := opening e ++ [quiet e 48,rwEvent e 52 false a.depth 8,
  rwEvent e 56 false a.index 8,quiet e 60,quiet e 64,quiet e 68,
  rwEvent e 72 true (low e+128) 8,rwEvent e 76 true (low e+136) 8,
  rwEvent e 80 true (low e+144) 8,rwEvent e 84 true (low e+152) 8]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ v t, Loop e m a v t a.branch a.position a.count a.leaf (rootAt m a.leaf) ∧
      Segment e e.sail e.cpu v t (prefixEvents e a) := by
  obtain ⟨u48,s48,h48,path,saved,mem,eq⟩ := beginRun ha
  have orig : Original e m s48.mem := mem
  have held : Held e s48 := fun j hj => eq j (by rcases hj with rfl|rfl|rfl|rfl <;> decide)
  have de (q) (hq : Within a.depth 8 q) : Readable a q := .inr (.inr hq)
  have ix := he.indexRead
  obtain ⟨u52,s52,h52,w48,z48⟩ := writeReg h48 (by decide) (by decide) (addi 9 10 8) (by decide) (decode48 _ h48.board)
    (lantern_store_size.retireAddi _ _ h48.agree h48.board 9 10 8) rfl 9 (by decide) (addr a.branch)
    (by
      change cpuPut (cpuAdvance s48 4) 9 (s48.reg 10 + 8#64) = _
      rw [eq _ (by decide),show e.cpu.reg 10 = addr a.tree from ha.2.argRegs 0 (by simp [argsList])]
      exact congrArg (cpuPut (cpuAdvance s48 4) 9) (BitVec.ofNat_add a.tree 8).symm)
    (by rfl) (ds := []) (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  obtain ⟨u56,s56,h56,w52,z52⟩ := load8 h52 (by decide) (by decide) (by decide)
    18 (by decide) 12 0 (by decide) (decode52 _ h52.board) a.depth he.depthFit he.depthAlign (fun q h => readRam ha (de q h))
    (by change s52.reg 12 + 0#64 = _
        rw [BitVec.add_zero,z48.other _ (by decide),eq _ (by decide)]
        exact ha.2.argRegs 2 (by simp [argsList]))
  obtain ⟨u60,s60,h60,w56,z56⟩ := load8 h56 (by decide) (by decide) (by decide)
    19 (by decide) 10 0 (by decide) (decode56 _ h56.board) a.index he.indexFit he.treeAlign (fun q h => readRam ha (ix q h))
    (by change s56.reg 10 + 0#64 = _
        rw [BitVec.add_zero,z52.other _ (by decide),z48.other _ (by decide),eq _ (by decide)]
        exact ha.2.argRegs 0 (by simp [argsList]))
  obtain ⟨u64,s64,h64,w60,z60⟩ := writeReg h60 (by decide) (by decide) (addi 20 11 (0)) (by decide) (decode60 _ h60.board)
    (lantern_store_size.retireAddi _ _ h60.agree h60.board 20 11 (0)) rfl 20 (by decide) (s60.reg 11) (by change cpuPut (cpuAdvance s60 4) 20 (s60.reg 11 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h60.pc,h60.sp,rfl,rfl⟩)
  obtain ⟨u68,s68,h68,w64,z64⟩ := writeReg h64 (by decide) (by decide) (addi 21 13 (0)) (by decide) (decode64 _ h64.board)
    (lantern_store_size.retireAddi _ _ h64.agree h64.board 21 13 (0)) rfl 21 (by decide) (s64.reg 13) (by change cpuPut (cpuAdvance s64 4) 21 (s64.reg 13 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  obtain ⟨u72,s72,h72,w68,z68⟩ := writeReg h68 (by decide) (by decide) (addi 22 11 (0)) (by decide) (decode68 _ h68.board)
    (lantern_store_size.retireAddi _ _ h68.agree h68.board 22 11 (0)) rfl 22 (by decide) (s68.reg 11) (by change cpuPut (cpuAdvance s68 4) 22 (s68.reg 11 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h68.pc,h68.sp,rfl,rfl⟩)
  have mm : s72.mem = s48.mem := by rw [z68.mem,z64.mem,z60.mem,z56.mem,z52.mem,z48.mem]
  have val : s72.reg 19 = addr a.position := by
    rw [z68.other _ (by decide),z64.other _ (by decide),z60.other _ (by decide),z56.value,z52.mem,z48.mem]
    exact congrArg addr ((orig.input ha he.indexFit ix).trans he.indexValue)
  obtain ⟨u76,s76,h76,w72,r72,p72⟩ := save ha h72 (by decide) (by decide) (by decide)
    19 128 (by decide) (decode72 _ h72.board) 128 (by decide) (by decide) (by
      rw [h72.sp];exact (BitVec.ofNat_add (low e) 128).symm)
  obtain ⟨u80,s80,h80,w76,r76,p76⟩ := save ha h76 (by decide) (by decide) (by decide)
    0 136 (by decide) (decode76 _ h76.board) 136 (by decide) (by decide) (by
      rw [h76.sp];exact (BitVec.ofNat_add (low e) 136).symm)
  obtain ⟨u84,s84,h84,w80,r80,p80⟩ := save ha h80 (by decide) (by decide) (by decide)
    0 144 (by decide) (decode80 _ h80.board) 144 (by decide) (by decide) (by
      rw [h80.sp];exact (BitVec.ofNat_add (low e) 144).symm)
  obtain ⟨u88,s88,h88,w84,r84,p84⟩ := save ha h84 (by decide) (by decide) (by decide)
    0 152 (by decide) (decode84 _ h84.board) 152 (by decide) (by decide) (by
      rw [h84.sp];exact (BitVec.ofNat_add (low e) 152).symm)
  rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt he.idxLt] at p72
  have fourW : Four s72.mem s88.mem (low e+128) a.position 0 0 0 :=
    four (localFit ha (by decide : 128+32 ≤ 256)) p72 p76 p80 p84
  have sv := Saved.keep ha saved (by decide) (f := s88.mem) (fun q hq => by
    rw [fourW.frame q (by unfold Within at *;omega),mm])
  have old : Original e m s88.mem := by
    intro q ns
    rw [fourW.frame q (fun hq => ns (localByte ha (by decide) hq)),mm]
    exact orig q ns
  have same (j) : s88.reg j = s72.reg j := by rw [r84,r80,r76,r72]
  refine ⟨_,_,⟨h88,?_,sv,old,?_,?_,?_,?_,?_,?_,⟨le_rfl,rfl⟩,?_,
    he.idxLt,.inl rfl,fourW.padded he.idxLt,old.root ha he.leafFit he.leafRead⟩,
    path.join (((((((((w48.join w52).join w56).join w60).join w64).join w68).join w72).join w76).join w80).join w84)⟩
  · intro j hj
    rw [same]
    exact (held |>.put z48 (by decide) |>.put z52 (by decide) |>.put z56 (by decide)
      |>.put z60 (by decide) |>.put z64 (by decide) |>.put z68 (by decide)) j hj
  · rw [same, z68.other _ (by decide), z64.other _ (by decide), z60.other _ (by decide), z56.other _ (by decide), z52.other _ (by decide), z48.value]
  · rw [same, z68.other _ (by decide), z64.other _ (by decide), z60.other _ (by decide), z56.other _ (by decide), z52.value, z48.mem]
    exact congrArg addr ((orig.input ha he.depthFit de).trans he.depthValue)
  · exact (same _).trans val
  · rw [same, z68.other _ (by decide), z64.other _ (by decide), z60.value, z56.other _ (by decide), z52.other _ (by decide), z48.other _ (by decide), eq _ (by decide)]
    rw [Args.z,Nat.sub_self,Nat.add_zero]
    exact ha.2.argRegs 1 (by simp [argsList])
  · rw [same, z68.other _ (by decide), z64.value, z60.other _ (by decide), z56.other _ (by decide), z52.other _ (by decide), z48.other _ (by decide), eq _ (by decide)]
    exact ha.2.argRegs 3 (by simp [argsList])
  · rw [same, z68.value, z64.other _ (by decide), z60.other _ (by decide), z56.other _ (by decide), z52.other _ (by decide), z48.other _ (by decide), eq _ (by decide)]
    exact ha.2.argRegs 1 (by simp [argsList])
  · have := he.treeAlign;unfold Args.branch;omega

end Lantern.Proofs.RISCV64.MerkleRoot

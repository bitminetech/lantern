import LanternProofs.MerkleRootRound
import LanternProofs.RISCV64.MerkleRoot.Pick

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
abbrev buf (e : Env) := low e
def Source (e : Env) (a : Args) (p : Nat) : Prop :=
  (Fits p 32 ∧ p%8 = 0 ∧ ∀ q, Within p 32 q → Readable a q) ∨ p = low e+96 ∨ p = low e+128

theorem bufferFit (ha : admitted e m a) : Fits (low e) 128 := by
  have := lowFit ha
  unfold Fits at *
  omega

theorem Source.fit (ha : admitted e m a) (h : Source e a p) : Fits p 32 := by
  rcases h with h|rfl|rfl
  · exact h.1
  all_goals exact localFit ha (by decide)

theorem Source.aligned (ha : admitted e m a) (h : Source e a p) : p%8 = 0 := by
  rcases h with h|rfl|rfl
  · exact h.2.1
  all_goals have := lowAligned ha;omega

theorem Source.safe (ha : admitted e m a) (h : Source e a p) (q : Addr) (hq : Within p 32 q) :
    ¬Within (low e+24) 72 q ∧ (Readable a q ∨ stack e q) := by
  rcases h with h|rfl|rfl
  · have rd := h.2.2 q hq
    exact ⟨fun bad => (ha.2.stackApart q (localByte ha (by decide) bad)).2.1 rd,.inl rd⟩
  all_goals exact ⟨by unfold Within at *;omega,.inr (localByte ha (by decide) hq)⟩

theorem Source.read (ha : admitted e m a) (h : Source e a p) (q : Addr) (hq : Within p 32 q) :
    ramWindowPred q 1 = true := by
  rw [← ha.1.read]
  exact (h.safe ha q hq).2.elim (ha.2.readPerm q) fun z => (ha.2.stackPerm q z).1

variable {x y : Nat}

def copyEvents (e : Env) (x y n : Nat) :=
  [rwEvent e (120+8*n) false (src x y n) 8,rwEvent e (120+8*n+4) true (dest (low e) n) 8]

structure Copying (e : Env) (b : Reference.Memory) (u : SailMachine) (s : CPU) (x y n : Nat) : Prop where
  ready : Ready e (120+8*n) u s
  first : s.reg 5 = addr x
  second : s.reg 6 = addr y
  partialPair : Staged b s.mem (low e) x y n

def fromReg (n : Nat) : Reg := if n%2 = 0 then 5 else 6
def fromOff (n : Nat) := 8*(n/2)
def toOff (n : Nat) := 24+32*(n%2)+8*(n/2)

theorem stage (ha : admitted e m a) (h : Copying e b u s x y n) (hn : n < 8)
    (l : Source e a x) (r : Source e a y)
    (wide : isRVC (half (120+8*n)) = false) (wide' : isRVC (half (120+8*n+4)) = false)
    (ld : ∀ v, ScalarBoard v → Dec32 v (120+8*n) (readAt 7 (fromReg n) (BitVec.ofNat 12 (fromOff n))))
    (st : ∀ v, ScalarBoard v → Dec32 v (120+8*n+4) (publish 7 2 (BitVec.ofNat 12 (toOff n)))) :
    ∃ v t, Copying e b v t x y (n+1) ∧ Segment e u s v t (copyEvents e x y n) ∧ Same s t := by
  let p := if n%2 = 0 then x else y
  have ok : Source e a p := by unfold p;split <;> assumption
  have fit : Fits (src x y n) 8 := by
    change Fits (p+8*(n/2)) 8
    have := ok.fit ha;unfold Fits at *;omega
  have al : src x y n % 8 = 0 := by
    change (p+8*(n/2))%8 = 0
    have := ok.aligned ha;omega
  have srcOK (q) (hq : Within (src x y n) 8 q) : Within p 32 q := by
    change Within (p+8*(n/2)) 8 q at hq; unfold Within at *;omega
  have addr1 : s.reg (fromReg n) + (BitVec.ofNat 12 (fromOff n)).signExtend 64 = addr (src x y n) := by
    have off : (BitVec.ofNat 12 (fromOff n)).signExtend 64 = addr (fromOff n) := by
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    unfold fromReg src
    rw [off]
    split <;> simp only [h.first,h.second,← BitVec.ofNat_add,fromOff]
  obtain ⟨v,t,ht,path,z⟩ := load8 h.ready (by omega) (by omega) (by omega)
    7 (by decide) _ _ wide (ld _ h.ready.board) _ fit al (fun q hz => ok.read ha q (srcOK q hz)) addr1
  have off : (BitVec.ofNat 12 (toOff n)).signExtend 64 = addr (toOff n) := by
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have addr2 : t.reg 2 + (BitVec.ofNat 12 (toOff n)).signExtend 64 = addr (low e+toOff n) := by
    rw [ht.sp,atSP,ite_eq_right (by omega),off,← BitVec.ofNat_add]
  obtain ⟨w,r,hr,path',regs,wr⟩ := save ha ht (by omega) (by omega) (by omega) _ _ wide' (st _ ht.board)
    (toOff n) (by unfold toOff;omega) (by unfold toOff;omega) addr2
  have value : (t.reg 7).toNat = u64At b (src x y n) := by
    rw [z.value,BitVec.toNat_ofNat]
    refine (Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt s.mem (src x y n))).trans ?_
    exact wordEq fit fun q hq => h.partialPair.frame _ (ok.safe ha q (srcOK q hq)).1
  rw [value,z.mem] at wr
  have eq : low e + toOff n = dest (low e) n := by unfold toOff dest;omega
  rw [eq] at wr path'
  rw [show 120+8*n+4+4 = 120+8*(n+1) by omega] at hr
  exact ⟨_,_,⟨hr,by rw [regs,z.other _ (by decide),h.first],by rw [regs,z.other _ (by decide),h.second],
    h.partialPair.next (bufferFit ha) hn wr⟩,path.join path',
    fun j hj => (regs j).trans (z.other j (by intro e;subst j;exact (by decide : ¬Keep 7) hj))⟩

end Lantern.Proofs.RISCV64.MerkleRoot

import LanternProofs.X86_64.StateCacheInit.Scalar
namespace Lantern.X86_64.StateCacheInit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCacheInit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

open Lantern.Proofs.X86_64.lantern_node_eth1_check (readOutside putRegSame putRegOther)

def buf (e : Env) (a : Args) :=
  (e.cpu.mem.writeSize .q (slot e 40) (addr a.validators)).writeSize .q (slot e 32) (addr a.cache)

theorem savedFrame {n} {v : Val} {mem} (ha : admitted e m a)
    (fr : Frame e a mem) (lo : 8 ≤ n) (hi : n ≤ 40) :
    Frame e a (mem.writeSize .q (slot e n) v) := by
  refine ⟨fun q w g => (writeOutside _ _ _ _ (stackAway ha n (by omega) q g)).trans
    (fr.outside q w g),?_⟩
  rw [readOutside,fr.word]
  intro i hi j hj
  have : (addr i).toNat = i := Lantern.Reference.SrLayout.addrNat (by omega)
  have : (addr j).toNat = j := Lantern.Reference.SrLayout.addrNat (by omega)
  have : (addr n).toNat = n := Lantern.Reference.SrLayout.addrNat (by omega)
  unfold slot;bv_omega

theorem bufWords (ha : admitted e m a) :
    (buf e a).readSize .q (slot e 40) = addr a.validators ∧
    (buf e a).readSize .q (slot e 32) = addr a.cache := by
  have := slotFits ha (n:=40) (by decide)
  have := slotFits ha (n:=32) (by decide)
  have := (sp e).isLt
  unfold buf
  constructor
  · rw [readOutside]
    · exact readSize_q_writeN_self _ _ _ (by unfold Fits;omega)
    intro i hi j hj
    have : (addr i).toNat = i := Lantern.Reference.SrLayout.addrNat (by omega)
    have : (addr j).toNat = j := Lantern.Reference.SrLayout.addrNat (by omega)
    unfold slot;bv_omega
  · exact readSize_q_writeN_self _ _ _ (by unfold Fits;omega)

theorem bufCache (ha : admitted e m a) (q) (w : Writable a q) : (buf e a).read q = m q := by
  have g := fun hs => (ha.2.stackApart q hs).2.2 w
  unfold buf
  rw [writeOutside _ _ _ _ (stackAway ha 32 (by decide) q g),
    writeOutside _ _ _ _ (stackAway ha 40 (by decide) q g),ha.2.memory]

theorem storeFrame {p : Nat} {v : Val} {mem} (ha : admitted e m a) (he : Entry m a)
    (ok : a.need ≤ a.room) (fr : Frame e a mem) (l : a.cache ≤ p) (r : p+8 ≤ a.cache+24) :
    Frame e a (mem.writeSize .q (addr p) v) := by
  have := needBounds a
  have hu := he.roomFit
  unfold Fits at hu
  have keep (q) (w : ¬Writable a q) : (mem.writeSize .q (addr p) v).read q = mem.read q :=
    writeSize_q_unchanged _ _ _ (by unfold Fits;omega) _ (by unfold Writable Within at *;omega)
  refine ⟨fun q w g => (keep _ w).trans (fr.outside q w g),?_⟩
  rw [← fr.word]
  unfold Mem.readSize
  apply Mem.readN_congr
  intro i hi
  have st : stack e (sp e + addr i) := by
    simpa [slot] using addrSlot e 0 i ha.1.bound (by decide) hi
  exact keep _ (ha.2.stackApart _ st).2.2

theorem prepare {mem : Mem} (he : Entry m a) (ok : a.need ≤ a.room)
    (h : ∀ q, Writable a q → mem.read q = m q) :
    Prepared m a ((mem.writeSize .q (addr (a.cache+8)) (addr a.count)).writeSize
      .q (addr (a.cache+16)) 0).read := by
  have := needBounds a
  have hu := he.roomFit
  unfold Fits at hu
  have fa : Fits (a.cache+8) 8 := by unfold Fits;omega
  have fb : Fits (a.cache+16) 8 := by unfold Fits;omega
  have cnt : a.count ≤ 2^40 := he.input.countBound
  constructor
  · have eq : Lantern.Reference.SrLayout.Preserves
        (mem.writeSize .q (addr (a.cache+8)) (addr a.count)).read
        (((mem.writeSize .q (addr (a.cache+8)) (addr a.count)).writeSize .q (addr (a.cache+16)) 0).read)
        (a.cache+8) 8 :=
      fun _ g => writeSize_q_unchanged _ _ _ fb _ (by unfold Within at *;omega)
    rw [eq.word fa]
    exact (readLE_write8 _ _ (addr a.count) fa).trans (Lantern.Reference.SrLayout.addrNat (by omega))
  · exact readLE_write8 _ _ 0 fb
  · intro q g w
    rw [writeSize_q_unchanged _ _ _ fb _ (by unfold Within at *;omega),
        writeSize_q_unchanged _ _ _ fa _ (by unfold Within at *;omega),h q g]

theorem below (he : Entry m a) (f : Flags) :
    Cc.eval .b (Flags.sub .q (addr a.room) (addr a.need) f) = decide (a.room < a.need) := by
  have := needBounds a
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Lantern.Reference.SrLayout.addrNat he.roomEq.1,
    Lantern.Reference.SrLayout.addrNat (n:=a.need) (by omega)]

def Saved (e : Env) (s : Cpu) := ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g

def advance (e : Env) (m : Memory) (a : Args) (s : Cpu) (steps : Log) (data : List DataAccess)
    (names : List String) (t : Cpu) :=
  ∀ ⦃tr xs ns⦄, Runs e m a t tr xs ns → Runs e m a s (steps ++ tr) (data ++ xs) (names ++ ns)

end Lantern.X86_64.StateCacheInit

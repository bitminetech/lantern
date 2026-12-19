import LanternProofs.PayloadIndexSchedule
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Return

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

def jumpTo (pr : Preset) : BitVec 21 := if pr = .mainnet then -10744 else -10680

def target (e : Env) (a : Args) (s : CPU) : CPU := {s with pc := childBase e a.preset}

def child (e : Env) (a : Args) (v : SailMachine) (s : CPU) : Env :=
  {e with
    cpu := target e a s
    sail := v
    base := childBase e a.preset
    textBytes := 164
    entryOffset := 0
    bound := 0
    view := StateAgrees ramWindowPred v (target e a s)
    board := ScalarBoard v
    placed := SortU64.Placed ramWindowPred (childBase e a.preset) s.mem
    imageRead := ∀ q, Within (childBase e a.preset).toNat 164 q → ramWindowPred q 1 = true
    canRead := ramWindowPred
    execRun := SortU64.SailWalk ramWindowPred}

theorem transfer (h : Ready e a.preset 232 u s) :
    ∃ v, ScalarBoard v ∧ StateAgrees ramWindowPred v (target e a s) ∧ SystemRegistersAgree u v ∧
      ∀ mf sf tail, SortU64.SailWalk ramWindowPred v (target e a s) mf sf tail →
        Walk u s mf sf (quiet e 232 :: tail) := by
  have rt : Retired u s (jump (jumpTo a.preset)) :=
    ProduceInSlashing.retireJump _ _ h.agree h.board _
      (by unfold jumpTo;cases a.preset <;> decide) (by
        rw [h.pc,pcNat h.code (by decide)]
        have := h.code.aligned
        omega)
  have eq : effect s (jump (jumpTo a.preset)) = target e a s := by
    change {s with pc := s.pc + (jumpTo a.preset).signExtend 64} = _
    rw [h.pc,start,BitVec.add_assoc]
    unfold target childBase jumpTo
    split <;> rw [BitVec.sub_eq_add_neg] <;> rfl
  obtain ⟨v,ret,bd,ag,sys⟩ := rt
  have step := step32 h.agree h.board h.code 232 (by decide) (by decide) h.pc _
    (by generalize a.preset = pr;cases pr <;> decide) (decode232 _ _ h.board) ret
  refine ⟨v,bd,eq ▸ ag,sys,?_⟩
  intro mf sf tail rest
  have obs : quiet e 232 = event s (jump (jumpTo a.preset)) :=
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩).symm
  rw [obs]
  rw [← eq] at rest
  exact .tail step sys ag rest

theorem startSort (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (h : Ready e a.preset 232 u s) (keep : Held e s) (pre : Copied m a s.mem 18)
    (ptr : s.reg 10 = addr (a.out+168)) (num : s.reg 11 = addr (a.out+16))
    (bd : ScalarBoard v) (ag : StateAgrees ramWindowPred v (target e a s)) :
    SortU64.admitted (child e a v s) s.mem (sortArgs a) := by
  have top : s.reg 2 = e.cpu.reg 2 := h.sp
  have link : s.reg 1 = e.cpu.reg 1 := keep 1 (by simp) (by decide)
  have load := ha.1.sorted
  have placed : SortU64.Placed ramWindowPred (childBase e a.preset) s.mem := by
    refine ⟨load.window,load.aligned,?_,load.mapped⟩
    intro j hj
    have win := load.window
    have loc : Within (childBase e a.preset).toNat 164 (childBase e a.preset + addr j) := by
      unfold RAMWindow at win
      unfold Within
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [pre.frame _ (ha.1.separate _ loc),← ha.2.memory]
    exact load.loaded _ hj
  have read (q : Addr) (r : Readable a q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact ha.2.readPerm _ r
  have write (q : Addr) (w : Writable a q) : ramWindowPred q 1 = true ∧ e.canWrite q 1 = true := by
    rw [← ha.1.read];exact ha.2.writePerm _ w
  have bound := bounds he
  have big : 168 < a.capacity := Nat.lt_of_lt_of_le (by unfold need;cases a.preset <;> decide) en
  have endPos := endAt a en
  have win : RAMWindow (addr (a.out+8)) (160+8*(signers a).length) :=
    lantern_sha256_at.readWindow (by unfold Fits;omega) (by omega)
      (fun q r => (write q ⟨en,hit,r⟩).1)
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ hq => of_decide_eq_true hq,rfl⟩,
    ⟨bd,ag,placed,load.mapped,fun _ => rfl,?_,by change 2 ≤ 8;decide,?_,?_,?_,rfl,?_,?_,
    ?_,?_,?_,fun q r => read q (childRead en hit q r),fun q w => write q (childWrite en hit q w)⟩,?_,?_⟩
  · change childBase e a.preset = childBase e a.preset + 0#64
    rw [BitVec.add_zero]
  · intro i hi
    change i < 2 at hi
    match i with
    | 0 => exact ptr
    | 1 => exact num
    | i+2 => omega
  · intro x hx
    simp only [Reference.SortU64.argsList,sortArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> omega
  · change (s.reg 2).toNat % 16 = 0
    rw [top];exact ha.2.spAligned
  · change 0x80000000 + 0 ≤ (s.reg 2).toNat ∧ (s.reg 2).toNat ≤ 0x100000000
    rw [top];exact ha.2.stackRAM
  · change (s.reg 1).toNat % 2 = 0
    rw [link];exact ha.2.raEven
  · intro q sq
    exact (Nat.not_le_of_lt sq.2 sq.1).elim
  · exact fun q w c => ha.1.separate q c (childWrite en hit q w)
  · intro q sq
    exact (Nat.not_le_of_lt sq.2 sq.1).elim
  · change RAMWindow (addr (a.out+168)) (8*(signers a).length)
    unfold RAMWindow at win ⊢
    rw [addrVal (by omega)] at win
    rw [addrVal (by omega)]
    omega
  · exact lantern_sha256_at.readWindow (fixedSpan he en hit (off:=16) (by decide)).fit
      (by decide) (fun q r => read q (childRead en hit q (.inr r)))

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

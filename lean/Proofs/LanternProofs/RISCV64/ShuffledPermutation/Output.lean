import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Exit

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


open Lantern.Reference.ForkDataRoot (Wrote)
variable {x : Nat}

theorem storeOutput (ha : admitted e m a)
    (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 < 572 ∧ i+4 ≠ 460 ∧ i ≠ 460 ∧ i+4 ≠ 516 ∧ i ≠ 516) (lt : 0 < i)
    (d base : Reg) (off : BitVec 12) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (sd d base off))
    (fit : Fits p 8) (al : p%8 = 0) (ptr : s.reg base + off.signExtend 64 = addr p)
    (out : ∀ q, Within p 8 q → Within a.out a.outBytes q)
    (val : s.reg d = addr x) (bound : x < 2^64) (save : Saved e s.mem) (frame : Frame e a m s.mem) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i true p 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p 8 x ∧ Saved e t.mem ∧ Frame e a m t.mem := by
  have can (q : Addr) (z : Within p 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.writePerm q (.inr (out q z))).1
  obtain ⟨win,align,_⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (sd d base off) :=
    lantern_validator_room.retire_store_8 _ _ h.agree h.board 4 d base off win align
  let c := store64Mem s.mem (addr p) (s.reg d)
  have eq : effect s (sd d base off) = {cpuAdvance s 4 with mem := c} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + off.signExtend 64) (s.reg d)} = _
    rw [ptr]
  have wr : Wrote s.mem c p 8 x := by
    have value : (s.reg d).toNat = x := by rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact ⟨(u64At_store64Mem _ _ _ fit).trans value,store64Mem_outside _ _ _ fit⟩
  obtain ⟨v,t,ht,path,regs,w⟩ := putWord ha h even lim lt _
    wide dec rt rfl eq (fun q hq => ha.2.dataApart q (.inr (out q hq))) wr
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩)
  refine ⟨v,t,ht,path,regs,w,save.keep ha (by decide) ?_,?_⟩
  · intro q hq
    exact w.frame q fun ho =>
      (ha.2.stackApart _ (localByte ha (i := 80) (n := 88) (by decide) hq)).2.2 (.inr (out q ho))
  · intro q nw ns;exact (w.frame q fun ho => nw (.inr (out q ho))).trans (frame q nw ns)

def metadata (e : Env) (a : Args) :=
  [quiet e 116,rwEvent e 120 true (a.out+8) 8,rwEvent e 124 true (a.out+16) 8,quiet e 128]

theorem writeHeaders (l : Layout m a n) (ha : admitted e m a)
    (h : Base e m a u s 116 n) (bc : s.reg 24 = addr (buckets n)) :
    ∃ v t, Ready e a.preset (if n = 0 then 408 else 132) v t ∧ Segment e u s v t (metadata e a) ∧
      Output e m a t n ∧ t.reg 9 = addr n ∧ t.reg 18 = addr a.seed ∧ t.reg 19 = addr a.work ∧
      t.reg 20 = addr a.out ∧ t.reg 24 = addr (buckets n) := by
  let s116 := s
  have h116 : Ready e a.preset 116 u s116 := h.toReady
  have lim := l.limit
  have al := l.entry.outAlign
  obtain ⟨u120,s120,h120,w116,z116⟩ := writeReg h116 (by decide) (by decide) (addi 5 0 24) (by cases a.preset <;> decide) (decode116 a.preset _ h116.board)
    (lantern_store_size.retireAddi _ _ h116.agree h116.board 5 0 24) rfl 5 (by decide) ((24#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)

  have sv : Saved e s120.mem := z116.mem.symm ▸ h.saved
  have fr : Frame e a m s120.mem := by rw [z116.mem];exact fun q _ ns => h.original q ns
  obtain ⟨u124,s124,h124,w120,r120,wr120,sv120,fr120⟩ := storeOutput ha h120 (by decide)
    (by decide) (by decide) 5 20 8 (by cases a.preset <;> decide) (decode120 a.preset _ h120.board)
    (l.outFit (i := 8) (by omega)) (by omega)
    (by rw [z116.other _ (by decide),h.out];exact (BitVec.ofNat_add a.out 8).symm)
    (fun _ z => l.outRange (by omega) z)
    (x := 24) (by rw [z116.value])
    (by omega) sv fr
  obtain ⟨u128,s128,h128,w124,r124,wr124,sv124,fr124⟩ := storeOutput ha h124 (by decide)
    (by decide) (by decide) 9 20 16 (by cases a.preset <;> decide) (decode124 a.preset _ h124.board)
    (l.outFit (i := 16) (by omega)) (by omega)
    (by rw [r120,z116.other _ (by decide),h.out];exact (BitVec.ofNat_add a.out 16).symm)
    (fun _ z => l.outRange (by omega) z)
    (x := n) (by rw [r120,z116.other _ (by decide),h.count])
    (by omega) sv120 fr120

  obtain ⟨v,t,ht,w128,mm,rr⟩ := jump128 h128 (n = 0) (by
    rw [r124,r120,z116.other _ (by decide),h.count,← BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2^64)];rfl)
  have eq (d : Reg) (ne : d ≠ 5) : t.reg d = s.reg d := by rw [rr,r124,r120,z116.other _ ne]
  have heads := headers l (b := s120.mem)
    (fun q hr => by rw [z116.mem];exact h.original q fun hs => (ha.2.stackApart q hs).2.1 hr) wr120 wr124
  exact ⟨_,_,ht,((w116.join w120).join w124).join w128,
    ⟨mm.symm ▸ sv124,mm.symm ▸ fr124,fun d hd => by
      rw [rr,r124,r120];exact (h.held.put z116 (by decide)) d hd,mm.symm ▸ heads⟩,
    (eq _ (by decide)).trans h.count,(eq _ (by decide)).trans h.seed,(eq _ (by decide)).trans h.work,
    (eq _ (by decide)).trans h.out,(eq _ (by decide)).trans bc⟩

end Lantern.Proofs.RISCV64.ShuffledPermutation

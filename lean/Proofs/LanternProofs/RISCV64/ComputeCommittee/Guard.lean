import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Arithmetic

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


abbrev Keep (d : Reg) := Guard d ∨ d = 9 ∨ d = 18 ∨ d = 21 ∨ d = 15

theorem Base.carry (h : Base e m a u s i) (ht : Ready e a.preset j v t)
    (mem : t.mem = s.mem) (regs : ∀ d, Keep d → t.reg d = s.reg d) : Base e m a v t j :=
  ⟨ht,(regs 9 (by decide)).trans h.input,(regs 18 (by decide)).trans h.seed,
    (regs 21 (by decide)).trans h.work,(regs 15 (by decide)).trans h.out,
    mem.symm ▸ h.saved,mem.symm ▸ h.original,fun d hd => (regs d (.inl hd)).trans (h.held d hd),
    by rw [mem];exact h.count⟩

theorem Base.put (h : Base e m a u s i) (ht : Ready e a.preset j v t)
    {d : Reg} {x : Addr} (p : ForkDataRoot.Put s t d x) (ok : ¬Keep d) :
    Base e m a v t j :=
  h.carry ht p.mem (fun k hk => p.other k (by intro e;subst k;contradiction))

theorem checkCount (h : Base e m a u s 76) (ct : s.reg 7 = addr (u64At m a.count)) :
    ∃ v t, Base e m a v t (if u64At m a.count = 0 then 292 else 80) ∧
      Segment e u s v t [quiet e 76] ∧ ∀ d, t.reg d = s.reg d := by
  obtain ⟨v,t,ht,w,mem,r⟩ := jump76 h.toReady (u64At m a.count = 0) (by
    rw [ct];exact addrZero (GetRandaoMix.u64At_lt m _))
  exact ⟨_,_,h.carry ht mem (fun j _ => r j),w,r⟩

theorem checkIndex (h : Base e m a u s 80) (ix : s.reg 6 = addr (u64At m a.index)) :
    ∃ v t, Base e m a v t (if ¬next m a < 2^64 then 284 else 88) ∧
      Segment e u s v t [quiet e 80,quiet e 84] ∧ t.reg 6 = addr (next m a) ∧
      ∀ d, d ≠ 6 → t.reg d = s.reg d := by
  let s80 := s
  have h80 : Ready e a.preset 80 u s80 := h.toReady
  obtain ⟨u84,s84,h84,w80,z80⟩ := writeReg h80 (by decide) (by decide) (addi 6 6 1) (by cases a.preset <;> decide) (decode80 a.preset _ h80.board)
    (lantern_store_size.retireAddi _ _ h80.agree h80.board 6 6 1) rfl 6 (by decide) (s80.reg 6 + (1#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h80.pc,h80.sp,rfl,rfl⟩)

  have val : s84.reg 6 = addr (next m a) := by
    rw [z80.value,show s80.reg 6 = _ from ix];exact (BitVec.ofNat_add _ 1).symm
  obtain ⟨v,t,ht,w,mem,r⟩ := jump84 h84 (¬next m a < 2^64) (by
    rw [val];exact nextZero m a)
  exact ⟨_,_,(h.put h84 z80 (by decide)).carry ht mem (fun j _ => r j),w80.join w,
    (r 6).trans val,fun d hd => (r d).trans (z80.other d hd)⟩

theorem checkProduct (h : Base e m a u s 88) (n : s.reg 5 = addr (len m a))
    (ix : s.reg 6 = addr (next m a)) (fit : next m a < 2^64) :
    ∃ v t, Base e m a v t (if ¬product m a < 2^64 then 284 else 96) ∧
      Segment e u s v t [quiet e 88,quiet e 92] ∧ ∀ d, d ≠ 29 → t.reg d = s.reg d := by
  have nf : len m a < 2^64 := GetRandaoMix.u64At_lt _ _
  obtain ⟨u92,s92,h92,w88,z88⟩ := writeReg h.toReady (by decide) (by decide) mulhi
    (by cases a.preset <;> decide) (decode88 a.preset _ h.board) (highRetired h.toReady) rfl
    29 (by decide) (addr (product m a / 2^64)) (by
      change cpuPut (cpuAdvance s 4) 29 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s.reg 5) (s.reg 6) .High) = _
      rw [mult_unsigned_high,n,ix,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt nf,Nat.mod_eq_of_lt fit];rfl)
    rfl (ds := []) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  obtain ⟨v,t,ht,w,mem,r⟩ := jump92 h92 (¬product m a < 2^64) (by
    rw [z88.value];exact not_congr (high_zero_iff _ _ nf fit))
  exact ⟨_,_,(h.put h92 z88 (by decide)).carry ht mem (fun j _ => r j),w88.join w,
    fun d hd => (r d).trans (z88.other d hd)⟩

end Lantern.Proofs.RISCV64.ComputeCommittee

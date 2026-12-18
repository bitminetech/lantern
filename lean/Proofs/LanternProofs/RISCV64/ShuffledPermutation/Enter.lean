import LanternProofs.RISCV64.ShuffledPermutation.Decode0
import LanternProofs.RISCV64.ShuffledPermutation.Decode1
import LanternProofs.RISCV64.ShuffledPermutation.Access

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
theorem wordEq (fit : Fits p 8) (same : ∀ q, Within p 8 q → b q = m q) :
    u64At b p = u64At m p :=
  GetMaxPayloadGasLimit.readLE_congr (fun _ hj => same _ (inside fit hj))


def savedReg (j : Nat) : Reg := if j = 0 then 1 else if j = 1 then 9 else BitVec.ofNat 5 (16+j)
def Saved (e : Env) (m : Reference.Memory) (n : Nat := 11) :=
  ∀ j < n, u64At m (low e + (80+8*j)) = (e.cpu.reg (savedReg j)).toNat

theorem Saved.keep (ha : admitted e m a) (h : Saved e b n) (hn : n ≤ 11)
    {f : Reference.Memory} (same : ∀ q, Within (low e+80) 88 q → f q = b q) : Saved e f n := by
  intro j hj
  exact (wordEq (localFit ha (by omega)) (fun q hq => same q (by unfold Within at *;omega))).trans (h j hj)

theorem Saved.more (ha : admitted e m a) (h : Saved e b n) (hn : n < 11)
    {f : Reference.Memory} {x : Addr} (w : Wrote b f (low e+(80+8*n)) 8 x.toNat)
    (val : x = e.cpu.reg (savedReg n)) : Saved e f (n+1) := by
  intro j hj
  by_cases eq : j = n
  · subst j;rw [← val];exact w.value
  · have before : j < n := by omega
    exact (wordEq (localFit ha (by omega)) (fun q hq => w.frame q (by unfold Within at *;omega))).trans
      (h j before)

def opening (e : Env) := [quiet e 0,
  rwEvent e 4 true (low e+80) 8,
  rwEvent e 8 true (low e+88) 8,
  rwEvent e 12 true (low e+96) 8,
  rwEvent e 16 true (low e+104) 8,
  rwEvent e 20 true (low e+112) 8,
  rwEvent e 24 true (low e+120) 8,
  rwEvent e 28 true (low e+128) 8,
  rwEvent e 32 true (low e+136) 8,
  rwEvent e 36 true (low e+144) 8,
  rwEvent e 40 true (low e+152) 8,
  rwEvent e 44 true (low e+160) 8]

theorem beginRun (ha : admitted e m a) :
    ∃ v t, Ready e a.preset 48 v t ∧ Segment e e.sail e.cpu v t (opening e) ∧ Saved e t.mem ∧
      (∀ q, ¬stack e q → t.mem q = m q) ∧
      ∀ d, d ≠ 2 → t.reg d = e.cpu.reg d := by
  have h := Ready.initial ha
  obtain ⟨u4,s4,h4,w0,r4⟩ := writeReg h (by decide) (by decide) _ (by cases a.preset <;> decide)
    (decode0 a.preset _ h.board) (lantern_store_size.retireAddi _ _ h.agree h.board 2 2 (-176)) rfl
    2 (by decide) (e.cpu.reg 2 + (-176#64)) rfl (by exact lowAddr ha) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have reg4 (d) (hd : d ≠ 2) : s4.reg d = e.cpu.reg d := r4.other d hd
  have save4 : Saved e s4.mem 0 := by intro j hj;omega
  have mem4 (q) (_ns : ¬stack e q) : s4.mem q = m q := by rw [r4.mem,ha.2.memory]
  obtain ⟨u8,s8,h8,w4,r8,z8⟩ := save ha h4 (by decide) (by decide) (by decide)
    1 80 (by cases a.preset <;> decide) (decode4 a.preset _ h4.board) 80 (by decide) (by decide) (by
      rw [h4.sp];exact (BitVec.ofNat_add (low e) 80).symm)
  have reg8 (d) (hd : d ≠ 2) : s8.reg d = e.cpu.reg d := (r8 d).trans (reg4 d hd)
  have save8 : Saved e s8.mem 1 := save4.more ha (by decide) z8 (reg4 1 (by decide))
  have mem8 (q) (ns : ¬stack e q) : s8.mem q = m q :=
    (z8.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem4 q ns)
  obtain ⟨u12,s12,h12,w8,r12,z12⟩ := save ha h8 (by decide) (by decide) (by decide)
    9 88 (by cases a.preset <;> decide) (decode8 a.preset _ h8.board) 88 (by decide) (by decide) (by
      rw [h8.sp];exact (BitVec.ofNat_add (low e) 88).symm)
  have reg12 (d) (hd : d ≠ 2) : s12.reg d = e.cpu.reg d := (r12 d).trans (reg8 d hd)
  have save12 : Saved e s12.mem 2 := save8.more ha (by decide) z12 (reg8 9 (by decide))
  have mem12 (q) (ns : ¬stack e q) : s12.mem q = m q :=
    (z12.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem8 q ns)
  obtain ⟨u16,s16,h16,w12,r16,z16⟩ := save ha h12 (by decide) (by decide) (by decide)
    18 96 (by cases a.preset <;> decide) (decode12 a.preset _ h12.board) 96 (by decide) (by decide) (by
      rw [h12.sp];exact (BitVec.ofNat_add (low e) 96).symm)
  have reg16 (d) (hd : d ≠ 2) : s16.reg d = e.cpu.reg d := (r16 d).trans (reg12 d hd)
  have save16 : Saved e s16.mem 3 := save12.more ha (by decide) z16 (reg12 18 (by decide))
  have mem16 (q) (ns : ¬stack e q) : s16.mem q = m q :=
    (z16.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem12 q ns)
  obtain ⟨u20,s20,h20,w16,r20,z20⟩ := save ha h16 (by decide) (by decide) (by decide)
    19 104 (by cases a.preset <;> decide) (decode16 a.preset _ h16.board) 104 (by decide) (by decide) (by
      rw [h16.sp];exact (BitVec.ofNat_add (low e) 104).symm)
  have reg20 (d) (hd : d ≠ 2) : s20.reg d = e.cpu.reg d := (r20 d).trans (reg16 d hd)
  have save20 : Saved e s20.mem 4 := save16.more ha (by decide) z20 (reg16 19 (by decide))
  have mem20 (q) (ns : ¬stack e q) : s20.mem q = m q :=
    (z20.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem16 q ns)
  obtain ⟨u24,s24,h24,w20,r24,z24⟩ := save ha h20 (by decide) (by decide) (by decide)
    20 112 (by cases a.preset <;> decide) (decode20 a.preset _ h20.board) 112 (by decide) (by decide) (by
      rw [h20.sp];exact (BitVec.ofNat_add (low e) 112).symm)
  have reg24 (d) (hd : d ≠ 2) : s24.reg d = e.cpu.reg d := (r24 d).trans (reg20 d hd)
  have save24 : Saved e s24.mem 5 := save20.more ha (by decide) z24 (reg20 20 (by decide))
  have mem24 (q) (ns : ¬stack e q) : s24.mem q = m q :=
    (z24.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem20 q ns)
  obtain ⟨u28,s28,h28,w24,r28,z28⟩ := save ha h24 (by decide) (by decide) (by decide)
    21 120 (by cases a.preset <;> decide) (decode24 a.preset _ h24.board) 120 (by decide) (by decide) (by
      rw [h24.sp];exact (BitVec.ofNat_add (low e) 120).symm)
  have reg28 (d) (hd : d ≠ 2) : s28.reg d = e.cpu.reg d := (r28 d).trans (reg24 d hd)
  have save28 : Saved e s28.mem 6 := save24.more ha (by decide) z28 (reg24 21 (by decide))
  have mem28 (q) (ns : ¬stack e q) : s28.mem q = m q :=
    (z28.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem24 q ns)
  obtain ⟨u32,s32,h32,w28,r32,z32⟩ := save ha h28 (by decide) (by decide) (by decide)
    22 128 (by cases a.preset <;> decide) (decode28 a.preset _ h28.board) 128 (by decide) (by decide) (by
      rw [h28.sp];exact (BitVec.ofNat_add (low e) 128).symm)
  have reg32 (d) (hd : d ≠ 2) : s32.reg d = e.cpu.reg d := (r32 d).trans (reg28 d hd)
  have save32 : Saved e s32.mem 7 := save28.more ha (by decide) z32 (reg28 22 (by decide))
  have mem32 (q) (ns : ¬stack e q) : s32.mem q = m q :=
    (z32.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem28 q ns)
  obtain ⟨u36,s36,h36,w32,r36,z36⟩ := save ha h32 (by decide) (by decide) (by decide)
    23 136 (by cases a.preset <;> decide) (decode32 a.preset _ h32.board) 136 (by decide) (by decide) (by
      rw [h32.sp];exact (BitVec.ofNat_add (low e) 136).symm)
  have reg36 (d) (hd : d ≠ 2) : s36.reg d = e.cpu.reg d := (r36 d).trans (reg32 d hd)
  have save36 : Saved e s36.mem 8 := save32.more ha (by decide) z36 (reg32 23 (by decide))
  have mem36 (q) (ns : ¬stack e q) : s36.mem q = m q :=
    (z36.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem32 q ns)
  obtain ⟨u40,s40,h40,w36,r40,z40⟩ := save ha h36 (by decide) (by decide) (by decide)
    24 144 (by cases a.preset <;> decide) (decode36 a.preset _ h36.board) 144 (by decide) (by decide) (by
      rw [h36.sp];exact (BitVec.ofNat_add (low e) 144).symm)
  have reg40 (d) (hd : d ≠ 2) : s40.reg d = e.cpu.reg d := (r40 d).trans (reg36 d hd)
  have save40 : Saved e s40.mem 9 := save36.more ha (by decide) z40 (reg36 24 (by decide))
  have mem40 (q) (ns : ¬stack e q) : s40.mem q = m q :=
    (z40.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem36 q ns)
  obtain ⟨u44,s44,h44,w40,r44,z44⟩ := save ha h40 (by decide) (by decide) (by decide)
    25 152 (by cases a.preset <;> decide) (decode40 a.preset _ h40.board) 152 (by decide) (by decide) (by
      rw [h40.sp];exact (BitVec.ofNat_add (low e) 152).symm)
  have reg44 (d) (hd : d ≠ 2) : s44.reg d = e.cpu.reg d := (r44 d).trans (reg40 d hd)
  have save44 : Saved e s44.mem 10 := save40.more ha (by decide) z44 (reg40 25 (by decide))
  have mem44 (q) (ns : ¬stack e q) : s44.mem q = m q :=
    (z44.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem40 q ns)
  obtain ⟨u48,s48,h48,w44,r48,z48⟩ := save ha h44 (by decide) (by decide) (by decide)
    26 160 (by cases a.preset <;> decide) (decode44 a.preset _ h44.board) 160 (by decide) (by decide) (by
      rw [h44.sp];exact (BitVec.ofNat_add (low e) 160).symm)
  have reg48 (d) (hd : d ≠ 2) : s48.reg d = e.cpu.reg d := (r48 d).trans (reg44 d hd)
  have save48 : Saved e s48.mem 11 := save44.more ha (by decide) z48 (reg44 26 (by decide))
  have mem48 (q) (ns : ¬stack e q) : s48.mem q = m q :=
    (z48.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem44 q ns)
  exact ⟨_,_,h48,(((((((((((w0.join w4).join w8).join w12).join w16).join w20).join w24).join w28).join w32).join w36).join w40).join w44),save48,mem48,reg48⟩

end Lantern.Proofs.RISCV64.ShuffledPermutation

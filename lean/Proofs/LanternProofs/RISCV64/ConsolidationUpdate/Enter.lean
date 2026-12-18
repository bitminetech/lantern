import LanternProofs.RISCV64.ConsolidationUpdate.Access

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

theorem Held.same (hs : Held e s) (eq : ∀ d, t.reg d = s.reg d) : Held e t :=
  fun _ h n => (eq _).trans (hs _ h n)

def Saved (e : Env) (b : Reference.Memory) :=
  u64At b (low e+48) = (e.cpu.reg 1).toNat ∧
  u64At b (low e+0) = (e.cpu.reg 10).toNat ∧
  u64At b (low e+8) = (e.cpu.reg 11).toNat ∧
  u64At b (low e+16) = (e.cpu.reg 14).toNat ∧
  u64At b (low e+24) = (e.cpu.reg 15).toNat

def opening (e : Env) := [quiet e 0,rwEvent e 4 true (low e+48) 8,rwEvent e 8 true (low e+0) 8,
  rwEvent e 12 true (low e+8) 8,rwEvent e 16 true (low e+16) 8,rwEvent e 20 true (low e+24) 8]

theorem beginRun (ha : admitted e m a) :
    ∃ v t, Ready e (mode a) 24 v t ∧ Segment e e.sail e.cpu v t (opening e) ∧ Saved e t.mem ∧
      Original e m t.mem ∧ ∀ d, d ≠ 2 → t.reg d = e.cpu.reg d := by
  have h := Ready.initial ha
  obtain ⟨u4,s4,h4,w0,r4⟩ := writeReg h (by decide) (by decide) _ (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode0 (mode a) _ h.board)
    (lantern_store_size.retireAddi _ _ h.agree h.board 2 2 (-64)) rfl
    2 (by decide) (e.cpu.reg 2 + (-64#64)) rfl (by exact lowAddr ha) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have reg4 (d) (hd : d ≠ 2) : s4.reg d = e.cpu.reg d := r4.other d hd
  have mem4 (q) (_ns : ¬stack e q) : s4.mem q = m q := by rw [r4.mem,ha.2.memory]
  obtain ⟨u8,s8,h8,w4,r8,z8⟩ := save ha h4 (by decide) (by decide) (by decide)
    1 48 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode4 (mode a) _ h4.board) 48 (by decide) (by decide) (by
      rw [h4.sp];exact (BitVec.ofNat_add (low e) 48).symm)
  have reg8 (d) (hd : d ≠ 2) : s8.reg d = e.cpu.reg d := (r8 d).trans (reg4 d hd)
  have mem8 (q) (ns : ¬stack e q) : s8.mem q = m q :=
    (z8.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem4 q ns)
  obtain ⟨u12,s12,h12,w8,r12,z12⟩ := save ha h8 (by decide) (by decide) (by decide)
    10 0 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode8 (mode a) _ h8.board) 0 (by decide) (by decide) (by
      rw [h8.sp];exact (BitVec.ofNat_add (low e) 0).symm)
  have reg12 (d) (hd : d ≠ 2) : s12.reg d = e.cpu.reg d := (r12 d).trans (reg8 d hd)
  have mem12 (q) (ns : ¬stack e q) : s12.mem q = m q :=
    (z12.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem8 q ns)
  obtain ⟨u16,s16,h16,w12,r16,z16⟩ := save ha h12 (by decide) (by decide) (by decide)
    11 8 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode12 (mode a) _ h12.board) 8 (by decide) (by decide) (by
      rw [h12.sp];exact (BitVec.ofNat_add (low e) 8).symm)
  have reg16 (d) (hd : d ≠ 2) : s16.reg d = e.cpu.reg d := (r16 d).trans (reg12 d hd)
  have mem16 (q) (ns : ¬stack e q) : s16.mem q = m q :=
    (z16.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem12 q ns)
  obtain ⟨u20,s20,h20,w16,r20,z20⟩ := save ha h16 (by decide) (by decide) (by decide)
    14 16 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode16 (mode a) _ h16.board) 16 (by decide) (by decide) (by
      rw [h16.sp];exact (BitVec.ofNat_add (low e) 16).symm)
  have reg20 (d) (hd : d ≠ 2) : s20.reg d = e.cpu.reg d := (r20 d).trans (reg16 d hd)
  have mem20 (q) (ns : ¬stack e q) : s20.mem q = m q :=
    (z20.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem16 q ns)
  obtain ⟨u24,s24,h24,w20,r24,z24⟩ := save ha h20 (by decide) (by decide) (by decide)
    15 24 (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode20 (mode a) _ h20.board) 24 (by decide) (by decide) (by
      rw [h20.sp];exact (BitVec.ofNat_add (low e) 24).symm)
  have reg24 (d) (hd : d ≠ 2) : s24.reg d = e.cpu.reg d := (r24 d).trans (reg20 d hd)
  have mem24 (q) (ns : ¬stack e q) : s24.mem q = m q :=
    (z24.frame q (fun hq => ns (localByte ha (by decide) hq))).trans (mem20 q ns)
  refine ⟨_,_,h24,(((((w0.join w4).join w8).join w12).join w16).join w20),?_,mem24,reg24⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · have eq := z8.value
    rw [reg4 _ (by decide)] at eq
    refine (wordEq (localFit ha (by decide)) ?_).trans eq
    intro q hq
    rw [z24.frame q (by unfold Within at *;omega),
      z20.frame q (by unfold Within at *;omega),
      z16.frame q (by unfold Within at *;omega),
      z12.frame q (by unfold Within at *;omega)]
  · have eq := z12.value
    rw [reg8 _ (by decide)] at eq
    refine (wordEq (localFit ha (by decide)) ?_).trans eq
    intro q hq
    rw [z24.frame q (by unfold Within at *;omega),
      z20.frame q (by unfold Within at *;omega),
      z16.frame q (by unfold Within at *;omega)]
  · have eq := z16.value
    rw [reg12 _ (by decide)] at eq
    refine (wordEq (localFit ha (by decide)) ?_).trans eq
    intro q hq
    rw [z24.frame q (by unfold Within at *;omega),
      z20.frame q (by unfold Within at *;omega)]
  · have eq := z20.value
    rw [reg16 _ (by decide)] at eq
    refine (wordEq (localFit ha (by decide)) ?_).trans eq
    intro q hq
    rw [z24.frame q (by unfold Within at *;omega)]
  · have eq := z24.value
    rw [reg20 _ (by decide)] at eq
    exact eq

def prep (e : Env) := opening e ++ [quiet e 24,quiet e 28,quiet e 32]
structure Prepared (e : Env) (m : Reference.Memory) (a : Args) (v : SailMachine) (s : CPU) : Prop where
  ready : Ready e (mode a) 36 v s
  path : Segment e e.sail e.cpu v s (prep e)
  held : Held e s
  saved : Saved e s.mem
  original : Original e m s.mem
  state : s.reg 10 = addr a.state
  cfg : s.reg 11 = addr a.config
  scratch : s.reg 12 = addr a.scratch
  dest : s.reg 13 = addr (tmp e)
  upperRegs : ∀ j : Reg, 14 ≤ j.toNat → s.reg j = e.cpu.reg j

theorem prepare (ha : admitted e m a) : ∃ v s, Prepared e m a v s := by
  obtain ⟨u24,s24,h24,pre,sv,og,reg⟩ := beginRun ha
  have held : Held e s24 := by
    intro r hr ne
    apply reg
    simp [lp64dPreservedRegs] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
  obtain ⟨u28,s28,h28,w24,z24⟩ := writeReg h24 (by decide) (by decide) (addi 11 12 0) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode24 (mode a) _ h24.board)
    (lantern_store_size.retireAddi _ _ h24.agree h24.board 11 12 0) rfl 11 (by decide) (s24.reg 12) (by change cpuPut (cpuAdvance s24 4) 11 (s24.reg 12 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  obtain ⟨u32,s32,h32,w28,z28⟩ := writeReg h28 (by decide) (by decide) (addi 12 13 0) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode28 (mode a) _ h28.board)
    (lantern_store_size.retireAddi _ _ h28.agree h28.board 12 13 0) rfl 12 (by decide) (s28.reg 13) (by change cpuPut (cpuAdvance s28 4) 12 (s28.reg 13 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  obtain ⟨u36,s36,h36,w32,z32⟩ := writeReg h32 (by decide) (by decide) (addi 13 2 32) (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode32 (mode a) _ h32.board)
    (lantern_store_size.retireAddi _ _ h32.agree h32.board 13 2 32) rfl 13 (by decide) (s32.reg 2 + (32#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)

  refine ⟨_,_,h36,pre.join ((w24.join w28).join w32),(((held).put z24 (by unfold Guard;decide)).put z28 (by unfold Guard;decide)).put z32 (by unfold Guard;decide),
    by rw [z32.mem,z28.mem,z24.mem];exact sv,by rw [z32.mem,z28.mem,z24.mem];exact og,?_,?_,?_,?_,?_⟩
  · rw [z32.other 10 (by decide),z28.other 10 (by decide),z24.other 10 (by decide),reg _ (by decide)];exact ha.2.argRegs 0 (by change 0 < 6;decide)
  · rw [z32.other 11 (by decide),z28.other 11 (by decide),z24.value,reg _ (by decide)];exact ha.2.argRegs 2 (by change 2 < 6;decide)
  · rw [z32.other _ (by decide),z28.value,z24.other _ (by decide),reg _ (by decide)]
    exact ha.2.argRegs 3 (by change 3 < 6;decide)
  · rw [z32.value,h32.sp];exact (BitVec.ofNat_add _ 32).symm
  · intro j hj
    rw [z32.other j (by bv_omega),z28.other j (by bv_omega),z24.other j (by bv_omega),reg j (by bv_omega)]

end Lantern.Proofs.RISCV64.ConsolidationUpdate

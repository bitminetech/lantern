import LanternProofs.RISCV64.MerkleBranch.Decode9
import LanternProofs.RISCV64.MerkleBranch.Decode10
import LanternProofs.RISCV64.MerkleBranch.Advance

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleBranch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleBranch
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
theorem restore (ha : admitted e m a) (h : Ready e i u s) (lo : 0 < i) (hi : i+4 < 344)
    (even : i%2 = 0) (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (off : BitVec 12)
    (wide : isRVC (half i) = false) (dec : Dec32 u i (readAt d 2 off))
    (j : Nat) (lim : j+8 ≤ 224) (al : j%8 = 0) (offset : off.signExtend 64 = addr j)
    (x : Addr) (val : u64At s.mem (low e+j) = x.toNat) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [rwEvent e i false (low e+j) 8] ∧
      ForkDataRoot.Put s t d x := by
  have ptr : s.reg 2 + off.signExtend 64 = addr (low e+j) := by
    rw [h.sp,atSP,ite_eq_right (by omega),offset,← BitVec.ofNat_add]
  obtain ⟨v,t,l,w,r⟩ := load8 h even hi lo d hd 2 off wide dec _
    (localFit ha lim) (by have := lowAligned ha;omega) (fun q z => by
      rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha lim z)).1) ptr
  change ForkDataRoot.Put s t d (addr (u64At s.mem (low e+j))) at r
  rw [val,addr,BitVec.ofNat_toNat] at r
  exact ⟨v,t,l,w,r⟩

def back (e : Env) := [
  rwEvent e 296 false (low e+128) 8,
  rwEvent e 300 false (low e+136) 8,
  rwEvent e 304 false (low e+144) 8,
  rwEvent e 308 false (low e+152) 8,
  rwEvent e 312 false (low e+160) 8,
  rwEvent e 316 false (low e+168) 8,
  rwEvent e 320 false (low e+176) 8,
  rwEvent e 324 false (low e+184) 8,
  rwEvent e 328 false (low e+192) 8,
  rwEvent e 332 false (low e+200) 8,
  rwEvent e 336 false (low e+208) 8,
  quiet e 340,quiet e 344]

theorem finish (ha : admitted e m a) (h296 : Ready e 296 u s) (regs : Held e s)
    (saved : Saved e s.mem) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (back e) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  let s296 := s
  have m296 : s296.mem = s.mem := rfl
  obtain ⟨u300,s300,h300,w296,z296⟩ := restore ha h296 (by decide) (by decide) (by decide) 1 (by decide) 128
    (by decide) (decode296 _ h296.board) 128 (by decide) (by decide) rfl (e.cpu.reg 1)
    (by rw [m296];exact saved 0 (by decide))
  have m300 : s300.mem = s.mem := z296.mem.trans m296
  obtain ⟨u304,s304,h304,w300,z300⟩ := restore ha h300 (by decide) (by decide) (by decide) 9 (by decide) 136
    (by decide) (decode300 _ h300.board) 136 (by decide) (by decide) rfl (e.cpu.reg 9)
    (by rw [m300];exact saved 1 (by decide))
  have m304 : s304.mem = s.mem := z300.mem.trans m300
  obtain ⟨u308,s308,h308,w304,z304⟩ := restore ha h304 (by decide) (by decide) (by decide) 18 (by decide) 144
    (by decide) (decode304 _ h304.board) 144 (by decide) (by decide) rfl (e.cpu.reg 18)
    (by rw [m304];exact saved 2 (by decide))
  have m308 : s308.mem = s.mem := z304.mem.trans m304
  obtain ⟨u312,s312,h312,w308,z308⟩ := restore ha h308 (by decide) (by decide) (by decide) 19 (by decide) 152
    (by decide) (decode308 _ h308.board) 152 (by decide) (by decide) rfl (e.cpu.reg 19)
    (by rw [m308];exact saved 3 (by decide))
  have m312 : s312.mem = s.mem := z308.mem.trans m308
  obtain ⟨u316,s316,h316,w312,z312⟩ := restore ha h312 (by decide) (by decide) (by decide) 20 (by decide) 160
    (by decide) (decode312 _ h312.board) 160 (by decide) (by decide) rfl (e.cpu.reg 20)
    (by rw [m312];exact saved 4 (by decide))
  have m316 : s316.mem = s.mem := z312.mem.trans m312
  obtain ⟨u320,s320,h320,w316,z316⟩ := restore ha h316 (by decide) (by decide) (by decide) 21 (by decide) 168
    (by decide) (decode316 _ h316.board) 168 (by decide) (by decide) rfl (e.cpu.reg 21)
    (by rw [m316];exact saved 5 (by decide))
  have m320 : s320.mem = s.mem := z316.mem.trans m316
  obtain ⟨u324,s324,h324,w320,z320⟩ := restore ha h320 (by decide) (by decide) (by decide) 22 (by decide) 176
    (by decide) (decode320 _ h320.board) 176 (by decide) (by decide) rfl (e.cpu.reg 22)
    (by rw [m320];exact saved 6 (by decide))
  have m324 : s324.mem = s.mem := z320.mem.trans m320
  obtain ⟨u328,s328,h328,w324,z324⟩ := restore ha h324 (by decide) (by decide) (by decide) 23 (by decide) 184
    (by decide) (decode324 _ h324.board) 184 (by decide) (by decide) rfl (e.cpu.reg 23)
    (by rw [m324];exact saved 7 (by decide))
  have m328 : s328.mem = s.mem := z324.mem.trans m324
  obtain ⟨u332,s332,h332,w328,z328⟩ := restore ha h328 (by decide) (by decide) (by decide) 24 (by decide) 192
    (by decide) (decode328 _ h328.board) 192 (by decide) (by decide) rfl (e.cpu.reg 24)
    (by rw [m328];exact saved 8 (by decide))
  have m332 : s332.mem = s.mem := z328.mem.trans m328
  obtain ⟨u336,s336,h336,w332,z332⟩ := restore ha h332 (by decide) (by decide) (by decide) 25 (by decide) 200
    (by decide) (decode332 _ h332.board) 200 (by decide) (by decide) rfl (e.cpu.reg 25)
    (by rw [m332];exact saved 9 (by decide))
  have m336 : s336.mem = s.mem := z332.mem.trans m332
  obtain ⟨u340,s340,h340,w336,z336⟩ := restore ha h336 (by decide) (by decide) (by decide) 26 (by decide) 208
    (by decide) (decode336 _ h336.board) 208 (by decide) (by decide) rfl (e.cpu.reg 26)
    (by rw [m336];exact saved 10 (by decide))
  have m340 : s340.mem = s.mem := z336.mem.trans m336
  obtain ⟨z,b,hb,w340,r344⟩ := writeReg h340 (by decide) (by decide) _ (by decide)
    (decode340 _ h340.board) (lantern_store_size.retireAddi _ _ h340.agree h340.board 2 2 224) rfl
    2 (by decide) (s340.reg 2 + 224#64) rfl (by
      change s340.reg 2 + 224#64 = e.cpu.reg 2
      rw [show s340.reg 2 = addr (low e) from h340.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _)
    (ds := []) (Event.mk.injEq .. |>.mpr ⟨h340.pc,h340.sp,rfl,rfl⟩)
  have ra : s340.reg 1 = e.cpu.reg 1 := by
    rw [z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.value]
  have link := (r344.other 1 (by decide)).trans ra
  have al : (b.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.raEven
  have rt : Retired z b return32 := StateCopySize.retireEnd _ _ hb.agree hb.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have step := step32 hb.agree hb.board hb.code 344 (by decide) (by decide) hb.pc _
    (by decide) (decode344 _ hb.board) ret
  have run : Walk e.base (shaAddress e) e.textBytes z b fin (effect b return32) [quiet e 344] := by
    have obs : quiet e 344 = observe b return32 := (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last (hb.away (by decide)) step rfl sys ag
  refine ⟨⟨fin,effect b return32⟩,(((((((((((w296.join w300).join w304).join w308).join w312).join w316).join w320).join w324).join w328).join w332).join w336).join w340).1 run,⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,
    link,r344.mem.trans m340,?_⟩
  · intro j hj
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
    change b.reg _ = _
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hb.sp
    · change b.reg 3 = e.cpu.reg 3
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),regs 3 (by decide)]
    · change b.reg 4 = e.cpu.reg 4
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),regs 4 (by decide)]
    · change b.reg 8 = e.cpu.reg 8
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),regs 8 (by decide)]
    · change b.reg 9 = e.cpu.reg 9
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.value]
    · change b.reg 18 = e.cpu.reg 18
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.value]
    · change b.reg 19 = e.cpu.reg 19
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.value]
    · change b.reg 20 = e.cpu.reg 20
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.value]
    · change b.reg 21 = e.cpu.reg 21
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.value]
    · change b.reg 22 = e.cpu.reg 22
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.value]
    · change b.reg 23 = e.cpu.reg 23
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.value]
    · change b.reg 24 = e.cpu.reg 24
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.value]
    · change b.reg 25 = e.cpu.reg 25
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.value]
    · change b.reg 26 = e.cpu.reg 26
      rw [r344.other _ (by decide),z336.value]
    · change b.reg 27 = e.cpu.reg 27
      rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),regs 27 (by decide)]
  · change b.reg 10 = s.reg 10
    rw [r344.other _ (by decide),z336.other _ (by decide),z332.other _ (by decide),z328.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide)]

end Lantern.Proofs.RISCV64.MerkleBranch

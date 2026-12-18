import LanternProofs.RISCV64.MerkleRoot.Decode8
import LanternProofs.RISCV64.MerkleRoot.Decode9
import LanternProofs.RISCV64.MerkleRoot.Decode10
import LanternProofs.RISCV64.MerkleRoot.Advance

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
theorem restore (ha : admitted e m a) (h : Ready e i u s) (lo : 0 < i) (hi : i+4 < 328)
    (even : i%2 = 0) (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (off : BitVec 12)
    (wide : isRVC (half i) = false) (dec : Dec32 u i (readAt d 2 off))
    (j : Nat) (lim : j+8 ≤ 256) (al : j%8 = 0) (offset : off.signExtend 64 = addr j)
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
  rwEvent e 280 false (low e+160) 8,
  rwEvent e 284 false (low e+168) 8,
  rwEvent e 288 false (low e+176) 8,
  rwEvent e 292 false (low e+184) 8,
  rwEvent e 296 false (low e+192) 8,
  rwEvent e 300 false (low e+200) 8,
  rwEvent e 304 false (low e+208) 8,
  rwEvent e 308 false (low e+216) 8,
  rwEvent e 312 false (low e+224) 8,
  rwEvent e 316 false (low e+232) 8,
  rwEvent e 320 false (low e+240) 8,
  quiet e 324,quiet e 328]

theorem finish (ha : admitted e m a) (h280 : Ready e 280 u s) (regs : Held e s)
    (saved : Saved e s.mem) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (back e) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  let s280 := s
  have m280 : s280.mem = s.mem := rfl
  obtain ⟨u284,s284,h284,w280,z280⟩ := restore ha h280 (by decide) (by decide) (by decide) 1 (by decide) 160
    (by decide) (decode280 _ h280.board) 160 (by decide) (by decide) rfl (e.cpu.reg 1)
    (by rw [m280];exact saved 0 (by decide))
  have m284 : s284.mem = s.mem := z280.mem.trans m280
  obtain ⟨u288,s288,h288,w284,z284⟩ := restore ha h284 (by decide) (by decide) (by decide) 9 (by decide) 168
    (by decide) (decode284 _ h284.board) 168 (by decide) (by decide) rfl (e.cpu.reg 9)
    (by rw [m284];exact saved 1 (by decide))
  have m288 : s288.mem = s.mem := z284.mem.trans m284
  obtain ⟨u292,s292,h292,w288,z288⟩ := restore ha h288 (by decide) (by decide) (by decide) 18 (by decide) 176
    (by decide) (decode288 _ h288.board) 176 (by decide) (by decide) rfl (e.cpu.reg 18)
    (by rw [m288];exact saved 2 (by decide))
  have m292 : s292.mem = s.mem := z288.mem.trans m288
  obtain ⟨u296,s296,h296,w292,z292⟩ := restore ha h292 (by decide) (by decide) (by decide) 19 (by decide) 184
    (by decide) (decode292 _ h292.board) 184 (by decide) (by decide) rfl (e.cpu.reg 19)
    (by rw [m292];exact saved 3 (by decide))
  have m296 : s296.mem = s.mem := z292.mem.trans m292
  obtain ⟨u300,s300,h300,w296,z296⟩ := restore ha h296 (by decide) (by decide) (by decide) 20 (by decide) 192
    (by decide) (decode296 _ h296.board) 192 (by decide) (by decide) rfl (e.cpu.reg 20)
    (by rw [m296];exact saved 4 (by decide))
  have m300 : s300.mem = s.mem := z296.mem.trans m296
  obtain ⟨u304,s304,h304,w300,z300⟩ := restore ha h300 (by decide) (by decide) (by decide) 21 (by decide) 200
    (by decide) (decode300 _ h300.board) 200 (by decide) (by decide) rfl (e.cpu.reg 21)
    (by rw [m300];exact saved 5 (by decide))
  have m304 : s304.mem = s.mem := z300.mem.trans m300
  obtain ⟨u308,s308,h308,w304,z304⟩ := restore ha h304 (by decide) (by decide) (by decide) 22 (by decide) 208
    (by decide) (decode304 _ h304.board) 208 (by decide) (by decide) rfl (e.cpu.reg 22)
    (by rw [m304];exact saved 6 (by decide))
  have m308 : s308.mem = s.mem := z304.mem.trans m304
  obtain ⟨u312,s312,h312,w308,z308⟩ := restore ha h308 (by decide) (by decide) (by decide) 23 (by decide) 216
    (by decide) (decode308 _ h308.board) 216 (by decide) (by decide) rfl (e.cpu.reg 23)
    (by rw [m308];exact saved 7 (by decide))
  have m312 : s312.mem = s.mem := z308.mem.trans m308
  obtain ⟨u316,s316,h316,w312,z312⟩ := restore ha h312 (by decide) (by decide) (by decide) 24 (by decide) 224
    (by decide) (decode312 _ h312.board) 224 (by decide) (by decide) rfl (e.cpu.reg 24)
    (by rw [m312];exact saved 8 (by decide))
  have m316 : s316.mem = s.mem := z312.mem.trans m312
  obtain ⟨u320,s320,h320,w316,z316⟩ := restore ha h316 (by decide) (by decide) (by decide) 25 (by decide) 232
    (by decide) (decode316 _ h316.board) 232 (by decide) (by decide) rfl (e.cpu.reg 25)
    (by rw [m316];exact saved 9 (by decide))
  have m320 : s320.mem = s.mem := z316.mem.trans m316
  obtain ⟨u324,s324,h324,w320,z320⟩ := restore ha h320 (by decide) (by decide) (by decide) 26 (by decide) 240
    (by decide) (decode320 _ h320.board) 240 (by decide) (by decide) rfl (e.cpu.reg 26)
    (by rw [m320];exact saved 10 (by decide))
  have m324 : s324.mem = s.mem := z320.mem.trans m320
  obtain ⟨z,b,hb,w324,r328⟩ := writeReg h324 (by decide) (by decide) _ (by decide)
    (decode324 _ h324.board) (lantern_store_size.retireAddi _ _ h324.agree h324.board 2 2 256) rfl
    2 (by decide) (s324.reg 2 + 256#64) rfl (by
      change s324.reg 2 + 256#64 = e.cpu.reg 2
      rw [show s324.reg 2 = addr (low e) from h324.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _)
    (ds := []) (Event.mk.injEq .. |>.mpr ⟨h324.pc,h324.sp,rfl,rfl⟩)
  have ra : s324.reg 1 = e.cpu.reg 1 := by
    rw [z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.other _ (by decide),z280.value]
  have link := (r328.other 1 (by decide)).trans ra
  have al : (b.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.raEven
  have rt : Retired z b return32 := StateCopySize.retireEnd _ _ hb.agree hb.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have step := step32 hb.agree hb.board hb.code 328 (by decide) (by decide) hb.pc _
    (by decide) (decode328 _ hb.board) ret
  have run : Walk e.base (shaAddress e) e.textBytes z b fin (effect b return32) [quiet e 328] := by
    have obs : quiet e 328 = observe b return32 := (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last (hb.away (by decide)) step rfl sys ag
  refine ⟨⟨fin,effect b return32⟩,(((((((((((w280.join w284).join w288).join w292).join w296).join w300).join w304).join w308).join w312).join w316).join w320).join w324).1 run,⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,
    link,r328.mem.trans m324,?_⟩
  · intro j hj
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
    change b.reg _ = _
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hb.sp
    · change b.reg 3 = e.cpu.reg 3
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.other _ (by decide),z280.other _ (by decide),regs 3 (by decide)]
    · change b.reg 4 = e.cpu.reg 4
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.other _ (by decide),z280.other _ (by decide),regs 4 (by decide)]
    · change b.reg 8 = e.cpu.reg 8
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.other _ (by decide),z280.other _ (by decide),regs 8 (by decide)]
    · change b.reg 9 = e.cpu.reg 9
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.value]
    · change b.reg 18 = e.cpu.reg 18
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.value]
    · change b.reg 19 = e.cpu.reg 19
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.value]
    · change b.reg 20 = e.cpu.reg 20
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.value]
    · change b.reg 21 = e.cpu.reg 21
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.value]
    · change b.reg 22 = e.cpu.reg 22
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.value]
    · change b.reg 23 = e.cpu.reg 23
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.value]
    · change b.reg 24 = e.cpu.reg 24
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.value]
    · change b.reg 25 = e.cpu.reg 25
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.value]
    · change b.reg 26 = e.cpu.reg 26
      rw [r328.other _ (by decide),z320.value]
    · change b.reg 27 = e.cpu.reg 27
      rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.other _ (by decide),z280.other _ (by decide),regs 27 (by decide)]
  · change b.reg 10 = s.reg 10
    rw [r328.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.other _ (by decide),z280.other _ (by decide)]

end Lantern.Proofs.RISCV64.MerkleRoot

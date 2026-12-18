import LanternProofs.RISCV64.ShuffledIndex.Restore
import LanternProofs.RISCV64.ShuffledIndex.Decode8
import LanternProofs.RISCV64.ShuffledIndex.Decode9
import LanternProofs.RISCV64.ShuffledIndex.Decode10
import LanternProofs.RISCV64.ShuffledIndex.Decode11

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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

def popOK (e : Env) := [
  rwEvent e 284 false (low e+80) 8,
  rwEvent e 288 false (low e+88) 8,
  rwEvent e 292 false (low e+96) 8,
  rwEvent e 296 false (low e+104) 8,
  rwEvent e 300 false (low e+112) 8,
  rwEvent e 304 false (low e+120) 8,
  rwEvent e 308 false (low e+128) 8,
  rwEvent e 312 false (low e+136) 8,
  rwEvent e 316 false (low e+144) 8,
  rwEvent e 320 false (low e+152) 8,
  rwEvent e 324 false (low e+160) 8,
  quiet e 328,quiet e 332]

theorem finishOK (ha : admitted e m a) (h284 : Ready e a.preset 284 u s) (regs : Held e s)
    (saved : Saved e s.mem) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (popOK e) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  let s284 := s
  have m284 : s284.mem = s.mem := rfl
  obtain ⟨u288,s288,h288,w284,z284⟩ := restore ha h284 (by decide) (by decide) (by decide) 1 (by decide) 80
    (by cases a.preset <;> decide) (decode284 a.preset _ h284.board) 80 (by decide) (by decide) rfl (e.cpu.reg 1)
    (by rw [m284];exact saved 0 (by decide))
  have m288 : s288.mem = s.mem := z284.mem.trans m284
  obtain ⟨u292,s292,h292,w288,z288⟩ := restore ha h288 (by decide) (by decide) (by decide) 9 (by decide) 88
    (by cases a.preset <;> decide) (decode288 a.preset _ h288.board) 88 (by decide) (by decide) rfl (e.cpu.reg 9)
    (by rw [m288];exact saved 1 (by decide))
  have m292 : s292.mem = s.mem := z288.mem.trans m288
  obtain ⟨u296,s296,h296,w292,z292⟩ := restore ha h292 (by decide) (by decide) (by decide) 18 (by decide) 96
    (by cases a.preset <;> decide) (decode292 a.preset _ h292.board) 96 (by decide) (by decide) rfl (e.cpu.reg 18)
    (by rw [m292];exact saved 2 (by decide))
  have m296 : s296.mem = s.mem := z292.mem.trans m292
  obtain ⟨u300,s300,h300,w296,z296⟩ := restore ha h296 (by decide) (by decide) (by decide) 19 (by decide) 104
    (by cases a.preset <;> decide) (decode296 a.preset _ h296.board) 104 (by decide) (by decide) rfl (e.cpu.reg 19)
    (by rw [m296];exact saved 3 (by decide))
  have m300 : s300.mem = s.mem := z296.mem.trans m296
  obtain ⟨u304,s304,h304,w300,z300⟩ := restore ha h300 (by decide) (by decide) (by decide) 20 (by decide) 112
    (by cases a.preset <;> decide) (decode300 a.preset _ h300.board) 112 (by decide) (by decide) rfl (e.cpu.reg 20)
    (by rw [m300];exact saved 4 (by decide))
  have m304 : s304.mem = s.mem := z300.mem.trans m300
  obtain ⟨u308,s308,h308,w304,z304⟩ := restore ha h304 (by decide) (by decide) (by decide) 21 (by decide) 120
    (by cases a.preset <;> decide) (decode304 a.preset _ h304.board) 120 (by decide) (by decide) rfl (e.cpu.reg 21)
    (by rw [m304];exact saved 5 (by decide))
  have m308 : s308.mem = s.mem := z304.mem.trans m304
  obtain ⟨u312,s312,h312,w308,z308⟩ := restore ha h308 (by decide) (by decide) (by decide) 22 (by decide) 128
    (by cases a.preset <;> decide) (decode308 a.preset _ h308.board) 128 (by decide) (by decide) rfl (e.cpu.reg 22)
    (by rw [m308];exact saved 6 (by decide))
  have m312 : s312.mem = s.mem := z308.mem.trans m308
  obtain ⟨u316,s316,h316,w312,z312⟩ := restore ha h312 (by decide) (by decide) (by decide) 23 (by decide) 136
    (by cases a.preset <;> decide) (decode312 a.preset _ h312.board) 136 (by decide) (by decide) rfl (e.cpu.reg 23)
    (by rw [m312];exact saved 7 (by decide))
  have m316 : s316.mem = s.mem := z312.mem.trans m312
  obtain ⟨u320,s320,h320,w316,z316⟩ := restore ha h316 (by decide) (by decide) (by decide) 24 (by decide) 144
    (by cases a.preset <;> decide) (decode316 a.preset _ h316.board) 144 (by decide) (by decide) rfl (e.cpu.reg 24)
    (by rw [m316];exact saved 8 (by decide))
  have m320 : s320.mem = s.mem := z316.mem.trans m316
  obtain ⟨u324,s324,h324,w320,z320⟩ := restore ha h320 (by decide) (by decide) (by decide) 25 (by decide) 152
    (by cases a.preset <;> decide) (decode320 a.preset _ h320.board) 152 (by decide) (by decide) rfl (e.cpu.reg 25)
    (by rw [m320];exact saved 9 (by decide))
  have m324 : s324.mem = s.mem := z320.mem.trans m320
  obtain ⟨u328,s328,h328,w324,z324⟩ := restore ha h324 (by decide) (by decide) (by decide) 26 (by decide) 160
    (by cases a.preset <;> decide) (decode324 a.preset _ h324.board) 160 (by decide) (by decide) rfl (e.cpu.reg 26)
    (by rw [m324];exact saved 10 (by decide))
  have m328 : s328.mem = s.mem := z324.mem.trans m324
  obtain ⟨z,b,hb,w328,r332⟩ := writeReg h328 (by decide) (by decide) _ (by cases a.preset <;> decide)
    (decode328 a.preset _ h328.board) (lantern_store_size.retireAddi _ _ h328.agree h328.board 2 2 176) rfl
    2 (by decide) (s328.reg 2 + 176#64) rfl (by
      change s328.reg 2 + 176#64 = e.cpu.reg 2
      rw [show s328.reg 2 = addr (low e) from h328.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _)
    (ds := []) (Event.mk.injEq .. |>.mpr ⟨h328.pc,h328.sp,rfl,rfl⟩)
  have ra : s328.reg 1 = e.cpu.reg 1 := by
    rw [z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.value]
  have link := (r332.other 1 (by decide)).trans ra
  have al : (b.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.raEven
  have rt : Retired z b return32 := StateCopySize.retireEnd _ _ hb.agree hb.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have step := step32 hb.agree hb.board hb.code 332 (by decide) (by decide) hb.pc _
    (by cases a.preset <;> decide) (decode332 a.preset _ hb.board) ret
  have run : Walk e.base (shaAddress e) e.textBytes z b fin (effect b return32) [quiet e 332] := by
    have obs : quiet e 332 = observe b return32 := (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last (hb.away (by decide)) step rfl sys ag
  refine ⟨⟨fin,effect b return32⟩,(((((((((((w284.join w288).join w292).join w296).join w300).join w304).join w308).join w312).join w316).join w320).join w324).join w328).1 run,⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,
    link,r332.mem.trans m328,?_⟩
  · intro j hj
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
    change b.reg _ = _
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hb.sp
    · change b.reg 3 = e.cpu.reg 3
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.other _ (by decide),regs 3 (by decide)]
    · change b.reg 4 = e.cpu.reg 4
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.other _ (by decide),regs 4 (by decide)]
    · change b.reg 8 = e.cpu.reg 8
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.other _ (by decide),regs 8 (by decide)]
    · change b.reg 9 = e.cpu.reg 9
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.value]
    · change b.reg 18 = e.cpu.reg 18
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.value]
    · change b.reg 19 = e.cpu.reg 19
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.value]
    · change b.reg 20 = e.cpu.reg 20
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.value]
    · change b.reg 21 = e.cpu.reg 21
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.value]
    · change b.reg 22 = e.cpu.reg 22
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.value]
    · change b.reg 23 = e.cpu.reg 23
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.value]
    · change b.reg 24 = e.cpu.reg 24
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.value]
    · change b.reg 25 = e.cpu.reg 25
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.value]
    · change b.reg 26 = e.cpu.reg 26
      rw [r332.other _ (by decide),z324.value]
    · change b.reg 27 = e.cpu.reg 27
      rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.other _ (by decide),regs 27 (by decide)]
  · change b.reg 10 = s.reg 10
    rw [r332.other _ (by decide),z324.other _ (by decide),z320.other _ (by decide),z316.other _ (by decide),z312.other _ (by decide),z308.other _ (by decide),z304.other _ (by decide),z300.other _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),z284.other _ (by decide)]


end Lantern.Proofs.RISCV64.ShuffledIndex

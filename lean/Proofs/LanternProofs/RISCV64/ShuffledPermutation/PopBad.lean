import LanternProofs.RISCV64.ShuffledPermutation.Restore
import LanternProofs.RISCV64.ShuffledPermutation.Decode11
import LanternProofs.RISCV64.ShuffledPermutation.Decode12
import LanternProofs.RISCV64.ShuffledPermutation.Decode13
import LanternProofs.RISCV64.ShuffledPermutation.Decode14
import LanternProofs.RISCV64.ShuffledPermutation.Decode15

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

def popBad (e : Env) := [
  rwEvent e 468 false (low e+80) 8,
  rwEvent e 472 false (low e+88) 8,
  rwEvent e 476 false (low e+96) 8,
  rwEvent e 480 false (low e+104) 8,
  rwEvent e 484 false (low e+112) 8,
  rwEvent e 488 false (low e+120) 8,
  rwEvent e 492 false (low e+128) 8,
  rwEvent e 496 false (low e+136) 8,
  rwEvent e 500 false (low e+144) 8,
  rwEvent e 504 false (low e+152) 8,
  rwEvent e 508 false (low e+160) 8,
  quiet e 512,quiet e 516]

theorem finishBad (ha : admitted e m a) (h468 : Ready e a.preset 468 u s) (regs : Held e s)
    (saved : Saved e s.mem) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (popBad e) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  let s468 := s
  have m468 : s468.mem = s.mem := rfl
  obtain ⟨u472,s472,h472,w468,z468⟩ := restore ha h468 (by decide) (by decide) (by decide) 1 (by decide) 80
    (by cases a.preset <;> decide) (decode468 a.preset _ h468.board) 80 (by decide) (by decide) rfl (e.cpu.reg 1)
    (by rw [m468];exact saved 0 (by decide))
  have m472 : s472.mem = s.mem := z468.mem.trans m468
  obtain ⟨u476,s476,h476,w472,z472⟩ := restore ha h472 (by decide) (by decide) (by decide) 9 (by decide) 88
    (by cases a.preset <;> decide) (decode472 a.preset _ h472.board) 88 (by decide) (by decide) rfl (e.cpu.reg 9)
    (by rw [m472];exact saved 1 (by decide))
  have m476 : s476.mem = s.mem := z472.mem.trans m472
  obtain ⟨u480,s480,h480,w476,z476⟩ := restore ha h476 (by decide) (by decide) (by decide) 18 (by decide) 96
    (by cases a.preset <;> decide) (decode476 a.preset _ h476.board) 96 (by decide) (by decide) rfl (e.cpu.reg 18)
    (by rw [m476];exact saved 2 (by decide))
  have m480 : s480.mem = s.mem := z476.mem.trans m476
  obtain ⟨u484,s484,h484,w480,z480⟩ := restore ha h480 (by decide) (by decide) (by decide) 19 (by decide) 104
    (by cases a.preset <;> decide) (decode480 a.preset _ h480.board) 104 (by decide) (by decide) rfl (e.cpu.reg 19)
    (by rw [m480];exact saved 3 (by decide))
  have m484 : s484.mem = s.mem := z480.mem.trans m480
  obtain ⟨u488,s488,h488,w484,z484⟩ := restore ha h484 (by decide) (by decide) (by decide) 20 (by decide) 112
    (by cases a.preset <;> decide) (decode484 a.preset _ h484.board) 112 (by decide) (by decide) rfl (e.cpu.reg 20)
    (by rw [m484];exact saved 4 (by decide))
  have m488 : s488.mem = s.mem := z484.mem.trans m484
  obtain ⟨u492,s492,h492,w488,z488⟩ := restore ha h488 (by decide) (by decide) (by decide) 21 (by decide) 120
    (by cases a.preset <;> decide) (decode488 a.preset _ h488.board) 120 (by decide) (by decide) rfl (e.cpu.reg 21)
    (by rw [m488];exact saved 5 (by decide))
  have m492 : s492.mem = s.mem := z488.mem.trans m488
  obtain ⟨u496,s496,h496,w492,z492⟩ := restore ha h492 (by decide) (by decide) (by decide) 22 (by decide) 128
    (by cases a.preset <;> decide) (decode492 a.preset _ h492.board) 128 (by decide) (by decide) rfl (e.cpu.reg 22)
    (by rw [m492];exact saved 6 (by decide))
  have m496 : s496.mem = s.mem := z492.mem.trans m492
  obtain ⟨u500,s500,h500,w496,z496⟩ := restore ha h496 (by decide) (by decide) (by decide) 23 (by decide) 136
    (by cases a.preset <;> decide) (decode496 a.preset _ h496.board) 136 (by decide) (by decide) rfl (e.cpu.reg 23)
    (by rw [m496];exact saved 7 (by decide))
  have m500 : s500.mem = s.mem := z496.mem.trans m496
  obtain ⟨u504,s504,h504,w500,z500⟩ := restore ha h500 (by decide) (by decide) (by decide) 24 (by decide) 144
    (by cases a.preset <;> decide) (decode500 a.preset _ h500.board) 144 (by decide) (by decide) rfl (e.cpu.reg 24)
    (by rw [m500];exact saved 8 (by decide))
  have m504 : s504.mem = s.mem := z500.mem.trans m500
  obtain ⟨u508,s508,h508,w504,z504⟩ := restore ha h504 (by decide) (by decide) (by decide) 25 (by decide) 152
    (by cases a.preset <;> decide) (decode504 a.preset _ h504.board) 152 (by decide) (by decide) rfl (e.cpu.reg 25)
    (by rw [m504];exact saved 9 (by decide))
  have m508 : s508.mem = s.mem := z504.mem.trans m504
  obtain ⟨u512,s512,h512,w508,z508⟩ := restore ha h508 (by decide) (by decide) (by decide) 26 (by decide) 160
    (by cases a.preset <;> decide) (decode508 a.preset _ h508.board) 160 (by decide) (by decide) rfl (e.cpu.reg 26)
    (by rw [m508];exact saved 10 (by decide))
  have m512 : s512.mem = s.mem := z508.mem.trans m508
  obtain ⟨z,b,hb,w512,r516⟩ := writeReg h512 (by decide) (by decide) _ (by cases a.preset <;> decide)
    (decode512 a.preset _ h512.board) (lantern_store_size.retireAddi _ _ h512.agree h512.board 2 2 176) rfl
    2 (by decide) (s512.reg 2 + 176#64) rfl (by
      change s512.reg 2 + 176#64 = e.cpu.reg 2
      rw [show s512.reg 2 = addr (low e) from h512.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _)
    (ds := []) (Event.mk.injEq .. |>.mpr ⟨h512.pc,h512.sp,rfl,rfl⟩)
  have ra : s512.reg 1 = e.cpu.reg 1 := by
    rw [z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.other _ (by decide),z488.other _ (by decide),z484.other _ (by decide),z480.other _ (by decide),z476.other _ (by decide),z472.other _ (by decide),z468.value]
  have link := (r516.other 1 (by decide)).trans ra
  have al : (b.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.raEven
  have rt : Retired z b return32 := StateCopySize.retireEnd _ _ hb.agree hb.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have step := step32 hb.agree hb.board hb.code 516 (by decide) (by decide) hb.pc _
    (by cases a.preset <;> decide) (decode516 a.preset _ hb.board) ret
  have run : Walk e.base (shaAddress e) e.textBytes z b fin (effect b return32) [quiet e 516] := by
    have obs : quiet e 516 = observe b return32 := (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last (hb.away (by decide)) step rfl sys ag
  refine ⟨⟨fin,effect b return32⟩,(((((((((((w468.join w472).join w476).join w480).join w484).join w488).join w492).join w496).join w500).join w504).join w508).join w512).1 run,⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,
    link,r516.mem.trans m512,?_⟩
  · intro j hj
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
    change b.reg _ = _
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hb.sp
    · change b.reg 3 = e.cpu.reg 3
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.other _ (by decide),z488.other _ (by decide),z484.other _ (by decide),z480.other _ (by decide),z476.other _ (by decide),z472.other _ (by decide),z468.other _ (by decide),regs 3 (by decide)]
    · change b.reg 4 = e.cpu.reg 4
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.other _ (by decide),z488.other _ (by decide),z484.other _ (by decide),z480.other _ (by decide),z476.other _ (by decide),z472.other _ (by decide),z468.other _ (by decide),regs 4 (by decide)]
    · change b.reg 8 = e.cpu.reg 8
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.other _ (by decide),z488.other _ (by decide),z484.other _ (by decide),z480.other _ (by decide),z476.other _ (by decide),z472.other _ (by decide),z468.other _ (by decide),regs 8 (by decide)]
    · change b.reg 9 = e.cpu.reg 9
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.other _ (by decide),z488.other _ (by decide),z484.other _ (by decide),z480.other _ (by decide),z476.other _ (by decide),z472.value]
    · change b.reg 18 = e.cpu.reg 18
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.other _ (by decide),z488.other _ (by decide),z484.other _ (by decide),z480.other _ (by decide),z476.value]
    · change b.reg 19 = e.cpu.reg 19
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.other _ (by decide),z488.other _ (by decide),z484.other _ (by decide),z480.value]
    · change b.reg 20 = e.cpu.reg 20
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.other _ (by decide),z488.other _ (by decide),z484.value]
    · change b.reg 21 = e.cpu.reg 21
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.other _ (by decide),z488.value]
    · change b.reg 22 = e.cpu.reg 22
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.value]
    · change b.reg 23 = e.cpu.reg 23
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.value]
    · change b.reg 24 = e.cpu.reg 24
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.value]
    · change b.reg 25 = e.cpu.reg 25
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.value]
    · change b.reg 26 = e.cpu.reg 26
      rw [r516.other _ (by decide),z508.value]
    · change b.reg 27 = e.cpu.reg 27
      rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.other _ (by decide),z488.other _ (by decide),z484.other _ (by decide),z480.other _ (by decide),z476.other _ (by decide),z472.other _ (by decide),z468.other _ (by decide),regs 27 (by decide)]
  · change b.reg 10 = s.reg 10
    rw [r516.other _ (by decide),z508.other _ (by decide),z504.other _ (by decide),z500.other _ (by decide),z496.other _ (by decide),z492.other _ (by decide),z488.other _ (by decide),z484.other _ (by decide),z480.other _ (by decide),z476.other _ (by decide),z472.other _ (by decide),z468.other _ (by decide)]


end Lantern.Proofs.RISCV64.ShuffledPermutation

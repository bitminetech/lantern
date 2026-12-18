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

def popShort (e : Env) := [
  rwEvent e 524 false (low e+80) 8,
  rwEvent e 528 false (low e+88) 8,
  rwEvent e 532 false (low e+96) 8,
  rwEvent e 536 false (low e+104) 8,
  rwEvent e 540 false (low e+112) 8,
  rwEvent e 544 false (low e+120) 8,
  rwEvent e 548 false (low e+128) 8,
  rwEvent e 552 false (low e+136) 8,
  rwEvent e 556 false (low e+144) 8,
  rwEvent e 560 false (low e+152) 8,
  rwEvent e 564 false (low e+160) 8,
  quiet e 568,quiet e 572]

theorem finishShort (ha : admitted e m a) (h524 : Ready e a.preset 524 u s) (regs : Held e s)
    (saved : Saved e s.mem) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (popShort e) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  let s524 := s
  have m524 : s524.mem = s.mem := rfl
  obtain ⟨u528,s528,h528,w524,z524⟩ := restore ha h524 (by decide) (by decide) (by decide) 1 (by decide) 80
    (by cases a.preset <;> decide) (decode524 a.preset _ h524.board) 80 (by decide) (by decide) rfl (e.cpu.reg 1)
    (by rw [m524];exact saved 0 (by decide))
  have m528 : s528.mem = s.mem := z524.mem.trans m524
  obtain ⟨u532,s532,h532,w528,z528⟩ := restore ha h528 (by decide) (by decide) (by decide) 9 (by decide) 88
    (by cases a.preset <;> decide) (decode528 a.preset _ h528.board) 88 (by decide) (by decide) rfl (e.cpu.reg 9)
    (by rw [m528];exact saved 1 (by decide))
  have m532 : s532.mem = s.mem := z528.mem.trans m528
  obtain ⟨u536,s536,h536,w532,z532⟩ := restore ha h532 (by decide) (by decide) (by decide) 18 (by decide) 96
    (by cases a.preset <;> decide) (decode532 a.preset _ h532.board) 96 (by decide) (by decide) rfl (e.cpu.reg 18)
    (by rw [m532];exact saved 2 (by decide))
  have m536 : s536.mem = s.mem := z532.mem.trans m532
  obtain ⟨u540,s540,h540,w536,z536⟩ := restore ha h536 (by decide) (by decide) (by decide) 19 (by decide) 104
    (by cases a.preset <;> decide) (decode536 a.preset _ h536.board) 104 (by decide) (by decide) rfl (e.cpu.reg 19)
    (by rw [m536];exact saved 3 (by decide))
  have m540 : s540.mem = s.mem := z536.mem.trans m536
  obtain ⟨u544,s544,h544,w540,z540⟩ := restore ha h540 (by decide) (by decide) (by decide) 20 (by decide) 112
    (by cases a.preset <;> decide) (decode540 a.preset _ h540.board) 112 (by decide) (by decide) rfl (e.cpu.reg 20)
    (by rw [m540];exact saved 4 (by decide))
  have m544 : s544.mem = s.mem := z540.mem.trans m540
  obtain ⟨u548,s548,h548,w544,z544⟩ := restore ha h544 (by decide) (by decide) (by decide) 21 (by decide) 120
    (by cases a.preset <;> decide) (decode544 a.preset _ h544.board) 120 (by decide) (by decide) rfl (e.cpu.reg 21)
    (by rw [m544];exact saved 5 (by decide))
  have m548 : s548.mem = s.mem := z544.mem.trans m544
  obtain ⟨u552,s552,h552,w548,z548⟩ := restore ha h548 (by decide) (by decide) (by decide) 22 (by decide) 128
    (by cases a.preset <;> decide) (decode548 a.preset _ h548.board) 128 (by decide) (by decide) rfl (e.cpu.reg 22)
    (by rw [m548];exact saved 6 (by decide))
  have m552 : s552.mem = s.mem := z548.mem.trans m548
  obtain ⟨u556,s556,h556,w552,z552⟩ := restore ha h552 (by decide) (by decide) (by decide) 23 (by decide) 136
    (by cases a.preset <;> decide) (decode552 a.preset _ h552.board) 136 (by decide) (by decide) rfl (e.cpu.reg 23)
    (by rw [m552];exact saved 7 (by decide))
  have m556 : s556.mem = s.mem := z552.mem.trans m552
  obtain ⟨u560,s560,h560,w556,z556⟩ := restore ha h556 (by decide) (by decide) (by decide) 24 (by decide) 144
    (by cases a.preset <;> decide) (decode556 a.preset _ h556.board) 144 (by decide) (by decide) rfl (e.cpu.reg 24)
    (by rw [m556];exact saved 8 (by decide))
  have m560 : s560.mem = s.mem := z556.mem.trans m556
  obtain ⟨u564,s564,h564,w560,z560⟩ := restore ha h560 (by decide) (by decide) (by decide) 25 (by decide) 152
    (by cases a.preset <;> decide) (decode560 a.preset _ h560.board) 152 (by decide) (by decide) rfl (e.cpu.reg 25)
    (by rw [m560];exact saved 9 (by decide))
  have m564 : s564.mem = s.mem := z560.mem.trans m560
  obtain ⟨u568,s568,h568,w564,z564⟩ := restore ha h564 (by decide) (by decide) (by decide) 26 (by decide) 160
    (by cases a.preset <;> decide) (decode564 a.preset _ h564.board) 160 (by decide) (by decide) rfl (e.cpu.reg 26)
    (by rw [m564];exact saved 10 (by decide))
  have m568 : s568.mem = s.mem := z564.mem.trans m564
  obtain ⟨z,b,hb,w568,r572⟩ := writeReg h568 (by decide) (by decide) _ (by cases a.preset <;> decide)
    (decode568 a.preset _ h568.board) (lantern_store_size.retireAddi _ _ h568.agree h568.board 2 2 176) rfl
    2 (by decide) (s568.reg 2 + 176#64) rfl (by
      change s568.reg 2 + 176#64 = e.cpu.reg 2
      rw [show s568.reg 2 = addr (low e) from h568.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _)
    (ds := []) (Event.mk.injEq .. |>.mpr ⟨h568.pc,h568.sp,rfl,rfl⟩)
  have ra : s568.reg 1 = e.cpu.reg 1 := by
    rw [z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.other _ (by decide),z544.other _ (by decide),z540.other _ (by decide),z536.other _ (by decide),z532.other _ (by decide),z528.other _ (by decide),z524.value]
  have link := (r572.other 1 (by decide)).trans ra
  have al : (b.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.raEven
  have rt : Retired z b return32 := StateCopySize.retireEnd _ _ hb.agree hb.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have step := step32 hb.agree hb.board hb.code 572 (by decide) (by decide) hb.pc _
    (by cases a.preset <;> decide) (decode572 a.preset _ hb.board) ret
  have run : Walk e.base (shaAddress e) e.textBytes z b fin (effect b return32) [quiet e 572] := by
    have obs : quiet e 572 = observe b return32 := (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last (hb.away (by decide)) step rfl sys ag
  refine ⟨⟨fin,effect b return32⟩,(((((((((((w524.join w528).join w532).join w536).join w540).join w544).join w548).join w552).join w556).join w560).join w564).join w568).1 run,⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,
    link,r572.mem.trans m568,?_⟩
  · intro j hj
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
    change b.reg _ = _
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hb.sp
    · change b.reg 3 = e.cpu.reg 3
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.other _ (by decide),z544.other _ (by decide),z540.other _ (by decide),z536.other _ (by decide),z532.other _ (by decide),z528.other _ (by decide),z524.other _ (by decide),regs 3 (by decide)]
    · change b.reg 4 = e.cpu.reg 4
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.other _ (by decide),z544.other _ (by decide),z540.other _ (by decide),z536.other _ (by decide),z532.other _ (by decide),z528.other _ (by decide),z524.other _ (by decide),regs 4 (by decide)]
    · change b.reg 8 = e.cpu.reg 8
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.other _ (by decide),z544.other _ (by decide),z540.other _ (by decide),z536.other _ (by decide),z532.other _ (by decide),z528.other _ (by decide),z524.other _ (by decide),regs 8 (by decide)]
    · change b.reg 9 = e.cpu.reg 9
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.other _ (by decide),z544.other _ (by decide),z540.other _ (by decide),z536.other _ (by decide),z532.other _ (by decide),z528.value]
    · change b.reg 18 = e.cpu.reg 18
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.other _ (by decide),z544.other _ (by decide),z540.other _ (by decide),z536.other _ (by decide),z532.value]
    · change b.reg 19 = e.cpu.reg 19
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.other _ (by decide),z544.other _ (by decide),z540.other _ (by decide),z536.value]
    · change b.reg 20 = e.cpu.reg 20
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.other _ (by decide),z544.other _ (by decide),z540.value]
    · change b.reg 21 = e.cpu.reg 21
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.other _ (by decide),z544.value]
    · change b.reg 22 = e.cpu.reg 22
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.value]
    · change b.reg 23 = e.cpu.reg 23
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.value]
    · change b.reg 24 = e.cpu.reg 24
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.value]
    · change b.reg 25 = e.cpu.reg 25
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.value]
    · change b.reg 26 = e.cpu.reg 26
      rw [r572.other _ (by decide),z564.value]
    · change b.reg 27 = e.cpu.reg 27
      rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.other _ (by decide),z544.other _ (by decide),z540.other _ (by decide),z536.other _ (by decide),z532.other _ (by decide),z528.other _ (by decide),z524.other _ (by decide),regs 27 (by decide)]
  · change b.reg 10 = s.reg 10
    rw [r572.other _ (by decide),z564.other _ (by decide),z560.other _ (by decide),z556.other _ (by decide),z552.other _ (by decide),z548.other _ (by decide),z544.other _ (by decide),z540.other _ (by decide),z536.other _ (by decide),z532.other _ (by decide),z528.other _ (by decide),z524.other _ (by decide)]


end Lantern.Proofs.RISCV64.ShuffledPermutation

import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Loop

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

theorem restore (ha : admitted e m a) (h : Ready e pr i u s) (lo : 0 < i) (hi : i+4 < 308 ∧ i+4 ≠ 280 ∧ i ≠ 280)
    (even : i%2 = 0) (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (off : BitVec 12)
    (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (readAt d 2 off))
    (j : Nat) (lim : j+8 ≤ 128) (al : j%8 = 0) (offset : off.signExtend 64 = addr j)
    (x : Addr) (val : u64At s.mem (low e+j) = x.toNat) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i false (low e+j) 8] ∧
      ForkDataRoot.Put s t d x := by
  have ptr : s.reg 2 + off.signExtend 64 = addr (low e+j) := by
    rw [h.sp,atSP,ite_eq_right (by omega),offset,← BitVec.ofNat_add]
  obtain ⟨v,t,l,w,r⟩ := load8 h even hi lo d hd 2 off wide dec _
    (localFit ha lim) (by have := lowAligned ha;omega) (fun q z => by
      rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha lim z)).1) ptr
  change ForkDataRoot.Put s t d (addr (u64At s.mem (low e+j))) at r
  rw [val,addr,BitVec.ofNat_toNat] at r
  exact ⟨v,t,l,w,r⟩


def recover (e : Env) := [
  rwEvent e 232 false (low e+32) 8,
  rwEvent e 236 false (low e+40) 8,
  rwEvent e 240 false (low e+48) 8,
  rwEvent e 244 false (low e+56) 8,
  rwEvent e 248 false (low e+64) 8,
  rwEvent e 252 false (low e+72) 8,
  rwEvent e 256 false (low e+80) 8,
  rwEvent e 260 false (low e+88) 8,
  rwEvent e 264 false (low e+96) 8,
  rwEvent e 268 false (low e+104) 8,
  rwEvent e 272 false (low e+112) 8,
  quiet e 276,quiet e 280]

theorem finish (ha : admitted e m a) (h232 : Ready e a.preset 232 u s) (regs : Held e s)
    (saved : Saved e s.mem) :
    ∃ f : Final, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (recover e) ∧
      Returned e f ∧ f.cpu.reg 1 = e.cpu.reg 1 ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  let s232 := s
  have m232 : s232.mem = s.mem := rfl
  obtain ⟨u236,s236,h236,w232,z232⟩ := restore ha h232 (by decide) (by decide) (by decide) 1 (by decide) 32
    (by cases a.preset <;> decide) (decode232 a.preset _ h232.board) 32 (by decide) (by decide) rfl (e.cpu.reg 1)
    (by rw [m232];exact saved 0 (by decide))
  have m236 : s236.mem = s.mem := z232.mem.trans m232
  obtain ⟨u240,s240,h240,w236,z236⟩ := restore ha h236 (by decide) (by decide) (by decide) 9 (by decide) 40
    (by cases a.preset <;> decide) (decode236 a.preset _ h236.board) 40 (by decide) (by decide) rfl (e.cpu.reg 9)
    (by rw [m236];exact saved 1 (by decide))
  have m240 : s240.mem = s.mem := z236.mem.trans m236
  obtain ⟨u244,s244,h244,w240,z240⟩ := restore ha h240 (by decide) (by decide) (by decide) 18 (by decide) 48
    (by cases a.preset <;> decide) (decode240 a.preset _ h240.board) 48 (by decide) (by decide) rfl (e.cpu.reg 18)
    (by rw [m240];exact saved 2 (by decide))
  have m244 : s244.mem = s.mem := z240.mem.trans m240
  obtain ⟨u248,s248,h248,w244,z244⟩ := restore ha h244 (by decide) (by decide) (by decide) 19 (by decide) 56
    (by cases a.preset <;> decide) (decode244 a.preset _ h244.board) 56 (by decide) (by decide) rfl (e.cpu.reg 19)
    (by rw [m244];exact saved 3 (by decide))
  have m248 : s248.mem = s.mem := z244.mem.trans m244
  obtain ⟨u252,s252,h252,w248,z248⟩ := restore ha h248 (by decide) (by decide) (by decide) 20 (by decide) 64
    (by cases a.preset <;> decide) (decode248 a.preset _ h248.board) 64 (by decide) (by decide) rfl (e.cpu.reg 20)
    (by rw [m248];exact saved 4 (by decide))
  have m252 : s252.mem = s.mem := z248.mem.trans m248
  obtain ⟨u256,s256,h256,w252,z252⟩ := restore ha h252 (by decide) (by decide) (by decide) 21 (by decide) 72
    (by cases a.preset <;> decide) (decode252 a.preset _ h252.board) 72 (by decide) (by decide) rfl (e.cpu.reg 21)
    (by rw [m252];exact saved 5 (by decide))
  have m256 : s256.mem = s.mem := z252.mem.trans m252
  obtain ⟨u260,s260,h260,w256,z256⟩ := restore ha h256 (by decide) (by decide) (by decide) 22 (by decide) 80
    (by cases a.preset <;> decide) (decode256 a.preset _ h256.board) 80 (by decide) (by decide) rfl (e.cpu.reg 22)
    (by rw [m256];exact saved 6 (by decide))
  have m260 : s260.mem = s.mem := z256.mem.trans m256
  obtain ⟨u264,s264,h264,w260,z260⟩ := restore ha h260 (by decide) (by decide) (by decide) 23 (by decide) 88
    (by cases a.preset <;> decide) (decode260 a.preset _ h260.board) 88 (by decide) (by decide) rfl (e.cpu.reg 23)
    (by rw [m260];exact saved 7 (by decide))
  have m264 : s264.mem = s.mem := z260.mem.trans m260
  obtain ⟨u268,s268,h268,w264,z264⟩ := restore ha h264 (by decide) (by decide) (by decide) 24 (by decide) 96
    (by cases a.preset <;> decide) (decode264 a.preset _ h264.board) 96 (by decide) (by decide) rfl (e.cpu.reg 24)
    (by rw [m264];exact saved 8 (by decide))
  have m268 : s268.mem = s.mem := z264.mem.trans m264
  obtain ⟨u272,s272,h272,w268,z268⟩ := restore ha h268 (by decide) (by decide) (by decide) 25 (by decide) 104
    (by cases a.preset <;> decide) (decode268 a.preset _ h268.board) 104 (by decide) (by decide) rfl (e.cpu.reg 25)
    (by rw [m268];exact saved 9 (by decide))
  have m272 : s272.mem = s.mem := z268.mem.trans m268
  obtain ⟨u276,s276,h276,w272,z272⟩ := restore ha h272 (by decide) (by decide) (by decide) 26 (by decide) 112
    (by cases a.preset <;> decide) (decode272 a.preset _ h272.board) 112 (by decide) (by decide) rfl (e.cpu.reg 26)
    (by rw [m272];exact saved 10 (by decide))
  have m276 : s276.mem = s.mem := z272.mem.trans m272
  obtain ⟨z,b,hb,w276,r280⟩ := writeReg h276 (by decide) (by decide) _ (by cases a.preset <;> decide)
    (decode276 a.preset _ h276.board) (lantern_store_size.retireAddi _ _ h276.agree h276.board 2 2 128) rfl
    2 (by decide) (s276.reg 2 + 128#64) rfl (by
      change s276.reg 2 + 128#64 = e.cpu.reg 2
      rw [show s276.reg 2 = addr (low e) from h276.sp,← lowAddr ha,BitVec.add_assoc];exact BitVec.add_zero _)
    (ds := []) (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  have ra : s276.reg 1 = e.cpu.reg 1 := by
    rw [z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.other _ (by decide),z252.other _ (by decide),z248.other _ (by decide),z244.other _ (by decide),z240.other _ (by decide),z236.other _ (by decide),z232.value]
  have link := (r280.other 1 (by decide)).trans ra
  have al : (b.reg 1).toNat % 2 = 0 := link.symm ▸ ha.2.raEven
  have rt : Retired z b return32 := StateCopySize.retireEnd _ _ hb.agree hb.board al
  obtain ⟨fin,ret,_,ag,sys⟩ := rt
  have step := step32 hb.agree hb.board hb.code 280 (by decide) (by decide) hb.pc _
    (by cases a.preset <;> decide) (decode280 a.preset _ hb.board) ret
  have run : Walk e.base (shaAddress e) e.textBytes z b fin (effect b return32) [quiet e 280] := by
    have obs : quiet e 280 = observe b return32 := (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩).symm
    rw [obs]
    exact .last (hb.away (by decide)) step rfl sys ag
  refine ⟨⟨fin,effect b return32⟩,(((((((((((w232.join w236).join w240).join w244).join w248).join w252).join w256).join w260).join w264).join w268).join w272).join w276).1 run,⟨(lantern_store_size.evenMask _ al).trans link,?_⟩,
    link,r280.mem.trans m276,?_⟩
  · intro j hj
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
    change b.reg _ = _
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hb.sp
    · change b.reg 3 = e.cpu.reg 3
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.other _ (by decide),z252.other _ (by decide),z248.other _ (by decide),z244.other _ (by decide),z240.other _ (by decide),z236.other _ (by decide),z232.other _ (by decide),regs 3 (by decide)]
    · change b.reg 4 = e.cpu.reg 4
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.other _ (by decide),z252.other _ (by decide),z248.other _ (by decide),z244.other _ (by decide),z240.other _ (by decide),z236.other _ (by decide),z232.other _ (by decide),regs 4 (by decide)]
    · change b.reg 8 = e.cpu.reg 8
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.other _ (by decide),z252.other _ (by decide),z248.other _ (by decide),z244.other _ (by decide),z240.other _ (by decide),z236.other _ (by decide),z232.other _ (by decide),regs 8 (by decide)]
    · change b.reg 9 = e.cpu.reg 9
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.other _ (by decide),z252.other _ (by decide),z248.other _ (by decide),z244.other _ (by decide),z240.other _ (by decide),z236.value]
    · change b.reg 18 = e.cpu.reg 18
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.other _ (by decide),z252.other _ (by decide),z248.other _ (by decide),z244.other _ (by decide),z240.value]
    · change b.reg 19 = e.cpu.reg 19
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.other _ (by decide),z252.other _ (by decide),z248.other _ (by decide),z244.value]
    · change b.reg 20 = e.cpu.reg 20
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.other _ (by decide),z252.other _ (by decide),z248.value]
    · change b.reg 21 = e.cpu.reg 21
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.other _ (by decide),z252.value]
    · change b.reg 22 = e.cpu.reg 22
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.value]
    · change b.reg 23 = e.cpu.reg 23
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.value]
    · change b.reg 24 = e.cpu.reg 24
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.value]
    · change b.reg 25 = e.cpu.reg 25
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.value]
    · change b.reg 26 = e.cpu.reg 26
      rw [r280.other _ (by decide),z272.value]
    · change b.reg 27 = e.cpu.reg 27
      rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.other _ (by decide),z252.other _ (by decide),z248.other _ (by decide),z244.other _ (by decide),z240.other _ (by decide),z236.other _ (by decide),z232.other _ (by decide),regs 27 (by decide)]
  · change b.reg 10 = s.reg 10
    rw [r280.other _ (by decide),z272.other _ (by decide),z268.other _ (by decide),z264.other _ (by decide),z260.other _ (by decide),z256.other _ (by decide),z252.other _ (by decide),z248.other _ (by decide),z244.other _ (by decide),z240.other _ (by decide),z236.other _ (by decide),z232.other _ (by decide)]



end Lantern.Proofs.RISCV64.ComputeCommittee

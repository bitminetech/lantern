import LanternProofs.RISCV64.BeaconStateCopy.Tail
import LanternProofs.StateRelocationChunk
import LanternProofs.RISCV64.BeaconStateCopy.Copy

noncomputable section
namespace Lantern.Proofs.RISCV64.BeaconStateCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Part} {rs : List Part}

private theorem wrapEven {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



private theorem retireSub {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (rd rs1 rs2 : Reg) : Retired canRead m s 4 (alu rd rs1 rs2 .SUB) :=
  lantern_validator_room.retireGpr h b 4 _ rd _ (exec_RTYPE _ s (h.regs.next _) rs2 rs1 rd .SUB)

theorem blockMove (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Place m a h pos (z::rs) → pos < cap →
    (backend e m a).amount b h pos z s → ∃ c t, (backend e m a).ready c h pos z t ∧ Stable m a c ∧
    (pos + z.used ≤ a.capacity → Update m b c a z pos) ∧
    (backend e m a).segment s t (relocate .riscv64 a h pos z) := by
  intro b s h pos z rs stable pl hp hs
  obtain ⟨h0,r0,r1,r2,r3,r4,r5,mem⟩ := hs
  have hu := pl.cur.valid.usedLt he.layout
  have hc := capLt he
  obtain ⟨u120,s120,h120,p116,v116,k116,m116⟩ := loadInputSpan ha he h0 (by decide) (by decide) 14 12 0 (by decide) (tailWide (by decide) (by decide)) (decode116 _ _ h0.ready.board)
    (header he) he.layout.sizeAligned (by rw [r2];exact BitVec.add_zero _) a.capacity he.capacity
  rw [relocate]
  by_cases fit : pos ≤ a.capacity
  case neg =>
    rw [ite_eq_right fit]
    obtain ⟨u288,s288,h288,p120,k120,m120⟩ := jumpStep h120 (by decide) (by decide) (br 14 5 168 .BLTU) (tailWide (by decide) (by decide)) (decode120 _ _ h120.ready.board)
      (lantern_store_size.retireBltu _ _ h120.ready.agree h120.ready.board 14 5 (168) (by apply addrEven; change (s120.pc + addr 168).toNat%2 = 0;rw [h120.ready.pc,BitVec.add_assoc,addrPlus,pcNat h120.ready.code (by decide)];have := h120.ready.code.aligned;omega)) 288 rfl (by
        change (if decide ((s120.reg 14).toNat < (s120.reg 5).toNat) then ({s120 with pc := s120.pc + (168 : Addr)} : CPU) else cpuAdvance s120 4) = _
        simp only [decide_eq_true (show (s120.reg 14).toNat < (s120.reg 5).toNat by rw [v116,((k116 5 (by decide)).trans r4),addrNat (hc),addrNat (hp)];exact Nat.lt_of_not_ge fit),ite_true,ite_false,Bool.false_eq_true]
        rw [h120.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨b,⟨u288,s288⟩,⟨h288,((k120 10).trans ((k116 10 (by decide)).trans r0)),
          ((k120 11).trans ((k116 11 (by decide)).trans r1)),
          ((k120 12).trans ((k116 12 (by decide)).trans r2)),
          ((k120 13).trans ((k116 13 (by decide)).trans r3)),
          ((k120 5).trans ((k116 5 (by decide)).trans r4)),
          ((k120 7).trans ((k116 7 (by decide)).trans r5)),((m120.trans m116).trans mem)⟩,stable,
      fun ok => (by omega),(p116.join p120)⟩
  rw [ite_eq_left fit]
  obtain ⟨u124,s124,h124,p120,k120,m120⟩ := jumpStep h120 (by decide) (by decide) (br 14 5 168 .BLTU) (tailWide (by decide) (by decide)) (decode120 _ _ h120.ready.board)
    (lantern_store_size.retireBltu _ _ h120.ready.agree h120.ready.board 14 5 (168) (by apply addrEven; change (s120.pc + addr 168).toNat%2 = 0;rw [h120.ready.pc,BitVec.add_assoc,addrPlus,pcNat h120.ready.code (by decide)];have := h120.ready.code.aligned;omega)) 124 rfl (by
      change (if decide ((s120.reg 14).toNat < (s120.reg 5).toNat) then ({s120 with pc := s120.pc + (168 : Addr)} : CPU) else cpuAdvance s120 4) = _
      simp only [decide_eq_false (show ¬(s120.reg 14).toNat < (s120.reg 5).toNat by rw [v116,((k116 5 (by decide)).trans r4),addrNat (hc),addrNat (hp)];exact Nat.not_lt.mpr fit),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s120.pc + 4#64 = e.base + addr 124 := advanceAt h120.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨u128,s128,h128,p124,v124,k124,m124⟩ := writeReg h124 (by decide) (by decide) (alu 14 14 5 .SUB) (tailWide (by decide) (by decide)) (decode124 _ _ h124.ready.board)
    (retireSub _ _ h124.ready.agree h124.ready.board _ _ _) rfl 14 (by decide) (addr (a.capacity-pos)) (by change cpuPut (cpuAdvance s124 4) 14 (s124.reg 14 - s124.reg 5) = _; rw [((k120 14).trans v116),((k120 5).trans ((k116 5 (by decide)).trans r4)),addrMinus fit]) rfl
  have left : a.capacity-pos < cap := by omega
  by_cases ok : pos+z.used ≤ a.capacity
  case neg =>
    rw [ite_eq_right ok]
    obtain ⟨u288,s288,h288,p128,k128,m128⟩ := jumpStep h128 (by decide) (by decide) (br 14 7 160 .BLTU) (tailWide (by decide) (by decide)) (decode128 _ _ h128.ready.board)
      (lantern_store_size.retireBltu _ _ h128.ready.agree h128.ready.board 14 7 (160) (by apply addrEven; change (s128.pc + addr 160).toNat%2 = 0;rw [h128.ready.pc,BitVec.add_assoc,addrPlus,pcNat h128.ready.code (by decide)];have := h128.ready.code.aligned;omega)) 288 rfl (by
        change (if decide ((s128.reg 14).toNat < (s128.reg 7).toNat) then ({s128 with pc := s128.pc + (160 : Addr)} : CPU) else cpuAdvance s128 4) = _
        simp only [decide_eq_true (show (s128.reg 14).toNat < (s128.reg 7).toNat by rw [v124,((k124 7 (by decide)).trans ((k120 7).trans ((k116 7 (by decide)).trans r5))),addrNat (left),addrNat (hu)];exact by omega),ite_true,ite_false,Bool.false_eq_true]
        rw [h128.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨b,⟨u288,s288⟩,⟨h288,((k128 10).trans ((k124 10 (by decide)).trans ((k120 10).trans ((k116 10 (by decide)).trans r0)))),
          ((k128 11).trans ((k124 11 (by decide)).trans ((k120 11).trans ((k116 11 (by decide)).trans r1)))),
          ((k128 12).trans ((k124 12 (by decide)).trans ((k120 12).trans ((k116 12 (by decide)).trans r2)))),
          ((k128 13).trans ((k124 13 (by decide)).trans ((k120 13).trans ((k116 13 (by decide)).trans r3)))),
          ((k128 5).trans ((k124 5 (by decide)).trans ((k120 5).trans ((k116 5 (by decide)).trans r4)))),
          ((k128 7).trans ((k124 7 (by decide)).trans ((k120 7).trans ((k116 7 (by decide)).trans r5)))),((m128.trans (m124.trans (m120.trans m116))).trans mem)⟩,stable,
      fun ok => (by omega),(p116.join (p120.join (p124.join p128)))⟩
  rw [ite_eq_left ok]
  obtain ⟨u132,s132,h132,p128,k128,m128⟩ := jumpStep h128 (by decide) (by decide) (br 14 7 160 .BLTU) (tailWide (by decide) (by decide)) (decode128 _ _ h128.ready.board)
    (lantern_store_size.retireBltu _ _ h128.ready.agree h128.ready.board 14 7 (160) (by apply addrEven; change (s128.pc + addr 160).toNat%2 = 0;rw [h128.ready.pc,BitVec.add_assoc,addrPlus,pcNat h128.ready.code (by decide)];have := h128.ready.code.aligned;omega)) 132 rfl (by
      change (if decide ((s128.reg 14).toNat < (s128.reg 7).toNat) then ({s128 with pc := s128.pc + (160 : Addr)} : CPU) else cpuAdvance s128 4) = _
      simp only [decide_eq_false (show ¬(s128.reg 14).toNat < (s128.reg 7).toNat by rw [v124,((k124 7 (by decide)).trans ((k120 7).trans ((k116 7 (by decide)).trans r5))),addrNat (left),addrNat (hu)];exact by omega),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s128.pc + 4#64 = e.base + addr 132 := advanceAt h128.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨u136,s136,h136,p132,v132,k132,m132⟩ := loadInput ha he h132 (by decide) (by decide) 6 13 0 (by decide) (tailWide (by decide) (by decide)) (decode132 _ _ h132.ready.board)
    (pl.cur.firstWord he.layout) (by rw [((k128 13).trans ((k124 13 (by decide)).trans ((k120 13).trans ((k116 13 (by decide)).trans r3))))];exact BitVec.add_zero _) z.row.field pl.cur.loaded.field
  obtain ⟨u140,s140,h140,p136,v136,k136,m136⟩ := writeReg h136 (by decide) (by decide) (alu 28 12 6 .ADD) (tailWide (by decide) (by decide)) (decode136 _ _ h136.ready.board)
    (lantern_store_size.retireAdd _ _ h136.ready.agree h136.ready.board _ _ _) rfl 28 (by decide) (addr (a.size+z.row.field)) (by change cpuPut (cpuAdvance s136 4) 28 (s136.reg 12 + s136.reg 6) = _; rw [((k132 12 (by decide)).trans ((k128 12).trans ((k124 12 (by decide)).trans ((k120 12).trans ((k116 12 (by decide)).trans r2))))),v132,addrPlus]) rfl
  obtain ⟨up,sp,hp1,pw,kw,wr⟩ := storeData ha h140 (by decide) (by decide) 5 28 0 (tailWide (by decide) (by decide)) (decode140 _ _ h140.ready.board)
    (patchGrant he pl ok) (by have : a.out%8 = 0 := he.layout.sizeAligned;have := pl.field;omega)
    (by rw [v136];exact BitVec.add_zero _) pos hp ((k136 5 (by decide)).trans ((k132 5 (by decide)).trans ((k128 5).trans ((k124 5 (by decide)).trans ((k120 5).trans ((k116 5 (by decide)).trans r4))))))
  rw [(m136.trans (m132.trans (m128.trans (m124.trans (m120.trans m116))))),mem] at wr
  by_cases empty : z.used = 0
  · rw [ite_eq_left empty]
    obtain ⟨u288,s288,h288,p144,k144,m144⟩ := jumpStep hp1 (by decide) (by decide) (br 7 0 144 .BEQ) (tailWide (by decide) (by decide)) (decode144 _ _ hp1.ready.board)
      (ProduceInSlashing.retireBeq _ _ hp1.ready.agree hp1.ready.board 7 0 (144) (by decide) (hp1.ready.even (by decide) (by decide))) 288 rfl (by
        change (if decide (sp.reg 7 = sp.reg 0) then ({sp with pc := sp.pc + (144 : Addr)} : CPU) else cpuAdvance sp 4) = _
        simp only [decide_eq_true (show sp.reg 7 = sp.reg 0 by rw [show sp.reg 0 = (0 : Addr) from rfl];exact show sp.reg 7 = 0 by rw [((kw 7).trans ((k136 7 (by decide)).trans ((k132 7 (by decide)).trans ((k128 7).trans ((k124 7 (by decide)).trans ((k120 7).trans ((k116 7 (by decide)).trans r5))))))),empty];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [hp1.ready.pc,BitVec.add_assoc];rfl) rfl
    have mf : Moved sp.mem s288.mem (a.state+z.offset) (a.out+pos) z.used := by rw [empty,m144];exact Moved.empty ..
    have done := update he pl ok stable wr mf
    exact ⟨_,⟨u288,s288⟩,⟨h288,((k144 10).trans ((kw 10).trans ((k136 10 (by decide)).trans ((k132 10 (by decide)).trans ((k128 10).trans ((k124 10 (by decide)).trans ((k120 10).trans ((k116 10 (by decide)).trans r0)))))))),
          ((k144 11).trans ((kw 11).trans ((k136 11 (by decide)).trans ((k132 11 (by decide)).trans ((k128 11).trans ((k124 11 (by decide)).trans ((k120 11).trans ((k116 11 (by decide)).trans r1)))))))),
          ((k144 12).trans ((kw 12).trans ((k136 12 (by decide)).trans ((k132 12 (by decide)).trans ((k128 12).trans ((k124 12 (by decide)).trans ((k120 12).trans ((k116 12 (by decide)).trans r2)))))))),
          ((k144 13).trans ((kw 13).trans ((k136 13 (by decide)).trans ((k132 13 (by decide)).trans ((k128 13).trans ((k124 13 (by decide)).trans ((k120 13).trans ((k116 13 (by decide)).trans r3)))))))),
          ((k144 5).trans ((kw 5).trans ((k136 5 (by decide)).trans ((k132 5 (by decide)).trans ((k128 5).trans ((k124 5 (by decide)).trans ((k120 5).trans ((k116 5 (by decide)).trans r4)))))))),
          ((k144 7).trans ((kw 7).trans ((k136 7 (by decide)).trans ((k132 7 (by decide)).trans ((k128 7).trans ((k124 7 (by decide)).trans ((k120 7).trans ((k116 7 (by decide)).trans r5)))))))),rfl⟩,done.1,fun _ => done.2,(p116.join (p120.join (p124.join (p128.join (p132.join (p136.join (pw.join p144)))))))⟩
  have nz := empty
  rw [ite_eq_right nz]
  obtain ⟨u148,s148,h148,p144,k144,m144⟩ := jumpStep hp1 (by decide) (by decide) (br 7 0 144 .BEQ) (tailWide (by decide) (by decide)) (decode144 _ _ hp1.ready.board)
    (ProduceInSlashing.retireBeq _ _ hp1.ready.agree hp1.ready.board 7 0 (144) (by decide) (hp1.ready.even (by decide) (by decide))) 148 rfl (by
      change (if decide (sp.reg 7 = sp.reg 0) then ({sp with pc := sp.pc + (144 : Addr)} : CPU) else cpuAdvance sp 4) = _
      simp only [decide_eq_false (show ¬sp.reg 7 = sp.reg 0 by rw [show sp.reg 0 = (0 : Addr) from rfl];exact show sp.reg 7 ≠ 0 by rw [((kw 7).trans ((k136 7 (by decide)).trans ((k132 7 (by decide)).trans ((k128 7).trans ((k124 7 (by decide)).trans ((k120 7).trans ((k116 7 (by decide)).trans r5)))))))];exact notZero (Nat.pos_of_ne_zero nz) hu),ite_true,ite_false,Bool.false_eq_true]
      have nxt : sp.pc + 4#64 = e.base + addr 148 := advanceAt hp1.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨u152,s152,h152,p148,v148,k148,m148⟩ := writeReg h148 (by decide) (by decide) (alu 6 10 6 .ADD) (tailWide (by decide) (by decide)) (decode148 _ _ h148.ready.board)
    (lantern_store_size.retireAdd _ _ h148.ready.agree h148.ready.board _ _ _) rfl 6 (by decide) (addr (a.state+z.row.field)) (by change cpuPut (cpuAdvance s148 4) 6 (s148.reg 10 + s148.reg 6) = _; rw [((k144 10).trans ((kw 10).trans ((k136 10 (by decide)).trans ((k132 10 (by decide)).trans ((k128 10).trans ((k124 10 (by decide)).trans ((k120 10).trans ((k116 10 (by decide)).trans r0)))))))),((k144 6).trans ((kw 6).trans ((k136 6 (by decide)).trans v132))),addrPlus]) rfl
  obtain ⟨u156,s156,h156,p152,v152,k152,m152⟩ := loadInput ha he h152 (by decide) (by decide) 15 6 0 (by decide) (tailWide (by decide) (by decide)) (decode152 _ _ h152.ready.board)
    (pl.cur.offsetWord he.layout) (by rw [v148];exact BitVec.add_zero _) z.offset pl.cur.valid.offsetEq
  obtain ⟨u160,s160,h160,p156,v156,k156,m156⟩ := writeReg h156 (by decide) (by decide) (alu 15 10 15 .ADD) (tailWide (by decide) (by decide)) (decode156 _ _ h156.ready.board)
    (lantern_store_size.retireAdd _ _ h156.ready.agree h156.ready.board _ _ _) rfl 15 (by decide) (addr (a.state+z.offset)) (by change cpuPut (cpuAdvance s156 4) 15 (s156.reg 10 + s156.reg 15) = _; rw [((k152 10 (by decide)).trans ((k148 10 (by decide)).trans ((k144 10).trans ((kw 10).trans ((k136 10 (by decide)).trans ((k132 10 (by decide)).trans ((k128 10).trans ((k124 10 (by decide)).trans ((k120 10).trans ((k116 10 (by decide)).trans r0)))))))))),v152,addrPlus]) rfl
  obtain ⟨u164,s164,h164,p160,v160,k160,m160⟩ := writeReg h160 (by decide) (by decide) (alu 16 12 5 .ADD) (tailWide (by decide) (by decide)) (decode160 _ _ h160.ready.board)
    (lantern_store_size.retireAdd _ _ h160.ready.agree h160.ready.board _ _ _) rfl 16 (by decide) (addr (a.size+pos)) (by change cpuPut (cpuAdvance s160 4) 16 (s160.reg 12 + s160.reg 5) = _; rw [((k156 12 (by decide)).trans ((k152 12 (by decide)).trans ((k148 12 (by decide)).trans ((k144 12).trans ((kw 12).trans ((k136 12 (by decide)).trans ((k132 12 (by decide)).trans ((k128 12).trans ((k124 12 (by decide)).trans ((k120 12).trans ((k116 12 (by decide)).trans r2))))))))))),((k156 5 (by decide)).trans ((k152 5 (by decide)).trans ((k148 5 (by decide)).trans ((k144 5).trans ((kw 5).trans ((k136 5 (by decide)).trans ((k132 5 (by decide)).trans ((k128 5).trans ((k124 5 (by decide)).trans ((k120 5).trans ((k116 5 (by decide)).trans r4))))))))))),addrPlus]) rfl
  obtain ⟨u168,s168,h168,p164,v164,k164,m164⟩ := writeReg h164 (by decide) (by decide) (addi 17 7 0) (tailWide (by decide) (by decide)) (decode164 _ _ h164.ready.board)
    (lantern_store_size.retireAddi _ _ h164.ready.agree h164.ready.board _ _ _) rfl 17 (by decide) (addr z.used) (by
      change cpuPut (cpuAdvance s164 4) 17 (s164.reg 7 + addr 0) = _
      rw [((k160 7 (by decide)).trans ((k156 7 (by decide)).trans ((k152 7 (by decide)).trans ((k148 7 (by decide)).trans ((k144 7).trans ((kw 7).trans ((k136 7 (by decide)).trans ((k132 7 (by decide)).trans ((k128 7).trans ((k124 7 (by decide)).trans ((k120 7).trans ((k116 7 (by decide)).trans r5))))))))))))];exact congrArg (cpuPut (cpuAdvance s164 4) 17) (BitVec.add_zero _)) rfl
  obtain ⟨uf,sf,hf,pf,mf,kf⟩ := runCopy ha he (pl.transfer he ok) h168 ⟨((k164 15 (by decide)).trans ((k160 15 (by decide)).trans v156)),
        ((k164 16 (by decide)).trans v160),
        v164⟩ ((k164 7 (by decide)).trans ((k160 7 (by decide)).trans ((k156 7 (by decide)).trans ((k152 7 (by decide)).trans ((k148 7 (by decide)).trans ((k144 7).trans ((kw 7).trans ((k136 7 (by decide)).trans ((k132 7 (by decide)).trans ((k128 7).trans ((k124 7 (by decide)).trans ((k120 7).trans ((k116 7 (by decide)).trans r5))))))))))))) (hu)
  rw [ite_eq_right nz] at hf
  rw [((m164.trans (m160.trans (m156.trans (m152.trans (m148.trans m144))))))] at mf
  have done := update he pl ok stable wr mf
  exact ⟨_,⟨uf,sf⟩,⟨hf,(kf.r10.trans ((k164 10 (by decide)).trans ((k160 10 (by decide)).trans ((k156 10 (by decide)).trans ((k152 10 (by decide)).trans ((k148 10 (by decide)).trans ((k144 10).trans ((kw 10).trans ((k136 10 (by decide)).trans ((k132 10 (by decide)).trans ((k128 10).trans ((k124 10 (by decide)).trans ((k120 10).trans ((k116 10 (by decide)).trans r0)))))))))))))),
        (kf.r11.trans ((k164 11 (by decide)).trans ((k160 11 (by decide)).trans ((k156 11 (by decide)).trans ((k152 11 (by decide)).trans ((k148 11 (by decide)).trans ((k144 11).trans ((kw 11).trans ((k136 11 (by decide)).trans ((k132 11 (by decide)).trans ((k128 11).trans ((k124 11 (by decide)).trans ((k120 11).trans ((k116 11 (by decide)).trans r1)))))))))))))),
        (kf.r12.trans ((k164 12 (by decide)).trans ((k160 12 (by decide)).trans ((k156 12 (by decide)).trans ((k152 12 (by decide)).trans ((k148 12 (by decide)).trans ((k144 12).trans ((kw 12).trans ((k136 12 (by decide)).trans ((k132 12 (by decide)).trans ((k128 12).trans ((k124 12 (by decide)).trans ((k120 12).trans ((k116 12 (by decide)).trans r2)))))))))))))),
        (kf.r13.trans ((k164 13 (by decide)).trans ((k160 13 (by decide)).trans ((k156 13 (by decide)).trans ((k152 13 (by decide)).trans ((k148 13 (by decide)).trans ((k144 13).trans ((kw 13).trans ((k136 13 (by decide)).trans ((k132 13 (by decide)).trans ((k128 13).trans ((k124 13 (by decide)).trans ((k120 13).trans ((k116 13 (by decide)).trans r3)))))))))))))),
        (kf.r5.trans ((k164 5 (by decide)).trans ((k160 5 (by decide)).trans ((k156 5 (by decide)).trans ((k152 5 (by decide)).trans ((k148 5 (by decide)).trans ((k144 5).trans ((kw 5).trans ((k136 5 (by decide)).trans ((k132 5 (by decide)).trans ((k128 5).trans ((k124 5 (by decide)).trans ((k120 5).trans ((k116 5 (by decide)).trans r4)))))))))))))),
        (kf.r7.trans ((k164 7 (by decide)).trans ((k160 7 (by decide)).trans ((k156 7 (by decide)).trans ((k152 7 (by decide)).trans ((k148 7 (by decide)).trans ((k144 7).trans ((kw 7).trans ((k136 7 (by decide)).trans ((k132 7 (by decide)).trans ((k128 7).trans ((k124 7 (by decide)).trans ((k120 7).trans ((k116 7 (by decide)).trans r5)))))))))))))),rfl⟩,done.1,fun _ => done.2,(p116.join (p120.join (p124.join (p128.join (p132.join (p136.join (pw.join (p144.join (p148.join (p152.join (p156.join (p160.join (p164.join pf)))))))))))))⟩

end Lantern.Proofs.RISCV64.BeaconStateCopy

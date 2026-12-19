import LanternProofs.RISCV64.UpgradeSize.Store

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend Final where
  mem := fun s => s.cpu.mem
  segment := Prefix e
  chain := fun x y => x.join y
  start s :=
    Live e m a 0 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.mem = m
  row h pos s :=
    Live e m a 16 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.mem = m
  choose h pos s :=
    Live e m a 132 s.sail s.cpu ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 6 = addr a.field ∧
    s.cpu.mem = m
  publishAt pos s :=
    Live e m a 276 s.sail s.cpu ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.mem = m
  scan pos i n s :=
    Live e m a (if a.other = 0 then 236 else 172) s.sail s.cpu ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 29 = addr (a.item i) ∧
    s.cpu.reg 28 = addr n ∧
    (a.other ≠ 0 → s.cpu.reg 6 = addr (a.pay i)) ∧
    (a.other ≠ 0 → s.cpu.reg 16 = addr a.threshold) ∧
    s.cpu.mem = m
  advanceAt pos i n s :=
    Live e m a (if a.other = 0 then 264 else 220) s.sail s.cpu ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 29 = addr (a.item i) ∧
    s.cpu.reg 28 = addr n ∧
    (a.other ≠ 0 → s.cpu.reg 6 = addr (a.pay i)) ∧
    (a.other ≠ 0 → s.cpu.reg 16 = addr a.threshold) ∧
    s.cpu.mem = m
  amount h pos z s :=
    Live e m a 44 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 7 = addr z.used ∧
    s.cpu.mem = m
  check h pos z s :=
    Live e m a 64 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 7 = addr z.used ∧
    s.cpu.reg 28 = addr z.extra ∧
    s.cpu.mem = m
  plus h pos z s :=
    Live e m a 80 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 7 = addr (z.used+z.request) ∧
    s.cpu.mem = m
  round h pos z s :=
    Live e m a 100 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 6 = addr (z.allotted+7) ∧
    s.cpu.mem = m
  turnAt h pos s :=
    Live e m a 116 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.state ∧
    s.cpu.reg 11 = addr a.room ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.mem = m
  failed s :=
    Live e m a 288 s.sail s.cpu ∧
    s.cpu.mem = m
  done n s :=
    Live e m a (if n = 0 then 284 else 292) s.sail s.cpu ∧
    s.cpu.reg 10 = addr n

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ t, (backend e m a).row 8 a.fixed t ∧ (backend e m a).segment s t (opening a .riscv64) := by
  intro s hs
  let s0 := s.cpu
  let u0 := s.sail
  obtain ⟨h0,r0,r1,r2,mem⟩ := hs
  let d := reloc e.base a
  obtain ⟨u4,s4,h4,w0,v0,k0,m0⟩ := writeReg h0 (by decide) (by decide)
    (tablePC d.hi) (wide0 _) (decode0 _ _ h0.ready.board)
    (retireUpper _ _ h0.ready.agree h0.ready.board _) rfl 13 (by decide)
    (s0.pc + (d.hi.append (0#12)).signExtend 64) rfl rfl
  obtain ⟨u8,s8,h8,w4,v4,k4,m4⟩ := writeReg h4 (by decide) (by decide)
    (addi 13 13 d.lo) (wide4 _) (decode4 _ _ h4.ready.board)
    (lantern_store_size.retireAddi _ _ h4.ready.agree h4.ready.board 13 13 d.lo) rfl 13 (by decide)
    (addr a.table) (by
      change cpuPut (cpuAdvance s4 4) 13 (s4.reg 13 + d.lo.signExtend 64) = _
      rw [v0,show s0.pc = e.base from h0.ready.pc.trans (BitVec.add_zero _),ha.1.reach]) rfl
  obtain ⟨u12,s12,h12,w8,v8,k8,m8⟩ := loadInput ha he h8
    (by decide) (by decide) 5 13 0 (by decide) (tailWide (by decide) (by decide)) (decode8 _ _ h8.ready.board)
    (he.fixedWord) (by rw [v4];exact BitVec.add_zero _) a.fixed he.fixedEq
  obtain ⟨u16,s16,h16,w12,v12,k12,m12⟩ := writeReg h12 (by decide) (by decide)
    (addi 13 13 8) (tailWide (by decide) (by decide)) (decode12 _ _ h12.ready.board)
    (lantern_store_size.retireAddi _ _ h12.ready.agree h12.ready.board 13 13 (8)) rfl 13 (by decide) (addr (a.table+8)) (by
        change cpuPut (cpuAdvance s12 4) 13 (s12.reg 13 + addr 8) = _
        rw [((k8 13 (by decide)).trans v4),addrPlus] <;> rfl) rfl
  exact ⟨⟨u16,s16⟩,⟨h16,
    ((k12 10 (by decide)).trans ((k8 10 (by decide)).trans ((k4 10 (by decide)).trans ((k0 10 (by decide)).trans r0)))),
    ((k12 11 (by decide)).trans ((k8 11 (by decide)).trans ((k4 11 (by decide)).trans ((k0 11 (by decide)).trans r1)))),
    ((k12 12 (by decide)).trans ((k8 12 (by decide)).trans ((k4 12 (by decide)).trans ((k0 12 (by decide)).trans r2)))),
    v12,
    ((k12 5 (by decide)).trans v8),
    (((m12).trans ((m8).trans ((m4).trans m0)))).trans mem⟩,
    ((w0).join ((w4).join ((w8).join w12)))⟩

theorem blockLoad (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h (z::rs) → (backend e m a).row h pos s →
    ∃ t, (backend e m a).amount h pos z t ∧ (backend e m a).segment s t (Lantern.Reference.UpgradeSize.fetch a h .riscv64 ++ fields a h z .riscv64) := by
  intro s h pos z rs cur hs
  let s16 := s.cpu
  let u16 := s.sail
  obtain ⟨h16,r0,r1,r2,r3,r4,mem⟩ := hs
  obtain ⟨u20,s20,h20,w16,v16,k16,m16⟩ := loadInput ha he h16
    (by decide) (by decide) 6 13 0 (by decide) (tailWide (by decide) (by decide)) (decode16 _ _ h16.ready.board)
    (cur.firstWord he) (by rw [r3];exact BitVec.add_zero _) z.row.field cur.loaded.field
  have ne := notZero (Nat.pos_of_ne_zero cur.valid.nonzero) (cur.loaded.field ▸ SaturatingSub.u64At_lt m (a.table+h))
  obtain ⟨u24,s24,h24,w20,k20,m20⟩ := jumpStep h20 (by decide) (by decide)
    (br 6 0 (104) .BEQ) (tailWide (by decide) (by decide)) (decode20 _ _ h20.ready.board)
    (ProduceInSlashing.retireBeq _ _ h20.ready.agree h20.ready.board 6 0 (104) (by decide) (h20.ready.even (by decide) (by decide))) 24 rfl (by
      change (if decide (s20.reg 6 = s20.reg 0) then ({s20 with pc := s20.pc + (104 : Addr)} : CPU) else cpuAdvance s20 4) = _
      simp only [v16,show s20.reg 0 = (0 : Addr) from rfl,decide_eq_false ne,ite_true,ite_false,Bool.false_eq_true]
      have nxt : s20.pc + 4#64 = e.base + addr 24 := advanceAt h20.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨u28,s28,h28,w24,v24,k24,m24⟩ := writeReg h24 (by decide) (by decide)
    (alu 6 10 6 .ADD) (tailWide (by decide) (by decide)) (decode24 _ _ h24.ready.board)
    (lantern_store_size.retireAdd _ _ h24.ready.agree h24.ready.board 6 10 6) rfl 6 (by decide) (addr (a.state+z.row.field)) (by
        change cpuPut (cpuAdvance s24 4) 6 (s24.reg 10 + s24.reg 6) = _
        rw [((k20 10).trans ((k16 10 (by decide)).trans r0)),((k20 6).trans v16),addrPlus] <;> rfl) rfl
  obtain ⟨u32,s32,h32,w28,v28,k28,m28⟩ := loadInput ha he h28
    (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode28 _ _ h28.ready.board)
    (cur.countWord he) (by rw [v24];exact (addrPlus _ 8)) z.count cur.valid.countEq
  obtain ⟨u36,s36,h36,w32,v32,k32,m32⟩ := loadInput ha he h32
    (by decide) (by decide) 29 13 8 (by decide) (tailWide (by decide) (by decide)) (decode32 _ _ h32.ready.board)
    (cur.tableWord (i:=8) he (by decide) (by decide)) (by rw [((k28 13 (by decide)).trans ((k24 13 (by decide)).trans ((k20 13).trans ((k16 13 (by decide)).trans r3))))];exact (addrPlus _ 8)) z.row.stride cur.loaded.stride
  obtain ⟨u40,s40,h40,w36,v36,k36,m36⟩ := writeReg h36 (by decide) (by decide)
    (times) (tailWide (by decide) (by decide)) (decode36 _ _ h36.ready.board)
    (retireTimes h36.ready) rfl 16 (by decide) (addr z.used) (by
        change cpuPut (cpuAdvance s36 4) 16 (mult_to_bits_half (l := 64) .Signed .Signed (s36.reg 28) (s36.reg 29) .Low) = _
        rw [((k32 28 (by decide)).trans v28),v32,lowMul,addrMul,Part.used] <;> rfl) rfl
  obtain ⟨u44,s44,h44,w40,v40,k40,m40⟩ := writeReg h40 (by decide) (by decide)
    (addi 7 16 0) (tailWide (by decide) (by decide)) (decode40 _ _ h40.ready.board)
    (lantern_store_size.retireAddi _ _ h40.ready.agree h40.ready.board 7 16 (0)) rfl 7 (by decide) (addr z.used) (by
        change cpuPut (cpuAdvance s40 4) 7 (s40.reg 16 + addr 0) = _
        rw [v36,show addr 0 = 0#64 from rfl,BitVec.add_zero] <;> rfl) rfl
  exact ⟨⟨u44,s44⟩,⟨h44,
    ((k40 10 (by decide)).trans ((k36 10 (by decide)).trans ((k32 10 (by decide)).trans ((k28 10 (by decide)).trans ((k24 10 (by decide)).trans ((k20 10).trans ((k16 10 (by decide)).trans r0))))))),
    ((k40 11 (by decide)).trans ((k36 11 (by decide)).trans ((k32 11 (by decide)).trans ((k28 11 (by decide)).trans ((k24 11 (by decide)).trans ((k20 11).trans ((k16 11 (by decide)).trans r1))))))),
    ((k40 12 (by decide)).trans ((k36 12 (by decide)).trans ((k32 12 (by decide)).trans ((k28 12 (by decide)).trans ((k24 12 (by decide)).trans ((k20 12).trans ((k16 12 (by decide)).trans r2))))))),
    ((k40 13 (by decide)).trans ((k36 13 (by decide)).trans ((k32 13 (by decide)).trans ((k28 13 (by decide)).trans ((k24 13 (by decide)).trans ((k20 13).trans ((k16 13 (by decide)).trans r3))))))),
    ((k40 5 (by decide)).trans ((k36 5 (by decide)).trans ((k32 5 (by decide)).trans ((k28 5 (by decide)).trans ((k24 5 (by decide)).trans ((k20 5).trans ((k16 5 (by decide)).trans r4))))))),
    v40,
    (((((((m40.trans m36).trans m32).trans m28).trans m24).trans m20).trans m16)).trans mem⟩,(w16.join (w20.join (w24.join (w28.join (w32.join (w36.join w40))))))⟩

end Lantern.Proofs.RISCV64.UpgradeSize

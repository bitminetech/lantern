import LanternProofs.RISCV64.SidecarFulu.Retire
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}
open Lantern.RISCV64.lantern_get_builder_bid_limit (retireMove retireLoad retireAddi
  retireOutAddress retireBgeu retireLi retireStore)

theorem go24 (p : Ready g e m a l u s 24) :
    DoneStep g e.base l u s i24 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step16 p.pc (i := i24) (by change 26 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci24 u h.board g _ _) (retireMove u s h.board h.view 9 10) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go26 (p : Ready g e m a l u s 26) :
    DoneStep g e.base l u s i26 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step16 p.pc (i := i26) (by change 28 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci26 u h.board g _ _) (retireMove u s h.board h.view 18 11) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go28 (p : Ready g e m a l u s 28) :
    DoneStep g e.base l u s i28 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step16 p.pc (i := i28) (by change 30 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci28 u h.board g _ _) (retireMove u s h.board h.view 19 12) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go30 (p : Ready g e m a l u s 30)
    (win : RAMWindow (s.reg 19 + 0#64) 8) (al : (s.reg 19 + 0#64).toNat % 8 = 0)
    (code : Loaded g e.base l (cpuStep s i30)) :
    DoneStep g e.base l u s i30 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i30) (by change 34 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci30 u h.board g _ _) (retireStore u s h.board h.view 0 19 0 win al) code
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go34 (p : Ready g e m a l u s 34)
    (win : RAMWindow (s.reg 9 + 8#64) 8) (al : (s.reg 9 + 8#64).toNat % 8 = 0) :
    DoneStep g e.base l u s i34 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i34) (by change 38 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci34 u h.board g _ _) (retireLoad u s h.board h.view 8 9 5 win al) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go38 (p : Ready g e m a l u s 38) :
    DoneStep g e.base l u s i38 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i38) (by change 42 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci38 u h.board g _ _) (retireAddi u s h.board h.view 128 0 6) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go42 (p : Ready g e m a l u s 42) :
    DoneStep g e.base l u s i42 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i42) (by change 46 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci42 u h.board g _ _) (retireBgeu u s h.board h.view 68 5 6 (by decide) (p.even (by decide) (by decide))) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go46 (p : Ready g e m a l u s 46)
    (win : RAMWindow (s.reg 9 + 40#64) 8) (al : (s.reg 9 + 40#64).toNat % 8 = 0) :
    DoneStep g e.base l u s i46 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i46) (by change 50 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci46 u h.board g _ _) (retireLoad u s h.board h.view 40 9 5 win al) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go50 (p : Ready g e m a l u s 50) :
    DoneStep g e.base l u s i50 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i50) (by change 54 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci50 u h.board g _ _) (retireBEQ u s h.board h.view (p.even (by decide) (by decide))) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go54 (p : Ready g e m a l u s 54)
    (win : RAMWindow (s.reg 9 + 64#64) 8) (al : (s.reg 9 + 64#64).toNat % 8 = 0) :
    DoneStep g e.base l u s i54 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i54) (by change 58 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci54 u h.board g _ _) (retireLoad u s h.board h.view 64 9 6 win al) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go58 (p : Ready g e m a l u s 58) (preset : g = false) :
    DoneStep g e.base l u s i58 := by
  subst g
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i58) (by change 62 ≤ 138;decide) (by decide)
    (by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci58 u h.board _ _) (lantern_store_size.retireSrl u s h.view h.board 6 6 5) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go58m (p : Ready g e m a l u s 58) (preset : g = true) :
    DoneStep g e.base l u s i58m := by
  subst g
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i58m) (by change 62 ≤ 138;decide) (by decide)
    (by simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci58m u h.board _ _) (lantern_store_size.retireSrl u s h.view h.board 6 6 3) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go62 (p : Ready g e m a l u s 62)
    (win : RAMWindow (s.reg 2 + 0#64) 8) (al : (s.reg 2 + 0#64).toNat % 8 = 0)
    (code : Loaded g e.base l (cpuStep s i62)) :
    DoneStep g e.base l u s i62 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step16 p.pc (i := i62) (by change 64 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci62 u h.board g _ _) (retireSaveSlot u s h.board h.view 0 6 win al) code
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go64 (p : Ready g e m a l u s 64) :
    DoneStep g e.base l u s i64 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step16 p.pc (i := i64) (by change 66 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci64 u h.board g _ _) (retireMove u s h.board h.view 10 2) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go66 (p : Ready g e m a l u s 66) :
    DoneStep g e.base l u s i66 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step16 p.pc (i := i66) (by change 68 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci66 u h.board g _ _) (retireMove u s h.board h.view 11 18) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go68 (p : Ready g e m a l u s 68) :
    DoneStep g e.base l u s i68 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step16 p.pc (i := i68) (by change 70 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci68 u h.board g _ _) (retireOutAddress u s h.board h.view) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go78 (p : Ready g e m a l u s 78)
    (win : RAMWindow (s.reg 9 + 40#64) 8) (al : (s.reg 9 + 40#64).toNat % 8 = 0) :
    DoneStep g e.base l u s i78 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i78) (by change 82 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci78 u h.board g _ _) (retireLoad u s h.board h.view 40 9 5 win al) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go82 (p : Ready g e m a l u s 82)
    (win : RAMWindow (s.reg 2 + 16#64) 8) (al : (s.reg 2 + 16#64).toNat % 8 = 0) :
    DoneStep g e.base l u s i82 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step16 p.pc (i := i82) (by change 84 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci82 u h.board g _ _) (retireLoadSlot u s h.board h.view 2 6 win al) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go84 (p : Ready g e m a l u s 84) :
    DoneStep g e.base l u s i84 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i84) (by change 88 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci84 u h.board g _ _) (retireBLT u s h.board h.view (p.even (by decide) (by decide))) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go88 (p : Ready g e m a l u s 88)
    (win : RAMWindow (s.reg 9 + 24#64) 8) (al : (s.reg 9 + 24#64).toNat % 8 = 0) :
    DoneStep g e.base l u s i88 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i88) (by change 92 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci88 u h.board g _ _) (retireLoad u s h.board h.view 24 9 6 win al) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go92 (p : Ready g e m a l u s 92) :
    DoneStep g e.base l u s i92 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i92) (by change 96 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci92 u h.board g _ _) (retireNE u s h.board h.view 18 (by decide) (p.even (by decide) (by decide))) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go96 (p : Ready g e m a l u s 96)
    (win : RAMWindow (s.reg 9 + 56#64) 8) (al : (s.reg 9 + 56#64).toNat % 8 = 0) :
    DoneStep g e.base l u s i96 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i96) (by change 100 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci96 u h.board g _ _) (retireLoad u s h.board h.view 56 9 6 win al) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go100 (p : Ready g e m a l u s 100) :
    DoneStep g e.base l u s i100 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i100) (by change 104 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci100 u h.board g _ _) (retireNE u s h.board h.view 10 (by decide) (p.even (by decide) (by decide))) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go104 (p : Ready g e m a l u s 104) :
    DoneStep g e.base l u s i104 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step16 p.pc (i := i104) (by change 106 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci104 u h.board g _ _) (retireLi u s h.board h.view 1 5) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go106 (p : Ready g e m a l u s 106)
    (win : RAMWindow (s.reg 19 + 0#64) 8) (al : (s.reg 19 + 0#64).toNat % 8 = 0)
    (code : Loaded g e.base l (cpuStep s i106)) :
    DoneStep g e.base l u s i106 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step32 p.pc (i := i106) (by change 110 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci106 u h.board g _ _) (retireStore u s h.board h.view 0 19 5 win al) code
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

theorem go110 (p : Ready g e m a l u s 110) :
    DoneStep g e.base l u s i110 := by
  have h := p.act
  obtain ⟨v,run,act,sys⟩ := h.step16 p.pc (i := i110) (by change 112 ≤ 138;decide) (by decide)
    (by cases g <;> simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte])
    (deci110 u h.board g _ _) (retireLi u s h.board h.view 0 10) h.loaded
  exact ⟨v,act,Segment.one run act sys rfl rfl⟩

end Lantern.Proofs.RISCV64.SidecarFulu

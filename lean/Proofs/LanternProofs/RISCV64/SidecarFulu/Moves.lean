import LanternProofs.RISCV64.SidecarFulu.Effects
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

theorem run24 (p : Ready g e m a l u s 24) :
    ∃ v t, Ready g e m a l v t 26 ∧ Plain s t 9 ∧ t.reg 9 = s.reg 10 ∧
      Segment u s v t [tick e 24] := by
  exact p.put (go24 p) (by decide) (by decide) (by decide) 2 _ rfl _ rfl

theorem run26 (p : Ready g e m a l u s 26) :
    ∃ v t, Ready g e m a l v t 28 ∧ Plain s t 18 ∧ t.reg 18 = s.reg 11 ∧
      Segment u s v t [tick e 26] := by
  exact p.put (go26 p) (by decide) (by decide) (by decide) 2 _ rfl _ rfl

theorem run28 (p : Ready g e m a l u s 28) :
    ∃ v t, Ready g e m a l v t 30 ∧ Plain s t 19 ∧ t.reg 19 = s.reg 12 ∧
      Segment u s v t [tick e 28] := by
  exact p.put (go28 p) (by decide) (by decide) (by decide) 2 _ rfl _ rfl

theorem run64 (p : Ready g e m a l u s 64) :
    ∃ v t, Ready g e m a l v t 66 ∧ Plain s t 10 ∧ t.reg 10 = s.reg 2 ∧
      Segment u s v t [tick e 64] := by
  exact p.put (go64 p) (by decide) (by decide) (by decide) 2 _ rfl _ rfl

theorem run66 (p : Ready g e m a l u s 66) :
    ∃ v t, Ready g e m a l v t 68 ∧ Plain s t 11 ∧ t.reg 11 = s.reg 18 ∧
      Segment u s v t [tick e 66] := by
  exact p.put (go66 p) (by decide) (by decide) (by decide) 2 _ rfl _ rfl

theorem run38 (p : Ready g e m a l u s 38) :
    ∃ v t, Ready g e m a l v t 42 ∧ Plain s t 6 ∧ t.reg 6 = 128 ∧
      Segment u s v t [tick e 38] := by
  exact p.put (go38 p) (by decide) (by decide) (by decide) 4 _ rfl _ rfl

theorem run68 (p : Ready g e m a l u s 68) :
    ∃ v t, Ready g e m a l v t 70 ∧ Plain s t 12 ∧ t.reg 12 = addr (buf e+8) ∧
      Segment u s v t [tick e 68] := by
  refine p.put (go68 p) (by decide) (by decide) (by decide) 2 _ ?_ _ rfl
  change cpuPut (cpuAdvance s 2) 12 (s.reg 2#5 + addr 8) = _
  rw [p.sp,frameAddr]

theorem run104 (p : Ready g e m a l u s 104) :
    ∃ v t, Ready g e m a l v t 106 ∧ Plain s t 5 ∧ t.reg 5 = 1 ∧
      Segment u s v t [tick e 104] := by
  exact p.put (go104 p) (by decide) (by decide) (by decide) 2 _ rfl _ rfl

theorem run110 (p : Ready g e m a l u s 110) :
    ∃ v t, Ready g e m a l v t 112 ∧ Plain s t 10 ∧ t.reg 10 = 0 ∧
      Segment u s v t [tick e 110] := by
  exact p.put (go110 p) (by decide) (by decide) (by decide) 2 _ rfl _ rfl

theorem run34 (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (p : Ready g e m a l u s 34) (arg : s.reg 9 = addr a.sidecar) :
    ∃ v t, Ready g e m a l v t 38 ∧ Plain s t 5 ∧ t.reg 5 = addr (index m a) ∧
      Segment u s v t [tick e 34 [⟨false,addr (a.sidecar+8),8⟩]] := by
  obtain ⟨win,al,value⟩ := field h v he hf p arg 8 (by decide) (by decide)
  refine p.put (go34 p win al) (by decide) (by decide) (by decide) 4 _ ?_ _ ?_
  · change cpuPut (cpuAdvance s 4) 5 (read64Mem s.mem (s.reg 9 + addr 8)) = _
    rw [value];simp [index,commits,slot,cells,proofs,hf]
  · change Event.mk s.pc (s.reg 2#5) [⟨false,s.reg 9 + addr 8,8⟩] none = _
    rw [arg,frameAddr]

theorem run46 (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (p : Ready g e m a l u s 46) (arg : s.reg 9 = addr a.sidecar) :
    ∃ v t, Ready g e m a l v t 50 ∧ Plain s t 5 ∧ t.reg 5 = addr (commits m a) ∧
      Segment u s v t [tick e 46 [⟨false,addr (a.sidecar+40),8⟩]] := by
  obtain ⟨win,al,value⟩ := field h v he hf p arg 40 (by decide) (by decide)
  refine p.put (go46 p win al) (by decide) (by decide) (by decide) 4 _ ?_ _ ?_
  · change cpuPut (cpuAdvance s 4) 5 (read64Mem s.mem (s.reg 9 + addr 40)) = _
    rw [value];simp [index,commits,slot,cells,proofs,hf]
  · change Event.mk s.pc (s.reg 2#5) [⟨false,s.reg 9 + addr 40,8⟩] none = _
    rw [arg,frameAddr]

theorem run54 (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (p : Ready g e m a l u s 54) (arg : s.reg 9 = addr a.sidecar) :
    ∃ v t, Ready g e m a l v t 58 ∧ Plain s t 6 ∧ t.reg 6 = addr (slot m a) ∧
      Segment u s v t [tick e 54 [⟨false,addr (a.sidecar+64),8⟩]] := by
  obtain ⟨win,al,value⟩ := field h v he hf p arg 64 (by decide) (by decide)
  refine p.put (go54 p win al) (by decide) (by decide) (by decide) 4 _ ?_ _ ?_
  · change cpuPut (cpuAdvance s 4) 6 (read64Mem s.mem (s.reg 9 + addr 64)) = _
    rw [value];simp [index,commits,slot,cells,proofs,hf]
  · change Event.mk s.pc (s.reg 2#5) [⟨false,s.reg 9 + addr 64,8⟩] none = _
    rw [arg,frameAddr]

theorem run78 (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (p : Ready g e m a l u s 78) (arg : s.reg 9 = addr a.sidecar) :
    ∃ v t, Ready g e m a l v t 82 ∧ Plain s t 5 ∧ t.reg 5 = addr (commits m a) ∧
      Segment u s v t [tick e 78 [⟨false,addr (a.sidecar+40),8⟩]] := by
  obtain ⟨win,al,value⟩ := field h v he hf p arg 40 (by decide) (by decide)
  refine p.put (go78 p win al) (by decide) (by decide) (by decide) 4 _ ?_ _ ?_
  · change cpuPut (cpuAdvance s 4) 5 (read64Mem s.mem (s.reg 9 + addr 40)) = _
    rw [value];simp [index,commits,slot,cells,proofs,hf]
  · change Event.mk s.pc (s.reg 2#5) [⟨false,s.reg 9 + addr 40,8⟩] none = _
    rw [arg,frameAddr]

theorem run88 (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (p : Ready g e m a l u s 88) (arg : s.reg 9 = addr a.sidecar) :
    ∃ v t, Ready g e m a l v t 92 ∧ Plain s t 6 ∧ t.reg 6 = addr (cells m a) ∧
      Segment u s v t [tick e 88 [⟨false,addr (a.sidecar+24),8⟩]] := by
  obtain ⟨win,al,value⟩ := field h v he hf p arg 24 (by decide) (by decide)
  refine p.put (go88 p win al) (by decide) (by decide) (by decide) 4 _ ?_ _ ?_
  · change cpuPut (cpuAdvance s 4) 6 (read64Mem s.mem (s.reg 9 + addr 24)) = _
    rw [value];simp [index,commits,slot,cells,proofs,hf]
  · change Event.mk s.pc (s.reg 2#5) [⟨false,s.reg 9 + addr 24,8⟩] none = _
    rw [arg,frameAddr]

theorem run96 (h : Layout g e a l) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (p : Ready g e m a l u s 96) (arg : s.reg 9 = addr a.sidecar) :
    ∃ v t, Ready g e m a l v t 100 ∧ Plain s t 6 ∧ t.reg 6 = addr (proofs m a) ∧
      Segment u s v t [tick e 96 [⟨false,addr (a.sidecar+56),8⟩]] := by
  obtain ⟨win,al,value⟩ := field h v he hf p arg 56 (by decide) (by decide)
  refine p.put (go96 p win al) (by decide) (by decide) (by decide) 4 _ ?_ _ ?_
  · change cpuPut (cpuAdvance s 4) 6 (read64Mem s.mem (s.reg 9 + addr 56)) = _
    rw [value];simp [index,commits,slot,cells,proofs,hf]
  · change Event.mk s.pc (s.reg 2#5) [⟨false,s.reg 9 + addr 56,8⟩] none = _
    rw [arg,frameAddr]

theorem run58 (h : Layout g e a l) (p : Ready g e m a l u s 58)
    (val : s.reg 6 = addr (slot m a)) :
    ∃ v t, Ready g e m a l v t 62 ∧ Plain s t 6 ∧ t.reg 6 = addr (epoch m a) ∧
      Segment u s v t [tick e 58] := by
  have ep := epochShift m a
  rw [← val] at ep
  have chosen := h.chosen
  cases preset : a.preset with
  | mainnet =>
    refine p.put (go58 p (by simp [chosen,preset])) (by decide) (by decide) (by decide) 4 _ ?_ _ rfl
    rw [← ep,preset];rfl
  | minimal =>
    refine p.put (go58m p (by simp [chosen,preset])) (by decide) (by decide) (by decide) 4 _ ?_ _ rfl
    rw [← ep,preset];rfl

theorem run82 (h : Layout g e a l) (v : Valid e m a) (p : Ready g e m a l u s 82)
    (lim : HoldsU64 s.mem (buf e+16) (limit m a)) :
    ∃ w t, Ready g e m a l w t 84 ∧ Plain s t 6 ∧ t.reg 6 = addr (limit m a) ∧
      Segment u s w t [tick e 82 [⟨false,addr (buf e+16),8⟩]] := by
  have ha := frameEntry h v
  have addrEq : s.reg 2 + 16#64 = addr (buf e+16) := by change s.reg 2#5 + addr 16 = _;rw [p.sp,frameAddr]
  have win := ha.room.offset (k := 16) (size := 8) (by decide)
  rw [frameAddr] at win
  have fit := stepSlotFits (k := 16) ha.fits (by decide)
  have al : (addr (buf e+16)).toNat%8 = 0 := by
    have := ha.aligned
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega : buf e+16 < 2^64)]
    omega
  refine p.put (go82 p (addrEq ▸ win) (addrEq ▸ al)) (by decide) (by decide) (by decide) 2 _ ?_ _ ?_
  · change cpuPut (cpuAdvance s 2) 6 (read64Mem s.mem (s.reg 2 + 16#64)) = _
    rw [addrEq,read64Mem_eq_ofNat_u64At _ _ fit,lim.2]
  · change Event.mk s.pc (s.reg 2#5) [⟨false,s.reg 2 + 16#64,8⟩] none = _
    rw [addrEq]

end Lantern.Proofs.RISCV64.SidecarFulu

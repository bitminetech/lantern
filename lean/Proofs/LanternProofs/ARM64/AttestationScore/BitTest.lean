import LanternProofs.AttestationScore.Backend
import LanternProofs.ARM64.AttestationScore.Frame

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockBitTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).bitTest i n w j s →
    ∃ t, (if present m a i = 0 then (backend e m a).setEmpty i n w j t else (backend e m a).fullTest i n w j t) ∧ (backend e m a).segment s t (ticksBitTest a i .arm64) := by
  intro s i n w j hi hj hs
  let s152 := s
  obtain ⟨h152,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  have bits : addr (u64At m (member a i+24)) &&& addr 8 = addr (present m a i) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨s156,h156,p152,v152,k152,m152⟩ := readAt ha he h152 (by decide) 5 3 24 (by decide) rfl
    (he.memberWord (k:=24) (by omega) (by simp)) (by rw [arg2];exact addrPlus _ 24) (u64At m (member a i+24)) (rfl)
  obtain ⟨s160,h160,p156,v156,k156,m156⟩ := register ha h156 (by decide) (show (ops e a)[39]! = .logicalImm .W64 .AND (r 5) (r 5) 0x8 from rfl) rfl rfl
    5 (by decide) (addr (present m a i)) (by rw [← bits,← v152];simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  have lt : present m a i < cap := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  by_cases ok : present m a i = 0
  · simp only [ite_eq_left ok]
    let s184 := s160.setPC (s160.pc+(24))
    have h184 : Ready e m a 46 s184 := h160.hop (24) (j:=46) rfl
    have p160 := one (t:=s184) ha h160 (by decide) (show (ops e a)[40]! = .cbz .W64 false (r 5) (24) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [v156,ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
    have k160 : ∀ d, get s184 d = get s160 d := fun d => getPc s160 d _
    have m160 : s184.mem = s160.mem := memPC s160 _
    exact ⟨s184,⟨h184,
        ((k160 1).trans ((k156 1 (by decide) (by decide)).trans ((k152 1 (by decide) (by decide)).trans arg0))),
        ((k160 2).trans ((k156 2 (by decide) (by decide)).trans ((k152 2 (by decide) (by decide)).trans arg1))),
        ((k160 3).trans ((k156 3 (by decide) (by decide)).trans ((k152 3 (by decide) (by decide)).trans arg2))),
        ((k160 8).trans ((k156 8 (by decide) (by decide)).trans ((k152 8 (by decide) (by decide)).trans arg3))),
        ((k160 9).trans ((k156 9 (by decide) (by decide)).trans ((k152 9 (by decide) (by decide)).trans arg4))),
        ((k160 10).trans ((k156 10 (by decide) (by decide)).trans ((k152 10 (by decide) (by decide)).trans arg5))),
        ((k160 11).trans ((k156 11 (by decide) (by decide)).trans ((k152 11 (by decide) (by decide)).trans arg6))),
        ((k160 12).trans ((k156 12 (by decide) (by decide)).trans ((k152 12 (by decide) (by decide)).trans arg7))),
        ((k160 13).trans ((k156 13 (by decide) (by decide)).trans ((k152 13 (by decide) (by decide)).trans arg8))),
        ((k160 4).trans ((k156 4 (by decide) (by decide)).trans ((k152 4 (by decide) (by decide)).trans arg9))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m160.trans (m156.trans m152))).trans mem⟩,
      (p152.join (p156.join p160))⟩
  · simp only [ite_eq_right ok]
    let s164 := s160.advancePC
    have h164 : Ready e m a 41 s164 := h160.inc
    have p160 := one (t:=s164) ha h160 (by decide) (show (ops e a)[40]! = .cbz .W64 false (r 5) (24) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [v156];exact notZero (Nat.pos_of_ne_zero ok) lt)]) .none (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
    have k160 : ∀ d, get s164 d = get s160 d := fun d => getPc s160 d _
    have m160 : s164.mem = s160.mem := memPC s160 _
    exact ⟨s164,⟨h164,
        ((k160 1).trans ((k156 1 (by decide) (by decide)).trans ((k152 1 (by decide) (by decide)).trans arg0))),
        ((k160 2).trans ((k156 2 (by decide) (by decide)).trans ((k152 2 (by decide) (by decide)).trans arg1))),
        ((k160 3).trans ((k156 3 (by decide) (by decide)).trans ((k152 3 (by decide) (by decide)).trans arg2))),
        ((k160 8).trans ((k156 8 (by decide) (by decide)).trans ((k152 8 (by decide) (by decide)).trans arg3))),
        ((k160 9).trans ((k156 9 (by decide) (by decide)).trans ((k152 9 (by decide) (by decide)).trans arg4))),
        ((k160 10).trans ((k156 10 (by decide) (by decide)).trans ((k152 10 (by decide) (by decide)).trans arg5))),
        ((k160 11).trans ((k156 11 (by decide) (by decide)).trans ((k152 11 (by decide) (by decide)).trans arg6))),
        ((k160 12).trans ((k156 12 (by decide) (by decide)).trans ((k152 12 (by decide) (by decide)).trans arg7))),
        ((k160 13).trans ((k156 13 (by decide) (by decide)).trans ((k152 13 (by decide) (by decide)).trans arg8))),
        ((k160 4).trans ((k156 4 (by decide) (by decide)).trans ((k152 4 (by decide) (by decide)).trans arg9))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m160.trans (m156.trans m152))).trans mem⟩,
      (p152.join (p156.join p160))⟩

end Lantern.ARM64.AttestationScore

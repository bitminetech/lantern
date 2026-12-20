import LanternProofs.BlockRoom.Backend
import LanternProofs.ARM64.BlockRoom.Frame

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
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

theorem blockAttStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .phase0 → (backend e m a).attStart s →
    ∃ t, (backend e m a).oldTest (a.state+a.first 24) a.prior.length (a.space 24) t ∧ (backend e m a).segment s t (ticksAttStart a .arm64) := by
  intro s hp hs
  let s776 := s
  obtain ⟨h776,arg0,arg1,arg2,mem⟩ := hs
  have vr := he.registry (phaseLegacy a hp)
  have vn := vr.prior hp
  obtain ⟨s780,h780,p776,v776,k776,m776⟩ := readAt ha he h776 (by decide) 3 1 248 (by decide) rfl
    (he.bodyWord (p:=a.body+248) (by omega) (by have := he.bodyHeader;omega) (by have := he.bodyAligned;omega)) (by rw [arg1];exact addrPlus _ 248) (a.growth.attestations) (vr.attestations hp)
  obtain ⟨s784,h784,p780,v780,k780,m780⟩ := register ha h780 (by decide) (show (ops e a)[195]! = movZ 4 0x1a8 from rfl) rfl rfl
    4 (by decide) (addr 424) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h780.pc,h780.sp,rfl,rfl⟩)
  obtain ⟨s788,h788,p784,v784,k784,m784⟩ := register ha h784 (by decide) (show (ops e a)[196]! = .dataProc3 .W64 .MADD (r 3) (r 3) (r 4) .xzr from rfl) rfl rfl
    3 (by decide) (addr (a.attBytes)) (by rw [product,((k780 3 (by decide) (by decide)).trans v776),v780,addrMul,← attStride] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h784.pc,h784.sp,rfl,rfl⟩)
  obtain ⟨s792,h792,p788,v788,k788,m788⟩ := readAt ha he h788 (by decide) 4 5 24 (by decide) rfl
    (he.tableWord 24 (by decide) (by decide)) (by rw [((k784 5 (by decide) (by decide)).trans ((k780 5 (by decide) (by decide)).trans ((k776 5 (by decide) (by decide)).trans arg2)))];exact addrPlus _ 24) (a.field 24) (he.layout 24 (by decide) (by decide))
  obtain ⟨s796,h796,p792,v792,k792,m792⟩ := register ha h792 (by decide) (show (ops e a)[198]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 24)) (by rw [addRegStep,v788,((k788 0 (by decide) (by decide)).trans ((k784 0 (by decide) (by decide)).trans ((k780 0 (by decide) (by decide)).trans ((k776 0 (by decide) (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h792.pc,h792.sp,rfl,rfl⟩)
  obtain ⟨s800,h800,p796,v796,k796,m796⟩ := readAt ha he h796 (by decide) 6 5 32 (by decide) rfl
    (he.tableWord 32 (by decide) (by decide)) (by rw [((k792 5 (by decide) (by decide)).trans ((k788 5 (by decide) (by decide)).trans ((k784 5 (by decide) (by decide)).trans ((k780 5 (by decide) (by decide)).trans ((k776 5 (by decide) (by decide)).trans arg2)))))];exact addrPlus _ 32) (a.field 32) (he.layout 32 (by decide) (by decide))
  obtain ⟨s804,h804,p800,v800,k800,m800⟩ := register ha h800 (by decide) (show (ops e a)[200]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 32)) (by rw [addRegStep,v796,((k796 0 (by decide) (by decide)).trans ((k792 0 (by decide) (by decide)).trans ((k788 0 (by decide) (by decide)).trans ((k784 0 (by decide) (by decide)).trans ((k780 0 (by decide) (by decide)).trans ((k776 0 (by decide) (by decide)).trans arg0)))))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h800.pc,h800.sp,rfl,rfl⟩)
  obtain ⟨s808,h808,p804,v804,k804,m804⟩ := readAt ha he h804 (by decide) 6 6 0 (by decide) rfl
    ((vr.current hp).start.word he) (by rw [v800];exact BitVec.add_zero _) (a.first 32) ((vr.current hp).start.value)
  obtain ⟨s812,h812,p808,v808,k808,m808⟩ := readAt ha he h808 (by decide) 7 4 0 (by decide) rfl
    (vn.start.word he) (by rw [((k804 4 (by decide) (by decide)).trans ((k800 4 (by decide) (by decide)).trans ((k796 4 (by decide) (by decide)).trans v792)))];exact BitVec.add_zero _) (a.first 24) (vn.start.value)
  obtain ⟨s816,h816,p812,v812,k812,m812⟩ := register ha h812 (by decide) (show (ops e a)[203]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 24)) (by rw [subRegStep,((k808 6 (by decide) (by decide)).trans v804),v808,addrMinus (Nat.le_trans (Nat.le_add_right _ _) vn.live)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h812.pc,h812.sp,rfl,rfl⟩)
  obtain ⟨s820,h820,p816,v816,k816,m816⟩ := readAt ha he h816 (by decide) 8 4 8 (by decide) rfl
    (vn.word he) (by rw [((k812 4 (by decide) (by decide)).trans ((k808 4 (by decide) (by decide)).trans ((k804 4 (by decide) (by decide)).trans ((k800 4 (by decide) (by decide)).trans ((k796 4 (by decide) (by decide)).trans v792)))))];exact addrPlus _ 8) (a.prior.length) (vn.count)
  obtain ⟨s824,h824,p820,v820,k820,m820⟩ := register ha h820 (by decide) (show (ops e a)[205]! = regOp .ADD (r 7) (r 7) (r 0) from rfl) rfl rfl
    7 (by decide) (addr (a.state+a.first 24)) (by rw [addRegStep,((k816 7 (by decide) (by decide)).trans ((k812 7 (by decide) (by decide)).trans v808)),((k816 0 (by decide) (by decide)).trans ((k812 0 (by decide) (by decide)).trans ((k808 0 (by decide) (by decide)).trans ((k804 0 (by decide) (by decide)).trans ((k800 0 (by decide) (by decide)).trans ((k796 0 (by decide) (by decide)).trans ((k792 0 (by decide) (by decide)).trans ((k788 0 (by decide) (by decide)).trans ((k784 0 (by decide) (by decide)).trans ((k780 0 (by decide) (by decide)).trans ((k776 0 (by decide) (by decide)).trans arg0))))))))))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h820.pc,h820.sp,rfl,rfl⟩)
  exact ⟨s824,⟨h824,
      ((k820 0 (by decide) (by decide)).trans ((k816 0 (by decide) (by decide)).trans ((k812 0 (by decide) (by decide)).trans ((k808 0 (by decide) (by decide)).trans ((k804 0 (by decide) (by decide)).trans ((k800 0 (by decide) (by decide)).trans ((k796 0 (by decide) (by decide)).trans ((k792 0 (by decide) (by decide)).trans ((k788 0 (by decide) (by decide)).trans ((k784 0 (by decide) (by decide)).trans ((k780 0 (by decide) (by decide)).trans ((k776 0 (by decide) (by decide)).trans arg0)))))))))))),
      ((k820 5 (by decide) (by decide)).trans ((k816 5 (by decide) (by decide)).trans ((k812 5 (by decide) (by decide)).trans ((k808 5 (by decide) (by decide)).trans ((k804 5 (by decide) (by decide)).trans ((k800 5 (by decide) (by decide)).trans ((k796 5 (by decide) (by decide)).trans ((k792 5 (by decide) (by decide)).trans ((k788 5 (by decide) (by decide)).trans ((k784 5 (by decide) (by decide)).trans ((k780 5 (by decide) (by decide)).trans ((k776 5 (by decide) (by decide)).trans arg2)))))))))))),
      ((k820 3 (by decide) (by decide)).trans ((k816 3 (by decide) (by decide)).trans ((k812 3 (by decide) (by decide)).trans ((k808 3 (by decide) (by decide)).trans ((k804 3 (by decide) (by decide)).trans ((k800 3 (by decide) (by decide)).trans ((k796 3 (by decide) (by decide)).trans ((k792 3 (by decide) (by decide)).trans ((k788 3 (by decide) (by decide)).trans v784))))))))),
      v820,
      ((k820 8 (by decide) (by decide)).trans v816),
      ((k820 6 (by decide) (by decide)).trans ((k816 6 (by decide) (by decide)).trans v812)),
      (congrArg (fun b : Arm64.Memory => b.read8) (m820.trans (m816.trans (m812.trans (m808.trans (m804.trans (m800.trans (m796.trans (m792.trans (m788.trans (m784.trans (m780.trans m776)))))))))))).trans mem⟩,
    (p776.join (p780.join (p784.join (p788.join (p792.join (p796.join (p800.join (p804.join (p808.join (p812.join (p816.join p820)))))))))))⟩

end Lantern.ARM64.BlockRoom

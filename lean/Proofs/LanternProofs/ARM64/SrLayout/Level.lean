import LanternProofs.ARM64.SrLayout.Prepare

namespace Lantern.ARM64.SrLayout

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SrLayout
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Row} {rs : List Row}

theorem hopMem (s : State) (delta : BitVec 64) : (s.setPC (s.pc+delta)).mem = s.mem := rfl

theorem blockLast (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs n x y}, Cursor m a h pos (z::rs) →
    Acc (z.cap a.count) n x y → n ≤ 1 → (backend e m a).level h pos z n x y s →
    ∃ t, (backend e m a).total h pos z t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (levelSum .arm64) := by
  intro s h pos z rs n x y cur acc hn hs
  let s84 := s
  obtain ⟨h84,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩ := hs
  have bound := Nat.le_trans acc.small (cur.good.cap a.count)
  obtain ⟨s88,h88,w84,v84,k84,m84⟩ := register ha h84 (by decide) (show instrs[21]! = sumReg 10 10 9 from rfl) rfl rfl
    10 (by decide) (addr (x+n)) (by change e.prog.evalInst (regOp .ADD (r 10) (r 10) (r 9)) _ = _; rw [addRegStep,r10,r9,addrPlus])
    .none (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  obtain ⟨s92,h92,w88,v88,k88,m88⟩ := register ha h88 (by decide) (show instrs[22]! = immOp .ADD 12 9 63 from rfl) rfl rfl
    12 (by decide) (addr (n+63)) (by rw [addImm,((k84 9 (by decide) (by decide)).trans r9)]; exact congrArg (fun x => (put s88 12 x).advancePC) (addrPlus _ 63))
    .none (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  obtain ⟨s96,h96,w92,v92,k92,m92⟩ := register ha h92 (by decide) (show instrs[23]! = shr 12 12 6 from rfl) rfl rfl
    12 (by decide) (addr ((n+63)/64)) (by have hh : e.prog.evalInst (shr 12 12 6) s92 = (put s92 12 (get s92 12 >>> 6)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lsrStep e.prog s92 12 12 6 (by decide); rw [hh,v88,rightShift _ 6 (by omega)] <;> rfl)
    .none (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  obtain ⟨s100,h100,w96,v96,k96,m96⟩ := register ha h96 (by decide) (show instrs[24]! = sumReg 11 11 12 from rfl) rfl rfl
    11 (by decide) (addr (y+(n+63)/64)) (by change e.prog.evalInst (regOp .ADD (r 11) (r 11) (r 12)) _ = _; rw [addRegStep,((k92 11 (by decide) (by decide)).trans ((k88 11 (by decide) (by decide)).trans ((k84 11 (by decide) (by decide)).trans r11))),v92,addrPlus])
    .none (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  let s104 := flags s100 (addr n) 1
  have h104 : Ready e m a 26 s104 := h100.flags (addr n) 1
  have w100 := one (t:=s104) ha h100 (by decide) (show instrs[25]! = .addSubImm .W64 .SUBS .xzr (r 9) 1 false from rfl) rfl rfl
    (by rw [checkOne,((k96 9 (by decide) (by decide)).trans ((k92 9 (by decide) (by decide)).trans ((k88 9 (by decide) (by decide)).trans ((k84 9 (by decide) (by decide)).trans r9))))]) .none (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  have m100 : s104.mem = s100.mem := rfl
  have k100 (b : Nat) : get s104 b = get s100 b := rfl
  let s120 := s104.setPC (s104.pc+16)
  have h120 : Ready e m a 30 s120 := h104.hop 16 (j:=30) rfl
  have w104 := one (t:=s120) ha h104 (by decide) (show instrs[26]! = .bCond .LS 16 from rfl) rfl rfl
    (by rw [show s104 = flags s100 (addr n) 1 from rfl,lsStep,addrNat (by omega),show (1 : BitVec 64).toNat = 1 from rfl,ite_eq_left hn]) .none (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have m104 : s120.mem = s104.mem := hopMem _ _
  have k104 (b : Nat) : get s120 b = get s104 b := getPc _ _ _
  exact ⟨s120,⟨h120,
    ((k104 0).trans ((k100 0).trans ((k96 0 (by decide) (by decide)).trans ((k92 0 (by decide) (by decide)).trans ((k88 0 (by decide) (by decide)).trans ((k84 0 (by decide) (by decide)).trans r0)))))),
    ((k104 1).trans ((k100 1).trans ((k96 1 (by decide) (by decide)).trans ((k92 1 (by decide) (by decide)).trans ((k88 1 (by decide) (by decide)).trans ((k84 1 (by decide) (by decide)).trans r1)))))),
    ((k104 2).trans ((k100 2).trans ((k96 2 (by decide) (by decide)).trans ((k92 2 (by decide) (by decide)).trans ((k88 2 (by decide) (by decide)).trans ((k84 2 (by decide) (by decide)).trans r2)))))),
    ((k104 3).trans ((k100 3).trans ((k96 3 (by decide) (by decide)).trans ((k92 3 (by decide) (by decide)).trans ((k88 3 (by decide) (by decide)).trans ((k84 3 (by decide) (by decide)).trans r3)))))),
    ((k104 4).trans ((k100 4).trans ((k96 4 (by decide) (by decide)).trans ((k92 4 (by decide) (by decide)).trans ((k88 4 (by decide) (by decide)).trans ((k84 4 (by decide) (by decide)).trans r4)))))),
    ((k104 5).trans ((k100 5).trans ((k96 5 (by decide) (by decide)).trans ((k92 5 (by decide) (by decide)).trans ((k88 5 (by decide) (by decide)).trans ((k84 5 (by decide) (by decide)).trans r5)))))),
    ((k104 6).trans ((k100 6).trans ((k96 6 (by decide) (by decide)).trans ((k92 6 (by decide) (by decide)).trans ((k88 6 (by decide) (by decide)).trans ((k84 6 (by decide) (by decide)).trans r6)))))),
    ((k104 7).trans ((k100 7).trans ((k96 7 (by decide) (by decide)).trans ((k92 7 (by decide) (by decide)).trans ((k88 7 (by decide) (by decide)).trans ((k84 7 (by decide) (by decide)).trans r7)))))),
    ((k104 8).trans ((k100 8).trans ((k96 8 (by decide) (by decide)).trans ((k92 8 (by decide) (by decide)).trans ((k88 8 (by decide) (by decide)).trans ((k84 8 (by decide) (by decide)).trans r8)))))),
    (((k104 10).trans ((k100 10).trans ((k96 10 (by decide) (by decide)).trans ((k92 10 (by decide) (by decide)).trans ((k88 10 (by decide) (by decide)).trans v84)))))).trans (congrArg addr (acc.last hn).1),
    (((k104 11).trans ((k100 11).trans v96))).trans (congrArg addr (acc.last hn).2)⟩,
    congrArg (fun b : Arm64.Memory => b.read8) ((m104).trans ((m100).trans ((m96).trans ((m92).trans ((m88).trans m84))))),
    ((w84).join ((w88).join ((w92).join ((w96).join ((w100).join w104)))))⟩

theorem blockMore (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs n x y}, Cursor m a h pos (z::rs) →
    Acc (z.cap a.count) n x y → ¬n ≤ 1 → (backend e m a).level h pos z n x y s →
    ∃ t, (backend e m a).level h pos z ((n+1)/2) (x+n) (y+(n+63)/64) t ∧ (backend e m a).mem t = (backend e m a).mem s ∧
      (backend e m a).segment s t (levelSum .arm64 ++ halve .arm64) := by
  intro s h pos z rs n x y cur acc hn hs
  let s84 := s
  obtain ⟨h84,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩ := hs
  have bound := Nat.le_trans acc.small (cur.good.cap a.count)
  obtain ⟨s88,h88,w84,v84,k84,m84⟩ := register ha h84 (by decide) (show instrs[21]! = sumReg 10 10 9 from rfl) rfl rfl
    10 (by decide) (addr (x+n)) (by change e.prog.evalInst (regOp .ADD (r 10) (r 10) (r 9)) _ = _; rw [addRegStep,r10,r9,addrPlus])
    .none (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  obtain ⟨s92,h92,w88,v88,k88,m88⟩ := register ha h88 (by decide) (show instrs[22]! = immOp .ADD 12 9 63 from rfl) rfl rfl
    12 (by decide) (addr (n+63)) (by rw [addImm,((k84 9 (by decide) (by decide)).trans r9)]; exact congrArg (fun x => (put s88 12 x).advancePC) (addrPlus _ 63))
    .none (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  obtain ⟨s96,h96,w92,v92,k92,m92⟩ := register ha h92 (by decide) (show instrs[23]! = shr 12 12 6 from rfl) rfl rfl
    12 (by decide) (addr ((n+63)/64)) (by have hh : e.prog.evalInst (shr 12 12 6) s92 = (put s92 12 (get s92 12 >>> 6)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lsrStep e.prog s92 12 12 6 (by decide); rw [hh,v88,rightShift _ 6 (by omega)] <;> rfl)
    .none (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  obtain ⟨s100,h100,w96,v96,k96,m96⟩ := register ha h96 (by decide) (show instrs[24]! = sumReg 11 11 12 from rfl) rfl rfl
    11 (by decide) (addr (y+(n+63)/64)) (by change e.prog.evalInst (regOp .ADD (r 11) (r 11) (r 12)) _ = _; rw [addRegStep,((k92 11 (by decide) (by decide)).trans ((k88 11 (by decide) (by decide)).trans ((k84 11 (by decide) (by decide)).trans r11))),v92,addrPlus])
    .none (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  let s104 := flags s100 (addr n) 1
  have h104 : Ready e m a 26 s104 := h100.flags (addr n) 1
  have w100 := one (t:=s104) ha h100 (by decide) (show instrs[25]! = .addSubImm .W64 .SUBS .xzr (r 9) 1 false from rfl) rfl rfl
    (by rw [checkOne,((k96 9 (by decide) (by decide)).trans ((k92 9 (by decide) (by decide)).trans ((k88 9 (by decide) (by decide)).trans ((k84 9 (by decide) (by decide)).trans r9))))]) .none (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  have m100 : s104.mem = s100.mem := rfl
  have k100 (b : Nat) : get s104 b = get s100 b := rfl
  let s108 := s104.advancePC
  have h108 : Ready e m a 27 s108 := h104.inc
  have w104 := one (t:=s108) ha h104 (by decide) (show instrs[26]! = .bCond .LS 16 from rfl) rfl rfl
    (by rw [show s104 = flags s100 (addr n) 1 from rfl,lsStep,addrNat (by omega),show (1 : BitVec 64).toNat = 1 from rfl,ite_eq_right hn]) .none (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have m104 : s108.mem = s104.mem := rfl
  have k104 (b : Nat) : get s108 b = get s104 b := rfl
  obtain ⟨s112,h112,w108,v108,k108,m108⟩ := register ha h108 (by decide) (show instrs[27]! = immOp .ADD 9 9 1 from rfl) rfl rfl
    9 (by decide) (addr (n+1)) (by rw [addImm,((k104 9).trans ((k100 9).trans ((k96 9 (by decide) (by decide)).trans ((k92 9 (by decide) (by decide)).trans ((k88 9 (by decide) (by decide)).trans ((k84 9 (by decide) (by decide)).trans r9))))))]; exact congrArg (fun x => (put s108 9 x).advancePC) (addrPlus _ 1))
    .none (Event.mk.injEq .. |>.mpr ⟨h108.pc,h108.sp,rfl,rfl⟩)
  obtain ⟨s116,h116,w112,v112,k112,m112⟩ := register ha h112 (by decide) (show instrs[28]! = shr 9 9 1 from rfl) rfl rfl
    9 (by decide) (addr ((n+1)/2)) (by have hh : e.prog.evalInst (shr 9 9 1) s112 = (put s112 9 (get s112 9 >>> 1)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lsrStep e.prog s112 9 9 1 (by decide); rw [hh,v108,rightShift _ 1 (by omega)] <;> rfl)
    .none (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
  let s84 := s116.setPC (s116.pc+(-32))
  have h84 : Ready e m a 21 s84 := h116.hop (-32) (j:=21) rfl
  have w116 := one (t:=s84) ha h116 (by decide) (show instrs[29]! = .b (-32) from rfl) rfl rfl
    (by rfl) .none (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  have m116 : s84.mem = s116.mem := hopMem _ _
  have k116 (b : Nat) : get s84 b = get s116 b := getPc _ _ _
  exact ⟨s84,⟨h84,
    ((k116 0).trans ((k112 0 (by decide) (by decide)).trans ((k108 0 (by decide) (by decide)).trans ((k104 0).trans ((k100 0).trans ((k96 0 (by decide) (by decide)).trans ((k92 0 (by decide) (by decide)).trans ((k88 0 (by decide) (by decide)).trans ((k84 0 (by decide) (by decide)).trans r0))))))))),
    ((k116 1).trans ((k112 1 (by decide) (by decide)).trans ((k108 1 (by decide) (by decide)).trans ((k104 1).trans ((k100 1).trans ((k96 1 (by decide) (by decide)).trans ((k92 1 (by decide) (by decide)).trans ((k88 1 (by decide) (by decide)).trans ((k84 1 (by decide) (by decide)).trans r1))))))))),
    ((k116 2).trans ((k112 2 (by decide) (by decide)).trans ((k108 2 (by decide) (by decide)).trans ((k104 2).trans ((k100 2).trans ((k96 2 (by decide) (by decide)).trans ((k92 2 (by decide) (by decide)).trans ((k88 2 (by decide) (by decide)).trans ((k84 2 (by decide) (by decide)).trans r2))))))))),
    ((k116 3).trans ((k112 3 (by decide) (by decide)).trans ((k108 3 (by decide) (by decide)).trans ((k104 3).trans ((k100 3).trans ((k96 3 (by decide) (by decide)).trans ((k92 3 (by decide) (by decide)).trans ((k88 3 (by decide) (by decide)).trans ((k84 3 (by decide) (by decide)).trans r3))))))))),
    ((k116 4).trans ((k112 4 (by decide) (by decide)).trans ((k108 4 (by decide) (by decide)).trans ((k104 4).trans ((k100 4).trans ((k96 4 (by decide) (by decide)).trans ((k92 4 (by decide) (by decide)).trans ((k88 4 (by decide) (by decide)).trans ((k84 4 (by decide) (by decide)).trans r4))))))))),
    ((k116 5).trans ((k112 5 (by decide) (by decide)).trans ((k108 5 (by decide) (by decide)).trans ((k104 5).trans ((k100 5).trans ((k96 5 (by decide) (by decide)).trans ((k92 5 (by decide) (by decide)).trans ((k88 5 (by decide) (by decide)).trans ((k84 5 (by decide) (by decide)).trans r5))))))))),
    ((k116 6).trans ((k112 6 (by decide) (by decide)).trans ((k108 6 (by decide) (by decide)).trans ((k104 6).trans ((k100 6).trans ((k96 6 (by decide) (by decide)).trans ((k92 6 (by decide) (by decide)).trans ((k88 6 (by decide) (by decide)).trans ((k84 6 (by decide) (by decide)).trans r6))))))))),
    ((k116 7).trans ((k112 7 (by decide) (by decide)).trans ((k108 7 (by decide) (by decide)).trans ((k104 7).trans ((k100 7).trans ((k96 7 (by decide) (by decide)).trans ((k92 7 (by decide) (by decide)).trans ((k88 7 (by decide) (by decide)).trans ((k84 7 (by decide) (by decide)).trans r7))))))))),
    ((k116 8).trans ((k112 8 (by decide) (by decide)).trans ((k108 8 (by decide) (by decide)).trans ((k104 8).trans ((k100 8).trans ((k96 8 (by decide) (by decide)).trans ((k92 8 (by decide) (by decide)).trans ((k88 8 (by decide) (by decide)).trans ((k84 8 (by decide) (by decide)).trans r8))))))))),
    ((k116 9).trans v112),
    ((k116 10).trans ((k112 10 (by decide) (by decide)).trans ((k108 10 (by decide) (by decide)).trans ((k104 10).trans ((k100 10).trans ((k96 10 (by decide) (by decide)).trans ((k92 10 (by decide) (by decide)).trans ((k88 10 (by decide) (by decide)).trans v84)))))))),
    ((k116 11).trans ((k112 11 (by decide) (by decide)).trans ((k108 11 (by decide) (by decide)).trans ((k104 11).trans ((k100 11).trans v96)))))⟩,
    congrArg (fun b : Arm64.Memory => b.read8) ((m116).trans ((m112).trans ((m108).trans ((m104).trans ((m100).trans ((m96).trans ((m92).trans ((m88).trans m84)))))))),
    ((w84).join ((w88).join ((w92).join ((w96).join ((w100).join ((w104).join ((w108).join ((w112).join w116))))))))⟩

end Lantern.ARM64.SrLayout

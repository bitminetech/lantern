import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Arrange


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride
set_option maxHeartbeats 8000000

def startQueryLog (e : Setup) (a : Args) :=
  [quiet e (beforeCopy e 82),
    rwEvent e (beforeCopy e 84) false (a.epoch) 8,
    quiet e (beforeCopy e 88),
    quiet e (beforeCopy e 90),
    quiet e (beforeCopy e 94),
    rwEvent e (beforeCopy e 96) true (area e+96+8*0) 8,
    rwEvent e (beforeCopy e 100) true (area e+96+8*1) 8,
    quiet e (beforeCopy e 104),
    rwEvent e (beforeCopy e 106) true (area e+96+8*2) 8]

theorem startQuery (ha : Admitted e m a) (he : Entry m a) (hc : Cache m a)
    {u0 : SailMachine} {s0 : CPU} (h0 : Ready e (beforeCopy e 82) u0 s0) (base : Anchor e a s0)
    (before : Before (stack e.env) m s0.mem) :
    ∃ v t, Ready e (copyPC e) v t ∧ Segment e u0 s0 v t (startQueryLog e a) ∧
      Anchor e a t ∧ t.reg 10 = addr (a.cache) ∧
      t.reg 12 = addr (area e) ∧
      t.reg 5 = addr (area e+96) ∧
      Filling e m a s0.mem t.mem 3 := by
  obtain ⟨u1,s1,h1,l1,r1⟩ := exec120 ha h0 (base.sp)
  have v1 := r1.value
  have m1 := r1.mem
  have input := (epochInput he)
  have val : u64At s1.mem (a.epoch) = u64At m a.epoch := by
    rw [m1]
    exact input.agree (space ha) before
  have loc : s1.reg 18 + addr 0 = addr (a.epoch) := by
    rw [(r1.other 18 (by decide)).trans (base.ep),← BitVec.ofNat_add]
    rfl
  obtain ⟨u2,s2,h2,l2,r2⟩ := load8 ha h1 ((r1.other 2 (by decide)).trans (base.sp)) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)
    11 (by decide) 18 0 (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode122 _ _ _ h1.board)
    _ input.fit input.align (fun _ hq => ha.entry.readPerm _ (input.readable _ hq)) loc
  have v2 := r2.value.trans (congrArg addr val)
  have m2 := r2.mem
  obtain ⟨u3,s3,h3,l3,r3⟩ := exec126 ha h2 ((r2.other 2 (by decide)).trans ((r1.other 2 (by decide)).trans (base.sp)))
  have v3 := r3.value
  have m3 := r3.mem
  have keep3_2 := (r3.other 2 (by decide)).trans ((r2.other 2 (by decide)).trans ((r1.other 2 (by decide)).trans (base.sp)))
  have keep3_9 := (r3.other 9 (by decide)).trans ((r2.other 9 (by decide)).trans ((r1.other 9 (by decide)).trans (base.state)))
  have keep3_18 := (r3.other 18 (by decide)).trans ((r2.other 18 (by decide)).trans ((r1.other 18 (by decide)).trans (base.ep)))
  have keep3_22 := (r3.other 22 (by decide)).trans ((r2.other 22 (by decide)).trans ((r1.other 22 (by decide)).trans (base.cache)))
  have keep3_20 := (r3.other 20 (by decide)).trans ((r2.other 20 (by decide)).trans ((r1.other 20 (by decide)).trans (base.out)))
  have keep3_3 := (r3.other 3 (by decide)).trans ((r2.other 3 (by decide)).trans ((r1.other 3 (by decide)).trans (base.k3)))
  have keep3_4 := (r3.other 4 (by decide)).trans ((r2.other 4 (by decide)).trans ((r1.other 4 (by decide)).trans (base.k4)))
  have keep3_8 := (r3.other 8 (by decide)).trans ((r2.other 8 (by decide)).trans ((r1.other 8 (by decide)).trans (base.k8)))
  have keep3_27 := (r3.other 27 (by decide)).trans ((r2.other 27 (by decide)).trans ((r1.other 27 (by decide)).trans (base.k27)))
  have keep3_10 := (r3.other 10 (by decide)).trans ((r2.other 10 (by decide)).trans (v1.trans (base.cache)))
  obtain ⟨u4,s4,h4,l4,r4⟩ := exec128 ha h3 (keep3_2)
  have v4 := r4.value
  have m4 := r4.mem
  have z4 : s4.reg 5 = addr (area e+96) := by
    rw [v4,keep3_2]
    exact (BitVec.ofNat_add ..).symm
  have keep4_12 := (r4.other 12 (by decide)).trans (v3.trans ((r2.other 2 (by decide)).trans ((r1.other 2 (by decide)).trans (base.sp))))
  obtain ⟨u5,s5,h5,l5,r5⟩ := exec132 ha h4 ((r4.other 2 (by decide)).trans (keep3_2))
  have v5 := r5.value
  have m5 := r5.mem
  have keep5_11 := (r5.other 11 (by decide)).trans ((r4.other 11 (by decide)).trans ((r3.other 11 (by decide)).trans (v2)))
  have mem : s5.mem = s0.mem := by rw [m5,m4,m3,m2,m1]
  have draft₀ : Filling e m a s0.mem s5.mem 0 := by rw [mem];exact Filling.start ha before
  have loc6 : s5.reg 5 + addr 0 = addr (area e+96+8*0) := by
    rw [(r5.other 5 (by decide)).trans (z4),← BitVec.ofNat_add]
  obtain ⟨u6,s6,h6,l6,r6,w6⟩ := stackPut ha h5 ((r5.other 2 (by decide)).trans ((r4.other 2 (by decide)).trans (keep3_2))) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)
    6 5 0 (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode134 _ _ _ h5.board)
    (p := area e+96+8*0) (by unfold area;omega) (by unfold area;omega)
    (by have := frameAligned ha;unfold area;omega) loc6 (payloadLt (b := s0.mem) (q := area e) (i := 0) hc) (v5)
  have part6 := (draft₀.push ha w6 (by decide))
  have keep6_2 := (r6 2).trans ((r5.other 2 (by decide)).trans ((r4.other 2 (by decide)).trans (keep3_2)))
  have keep6_9 := (r6 9).trans ((r5.other 9 (by decide)).trans ((r4.other 9 (by decide)).trans (keep3_9)))
  have keep6_18 := (r6 18).trans ((r5.other 18 (by decide)).trans ((r4.other 18 (by decide)).trans (keep3_18)))
  have keep6_22 := (r6 22).trans ((r5.other 22 (by decide)).trans ((r4.other 22 (by decide)).trans (keep3_22)))
  have keep6_20 := (r6 20).trans ((r5.other 20 (by decide)).trans ((r4.other 20 (by decide)).trans (keep3_20)))
  have keep6_3 := (r6 3).trans ((r5.other 3 (by decide)).trans ((r4.other 3 (by decide)).trans (keep3_3)))
  have keep6_4 := (r6 4).trans ((r5.other 4 (by decide)).trans ((r4.other 4 (by decide)).trans (keep3_4)))
  have keep6_8 := (r6 8).trans ((r5.other 8 (by decide)).trans ((r4.other 8 (by decide)).trans (keep3_8)))
  have keep6_27 := (r6 27).trans ((r5.other 27 (by decide)).trans ((r4.other 27 (by decide)).trans (keep3_27)))
  have keep6_10 := (r6 10).trans ((r5.other 10 (by decide)).trans ((r4.other 10 (by decide)).trans (keep3_10)))
  have loc7 : s6.reg 5 + addr 8 = addr (area e+96+8*1) := by
    rw [(r6 5).trans ((r5.other 5 (by decide)).trans (z4)),← BitVec.ofNat_add]
  obtain ⟨u7,s7,h7,l7,r7,w7⟩ := stackPut ha h6 (keep6_2) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)
    11 5 8 (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode138 _ _ _ h6.board)
    (p := area e+96+8*1) (by unfold area;omega) (by unfold area;omega)
    (by have := frameAligned ha;unfold area;omega) loc7 (payloadLt (b := s0.mem) (q := area e) (i := 1) hc) ((r6 11).trans (keep5_11))
  have part7 := (part6.push ha w7 (by decide))
  obtain ⟨u8,s8,h8,l8,r8⟩ := exec142 ha h7 ((r7 2).trans (keep6_2))
  have v8 := r8.value
  have m8 := r8.mem
  have keep8_12 := (r8.other 12 (by decide)).trans ((r7 12).trans ((r6 12).trans ((r5.other 12 (by decide)).trans (keep4_12))))
  have keep8_5 := (r8.other 5 (by decide)).trans ((r7 5).trans ((r6 5).trans ((r5.other 5 (by decide)).trans (z4))))
  have d9 : Filling e m a s0.mem s8.mem 2 := by rw [m8];exact part7
  have loc9 : s8.reg 5 + addr 16 = addr (area e+96+8*2) := by
    rw [keep8_5,← BitVec.ofNat_add]
  obtain ⟨u9,s9,h9,l9,r9,w9⟩ := stackPut ha h8 ((r8.other 2 (by decide)).trans ((r7 2).trans (keep6_2))) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)
    6 5 16 (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode144 _ _ _ h8.board)
    (p := area e+96+8*2) (by unfold area;omega) (by unfold area;omega)
    (by have := frameAligned ha;unfold area;omega) loc9 (payloadLt (b := s0.mem) (q := area e) (i := 2) hc) (v8)
  have part9 := (d9.push ha w9 (by decide))
  have next : Anchor e a s9 :=
    ⟨(r9 2).trans ((r8.other 2 (by decide)).trans ((r7 2).trans (keep6_2))),
      (r9 9).trans ((r8.other 9 (by decide)).trans ((r7 9).trans (keep6_9))),
      (r9 18).trans ((r8.other 18 (by decide)).trans ((r7 18).trans (keep6_18))),
      (r9 22).trans ((r8.other 22 (by decide)).trans ((r7 22).trans (keep6_22))),
      (r9 20).trans ((r8.other 20 (by decide)).trans ((r7 20).trans (keep6_20))),
      (r9 3).trans ((r8.other 3 (by decide)).trans ((r7 3).trans (keep6_3))),
      (r9 4).trans ((r8.other 4 (by decide)).trans ((r7 4).trans (keep6_4))),
      (r9 8).trans ((r8.other 8 (by decide)).trans ((r7 8).trans (keep6_8))),
      (r9 27).trans ((r8.other 27 (by decide)).trans ((r7 27).trans (keep6_27)))⟩
  rw [show (copyPC e) = (beforeCopy e 106)+4 by
    unfold copyPC beforeCopy;cases e.pr <;> rfl]
  refine ⟨_,_,h9,((((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8).join l9),next,
    ((r9 10).trans ((r8.other 10 (by decide)).trans ((r7 10).trans (keep6_10)))),
    ((r9 12).trans (keep8_12)),
    ((r9 5).trans (keep8_5)),?_⟩
  exact part9

def endQueryLog (e : Setup) (a : Args) :=
  [rwEvent e (beforeCopy e 206) false (a.cache+8) 8,
    quiet e (beforeCopy e 210),
    quiet e (beforeCopy e 212),
    rwEvent e (beforeCopy e 216) true (area e+96+8*15) 8,
    quiet e (beforeCopy e 220),
    rwEvent e (beforeCopy e 222) true (area e+232) 8,
    quiet e (beforeCopy e 226),
    quiet e (beforeCopy e 228)]

theorem endQuery (ha : Admitted e m a) (hc : Cache m a)
    {u0 : SailMachine} {s0 : CPU} (h0 : Ready e (beforeCopy e 206) u0 s0) (base : Anchor e a s0)
    {b₀ : Lantern.Reference.Memory} (draft : Filling e m a b₀ s0.mem 15)
    (key : Key m b₀ a (area e)) (src : s0.reg 10 = addr a.cache)
    (dst : s0.reg 5 = addr (area e+96)) :
    ∃ v t, Ready e (findPC e) v t ∧ Segment e u0 s0 v t (endQueryLog e a) ∧
      Anchor e a t ∧ t.reg 10 = addr (a.cache+24) ∧
      t.reg 11 = addr (area e+96) ∧
      t.reg 12 = addr (area e+224) ∧
      Before (stack e.env) m t.mem ∧ SameBytes b₀ t.mem (frame e+240) 88 ∧
      Query m t.mem a (area e+96) ∧ u64At t.mem (area e+232) = a.cache+24 := by
  have input := (capacityInput hc)
  have val : u64At s0.mem (a.cache+8) = a.capacity := by
    exact input.agree (space ha) draft.before
  have loc : s0.reg 10 + addr 8 = addr (a.cache+8) := by
    rw [src,← BitVec.ofNat_add]
  obtain ⟨u1,s1,h1,l1,r1⟩ := load8 ha h0 (base.sp) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)
    6 (by decide) 10 8 (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode244 _ _ _ h0.board)
    _ input.fit input.align (fun _ hq => ha.entry.readPerm _ (input.readable _ hq)) loc
  have v1 := r1.value.trans (congrArg addr val)
  have m1 := r1.mem
  obtain ⟨u2,s2,h2,l2,r2⟩ := exec248 ha h1 ((r1.other 2 (by decide)).trans (base.sp))
  have v2 := r2.value
  have m2 := r2.mem
  have z2 : s2.reg 6 = (addr a.capacity <<< (3 : Nat)) := by
    rw [v2,v1]
  obtain ⟨u3,s3,h3,l3,r3⟩ := exec250 ha h2 ((r2.other 2 (by decide)).trans ((r1.other 2 (by decide)).trans (base.sp)))
  have v3 := r3.value
  have m3 := r3.mem
  have z3 : s3.reg 6 = addr (stride a) := by
    rw [v3,z2]
    exact strideShift a
  have keep3_2 := (r3.other 2 (by decide)).trans ((r2.other 2 (by decide)).trans ((r1.other 2 (by decide)).trans (base.sp)))
  have keep3_9 := (r3.other 9 (by decide)).trans ((r2.other 9 (by decide)).trans ((r1.other 9 (by decide)).trans (base.state)))
  have keep3_18 := (r3.other 18 (by decide)).trans ((r2.other 18 (by decide)).trans ((r1.other 18 (by decide)).trans (base.ep)))
  have keep3_22 := (r3.other 22 (by decide)).trans ((r2.other 22 (by decide)).trans ((r1.other 22 (by decide)).trans (base.cache)))
  have keep3_20 := (r3.other 20 (by decide)).trans ((r2.other 20 (by decide)).trans ((r1.other 20 (by decide)).trans (base.out)))
  have keep3_3 := (r3.other 3 (by decide)).trans ((r2.other 3 (by decide)).trans ((r1.other 3 (by decide)).trans (base.k3)))
  have keep3_4 := (r3.other 4 (by decide)).trans ((r2.other 4 (by decide)).trans ((r1.other 4 (by decide)).trans (base.k4)))
  have keep3_8 := (r3.other 8 (by decide)).trans ((r2.other 8 (by decide)).trans ((r1.other 8 (by decide)).trans (base.k8)))
  have keep3_27 := (r3.other 27 (by decide)).trans ((r2.other 27 (by decide)).trans ((r1.other 27 (by decide)).trans (base.k27)))
  have keep3_10 := (r3.other 10 (by decide)).trans ((r2.other 10 (by decide)).trans ((r1.other 10 (by decide)).trans (src)))
  have keep3_5 := (r3.other 5 (by decide)).trans ((r2.other 5 (by decide)).trans ((r1.other 5 (by decide)).trans (dst)))
  have mem : s3.mem = s0.mem := by rw [m3,m2,m1]
  have draft₀ : Filling e m a b₀ s3.mem 15 := by rw [mem];exact draft
  have loc4 : s3.reg 5 + addr 120 = addr (area e+96+8*15) := by
    rw [keep3_5,← BitVec.ofNat_add]
  obtain ⟨u4,s4,h4,l4,r4,w4⟩ := stackPut ha h3 (keep3_2) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)
    6 5 120 (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode254 _ _ _ h3.board)
    (p := area e+96+8*15) (by unfold area;omega) (by unfold area;omega)
    (by have := frameAligned ha;unfold area;omega) loc4 (payloadLt (b := b₀) (q := area e) (i := 15) hc) (z3)
  have part4 := (draft₀.push ha w4 (by decide))
  obtain ⟨u5,s5,h5,l5,r5⟩ := exec258 ha h4 ((r4 2).trans (keep3_2))
  have v5 := r5.value
  have m5 := r5.mem
  have z5 : s5.reg 10 = addr (a.cache+24) := by
    rw [v5,(r4 10).trans (keep3_10)]
    exact (BitVec.ofNat_add ..).symm
  have d6 : Filling e m a b₀ s5.mem 16 := by rw [m5];exact part4
  have loc6 : s5.reg 5 + addr 136 = addr (area e+232) := by
    rw [(r5.other 5 (by decide)).trans ((r4 5).trans (keep3_5)),← BitVec.ofNat_add]
  obtain ⟨u6,s6,h6,l6,r6,w6⟩ := stackPut ha h5 ((r5.other 2 (by decide)).trans ((r4 2).trans (keep3_2))) (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide)
    10 5 136 (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode260 _ _ _ h5.board)
    (p := area e+232) (by unfold area;omega) (by unfold area;omega)
    (by have := frameAligned ha;unfold area;omega) loc6 hc.strideBound.2 (z5)
  obtain ⟨orig,sv,query,pointer⟩ := d6.seal ha w6 key
  obtain ⟨u7,s7,h7,l7,r7⟩ := exec264 ha h6 ((r6 2).trans ((r5.other 2 (by decide)).trans ((r4 2).trans (keep3_2))))
  have v7 := r7.value
  have m7 := r7.mem
  have keep7_2 := (r7.other 2 (by decide)).trans ((r6 2).trans ((r5.other 2 (by decide)).trans ((r4 2).trans (keep3_2))))
  have keep7_9 := (r7.other 9 (by decide)).trans ((r6 9).trans ((r5.other 9 (by decide)).trans ((r4 9).trans (keep3_9))))
  have keep7_18 := (r7.other 18 (by decide)).trans ((r6 18).trans ((r5.other 18 (by decide)).trans ((r4 18).trans (keep3_18))))
  have keep7_22 := (r7.other 22 (by decide)).trans ((r6 22).trans ((r5.other 22 (by decide)).trans ((r4 22).trans (keep3_22))))
  have keep7_20 := (r7.other 20 (by decide)).trans ((r6 20).trans ((r5.other 20 (by decide)).trans ((r4 20).trans (keep3_20))))
  have keep7_3 := (r7.other 3 (by decide)).trans ((r6 3).trans ((r5.other 3 (by decide)).trans ((r4 3).trans (keep3_3))))
  have keep7_4 := (r7.other 4 (by decide)).trans ((r6 4).trans ((r5.other 4 (by decide)).trans ((r4 4).trans (keep3_4))))
  have keep7_8 := (r7.other 8 (by decide)).trans ((r6 8).trans ((r5.other 8 (by decide)).trans ((r4 8).trans (keep3_8))))
  have keep7_27 := (r7.other 27 (by decide)).trans ((r6 27).trans ((r5.other 27 (by decide)).trans ((r4 27).trans (keep3_27))))
  have keep7_5 := (r7.other 5 (by decide)).trans ((r6 5).trans ((r5.other 5 (by decide)).trans ((r4 5).trans (keep3_5))))
  have keep7_6 := (r7.other 6 (by decide)).trans ((r6 6).trans ((r5.other 6 (by decide)).trans ((r4 6).trans (z3))))
  obtain ⟨u8,s8,h8,l8,r8⟩ := exec266 ha h7 (keep7_2)
  have v8 := r8.value
  have m8 := r8.mem
  have z8 : s8.reg 12 = addr (area e+224) := by
    rw [v8,keep7_5]
    exact (BitVec.ofNat_add ..).symm
  have next : Anchor e a s8 :=
    ⟨(r8.other 2 (by decide)).trans (keep7_2),
      (r8.other 9 (by decide)).trans (keep7_9),
      (r8.other 18 (by decide)).trans (keep7_18),
      (r8.other 22 (by decide)).trans (keep7_22),
      (r8.other 20 (by decide)).trans (keep7_20),
      (r8.other 3 (by decide)).trans (keep7_3),
      (r8.other 4 (by decide)).trans (keep7_4),
      (r8.other 8 (by decide)).trans (keep7_8),
      (r8.other 27 (by decide)).trans (keep7_27)⟩
  rw [show (findPC e) = (beforeCopy e 228)+4 by
    unfold findPC findSite beforeCopy;cases e.pr <;> rfl]
  have rest : s8.mem = s6.mem := by rw [m8,m7]
  refine ⟨_,_,h8,(((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8),next,
    ((r8.other 10 (by decide)).trans ((r7.other 10 (by decide)).trans ((r6 10).trans (z5)))),
    ((r8.other 11 (by decide)).trans (v7.trans ((r6 5).trans ((r5.other 5 (by decide)).trans ((r4 5).trans (keep3_5)))))),
    (z8),?_⟩
  rw [rest];exact ⟨orig,sv,query,pointer⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

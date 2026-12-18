import LanternProofs.ARM64.lantern_node_body_item.Body

namespace Lantern.Proofs.ARM64.lantern_node_body_item

open Lantern.Proofs.NodeBodyItem
open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

private theorem addrId (x : Nat) : addr x + 0 = addr x := BitVec.add_zero _

theorem run16 (_he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a) (h14 : lo m a ≤ hi m a) (h15 : hi m a ≤ extent m a)
    {s61 : State} (p61 : At e s61 61)
    (r10 : get s61 10 = addr (listPos m a))
    (r11 : get s61 11 = addr (lo m a))
    (r14 : get s61 14 = addr (entries m a))
    (r15 : get s61 15 = addr (hi m a)) :
    ∃ t, Fragment e s61 t (trace16 e m a) ∧ Outcome e m a t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have dir : Directory m a := directoryOK h8 h9 h10 h11
  let s62 := (put s61 10 (get s61 10 + get s61 11)).advancePC
  have p62 : At e s62 62 := (p61.write (d := 10) (by decide) _).next
  have w61 := quietStep (i := ⟨61,by decide⟩) ha p61.frame p61.pc rfl rfl
    (show eval a.preset e.prog 61 s61 = s62 from plusStep _ _ 10 10 11) ⟨rfl,rfl⟩
  let s63 := (put s62 9 (get s62 15 - get s62 11)).advancePC
  have p63 : At e s63 63 := (p62.write (d := 9) (by decide) _).next
  have w62 := quietStep (i := ⟨62,by decide⟩) ha p62.frame p62.pc rfl rfl
    (show eval a.preset e.prog 62 s62 = s63 from minusStep _ _ 9 15 11) ⟨rfl,rfl⟩
  let s67 := s63.setPC (s63.pc+16)
  have p67 : At e s67 67 := p63.forward 16 (by decide)
  have w63 := quietStep (i := ⟨63,by decide⟩) ha p63.frame p63.pc rfl rfl
    (show eval a.preset e.prog 63 s63 = s67 from rfl) ⟨rfl,rfl⟩
  refine ⟨s67,(fragmentAppend w61 (fragmentAppend w62 w63)),Or.inl ⟨⟨hdr,Or.inr ⟨dir,Or.inr ⟨h14,h15⟩⟩⟩,p67,?_,?_,?_⟩⟩
  · simp (config := {decide := true}) only [s67,s63,s62,getNext,getPutSame,getPutOther,getFlags,getPc,r10,r11,r14,r15];rw [total,ite_eq_right h7]
  · simp (config := {decide := true}) only [s67,s63,s62,getNext,getPutSame,getPutOther,getFlags,getPc,r10,r11,r14,
      r15];rw [position,total,ite_eq_right h7,ite_eq_left h12,addrPlus]
  · simp (config := {decide := true}) only [s67,s63,s62,getNext,getPutSame,getPutOther,getFlags,getPc,r10,r11,r14,
      r15];rw [length,total,ite_eq_right h7,ite_eq_left h12,diff (highLt ..) h14]

theorem run15 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a) (h14 : lo m a ≤ hi m a)
    {s59 : State} (p59 : At e s59 59)
    (r9 : get s59 9 = addr (extent m a))
    (r10 : get s59 10 = addr (listPos m a))
    (r11 : get s59 11 = addr (lo m a))
    (r14 : get s59 14 = addr (entries m a))
    (r15 : get s59 15 = addr (hi m a)) :
    ∃ t, Fragment e s59 t (trace15 e m a) ∧ Outcome e m a t := by
  let s60 := (s59.setPState (AddWithCarry64 (get s59 9) (~~~(get s59 15 : Word)) true).2).advancePC
  have p60 : At e s60 60 := (p59.flags _).next
  have w59 := quietStep (i := ⟨59,by decide⟩) ha p59.frame p59.pc rfl rfl
    (show eval a.preset e.prog 59 s59 = s60 from cmpStep _ _ 9 15) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 60 s60 =
      if hi m a ≤ extent m a then s60.advancePC else s60.setPC (s60.pc+48) := by
    apply branchSmall (x := (extent m a)) (y := (hi m a)) _ _ 48 (extentLt ..) (highLt ..)
    change (AddWithCarry64 (get s59 9) (~~~(get s59 15 : Word)) true).2 = _
    simp (config := {decide := true}) only [getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r11,r14,r15] <;> rfl
  by_cases h15 : hi m a ≤ extent m a
  case neg =>
    rw [ite_eq_right h15] at sem
    have w60 := quietStep (i := ⟨60,by decide⟩) ha p60.frame p60.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s60.setPC (s60.pc+48)
    have p72 : At e s72 72 := p60.forward 48 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject15 h7 h12 h15,p72⟩⟩
    rw [trace15,ite_eq_right h15,List.append_nil]
    exact (fragmentAppend w59 w60)
  rw [ite_eq_left h15] at sem
  let s61 := s60.advancePC
  have p61 : At e s61 61 := p60.next
  have w60 := quietStep (i := ⟨60,by decide⟩) ha p60.frame p60.pc rfl rfl sem ⟨rfl,rfl⟩
  have next10 : get s61 10 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s61,s60,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r11,r14,r15] <;> rfl
  have next11 : get s61 11 = addr (lo m a) := by
    simp (config := {decide := true}) only [s61,s60,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r11,r14,r15] <;> rfl
  have next14 : get s61 14 = addr (entries m a) := by
    simp (config := {decide := true}) only [s61,s60,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r11,r14,r15] <;> rfl
  have next15 : get s61 15 = addr (hi m a) := by
    simp (config := {decide := true}) only [s61,s60,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r11,r14,r15] <;> rfl
  obtain ⟨t,post,res⟩ := run16 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h14 h15 p61 next10 next11 next14 next15
  refine ⟨t,?_,res⟩
  rw [trace15,ite_eq_left h15]
  exact fragmentAppend (fragmentAppend w59 w60) post

theorem run14 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a)
    {s57 : State} (p57 : At e s57 57)
    (r9 : get s57 9 = addr (extent m a))
    (r10 : get s57 10 = addr (listPos m a))
    (r11 : get s57 11 = addr (lo m a))
    (r14 : get s57 14 = addr (entries m a))
    (r15 : get s57 15 = addr (hi m a)) :
    ∃ t, Fragment e s57 t (trace14 e m a) ∧ Outcome e m a t := by
  let s58 := (s57.setPState (AddWithCarry64 (get s57 15) (~~~(get s57 11 : Word)) true).2).advancePC
  have p58 : At e s58 58 := (p57.flags _).next
  have w57 := quietStep (i := ⟨57,by decide⟩) ha p57.frame p57.pc rfl rfl
    (show eval a.preset e.prog 57 s57 = s58 from cmpStep _ _ 15 11) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 58 s58 =
      if lo m a ≤ hi m a then s58.advancePC else s58.setPC (s58.pc+56) := by
    apply branchSmall (x := (hi m a)) (y := (lo m a)) _ _ 56 (highLt ..) (Nat.lt_trans (offsetLt ..) (by decide))
    change (AddWithCarry64 (get s57 15) (~~~(get s57 11 : Word)) true).2 = _
    simp (config := {decide := true}) only [getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r11,r14,r15] <;> rfl
  by_cases h14 : lo m a ≤ hi m a
  case neg =>
    rw [ite_eq_right h14] at sem
    have w58 := quietStep (i := ⟨58,by decide⟩) ha p58.frame p58.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s58.setPC (s58.pc+56)
    have p72 : At e s72 72 := p58.forward 56 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject14 h7 h12 h14,p72⟩⟩
    rw [trace14,ite_eq_right h14,List.append_nil]
    exact (fragmentAppend w57 w58)
  rw [ite_eq_left h14] at sem
  let s59 := s58.advancePC
  have p59 : At e s59 59 := p58.next
  have w58 := quietStep (i := ⟨58,by decide⟩) ha p58.frame p58.pc rfl rfl sem ⟨rfl,rfl⟩
  have next9 : get s59 9 = addr (extent m a) := by
    simp (config := {decide := true}) only [s59,s58,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r11,r14,r15] <;> rfl
  have next10 : get s59 10 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s59,s58,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r11,r14,r15] <;> rfl
  have next11 : get s59 11 = addr (lo m a) := by
    simp (config := {decide := true}) only [s59,s58,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r11,r14,r15] <;> rfl
  have next14 : get s59 14 = addr (entries m a) := by
    simp (config := {decide := true}) only [s59,s58,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r11,r14,r15] <;> rfl
  have next15 : get s59 15 = addr (hi m a) := by
    simp (config := {decide := true}) only [s59,s58,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r11,r14,r15] <;> rfl
  obtain ⟨t,post,res⟩ := run15 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h14 p59 next9 next10 next11 next14 next15
  refine ⟨t,?_,res⟩
  rw [trace14,ite_eq_left h14]
  exact fragmentAppend (fragmentAppend w57 w58) post

theorem run13 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a)
    {s47 : State} (p47 : At e s47 47)
    (r9 : get s47 9 = addr (extent m a))
    (r10 : get s47 10 = addr (listPos m a))
    (r12 : get s47 12 = addr (base m a))
    (r13 : get s47 13 = addr (index m a))
    (r14 : get s47 14 = addr (entries m a)) :
    ∃ t, Fragment e s47 t (trace13 e m a) ∧ Outcome e m a t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have dir : Directory m a := directoryOK h8 h9 h10 h11
  let s48 := (put s47 12 (get s47 12 + get s47 13)).advancePC
  have p48 : At e s48 48 := (p47.write (d := 12) (by decide) _).next
  have w47 := quietStep (i := ⟨47,by decide⟩) ha p47.frame p47.pc rfl rfl
    (show eval a.preset e.prog 47 s47 = s48 from plusStep _ _ 12 12 13) ⟨rfl,rfl⟩
  let s49 := (put s48 12 (get s48 12 + get s48 13)).advancePC
  have p49 : At e s49 49 := (p48.write (d := 12) (by decide) _).next
  have w48 := quietStep (i := ⟨48,by decide⟩) ha p48.frame p48.pc rfl rfl
    (show eval a.preset e.prog 48 s48 = s49 from plusStep _ _ 12 12 13) ⟨rfl,rfl⟩
  let s50 := (put s49 12 (get s49 12 + get s49 13)).advancePC
  have p50 : At e s50 50 := (p49.write (d := 12) (by decide) _).next
  have w49 := quietStep (i := ⟨49,by decide⟩) ha p49.frame p49.pc rfl rfl
    (show eval a.preset e.prog 49 s49 = s50 from plusStep _ _ 12 12 13) ⟨rfl,rfl⟩
  let s51 := (put s50 12 (get s50 12 + get s50 13)).advancePC
  have p51 : At e s51 51 := (p50.write (d := 12) (by decide) _).next
  have w50 := quietStep (i := ⟨50,by decide⟩) ha p50.frame p50.pc rfl rfl
    (show eval a.preset e.prog 50 s50 = s51 from plusStep _ _ 12 12 13) ⟨rfl,rfl⟩
  let s52 := (put s51 11 (addr (offset m (item m a)))).advancePC
  have p52 : At e s52 52 := (p51.write (d := 11) (by decide) _).next
  have loc51 : get s51 12 + addr 0 = addr (item m a) := by
    simp (config := {decide := true}) only [s51,s50,s49,s48,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r12,r13,r14]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  have w51 := read32Step (i := ⟨51,by decide⟩) ha p51 11 (addr 0) (item m a) loc51 rfl
    (fun _ hj => readItem he hdr dir h12 hj)
  let s53 := (put s52 13 (get s52 13 + 1)).advancePC
  have p53 : At e s53 53 := (p52.write (d := 13) (by decide) _).next
  have w52 := quietStep (i := ⟨52,by decide⟩) ha p52.frame p52.pc rfl rfl
    (show eval a.preset e.prog 52 s52 = s53 from addImmStep _ _ 13 13 1) ⟨rfl,rfl⟩
  let s54 := (put s53 15 (get s53 9)).advancePC
  have p54 : At e s54 54 := (p53.write (d := 15) (by decide) _).next
  have w53 := quietStep (i := ⟨53,by decide⟩) ha p53.frame p53.pc rfl rfl
    (show eval a.preset e.prog 53 s53 = s54 from copyStep ..) ⟨rfl,rfl⟩
  let s55 := (s54.setPState (AddWithCarry64 (get s54 13) (~~~(get s54 14 : Word)) true).2).advancePC
  have p55 : At e s55 55 := (p54.flags _).next
  have w54 := quietStep (i := ⟨54,by decide⟩) ha p54.frame p54.pc rfl rfl
    (show eval a.preset e.prog 54 s54 = s55 from cmpStep _ _ 13 14) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 55 s55 =
      if index m a + 1 < entries m a then s55.advancePC else s55.setPC (s55.pc+8) := by
    apply branchHigh (x := (index m a + 1)) (y := (entries m a)) _ _ 8 (by have := entriesLt m a;omega) (Nat.lt_trans (entriesLt ..) (by decide))
    change (AddWithCarry64 (get s54 13) (~~~(get s54 14 : Word)) true).2 = _
    simp (config := {decide := true}) only [s54,s53,s52,s51,s50,s49,s48,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r12,r13,r14]
    change (AddWithCarry64 (addr (index m a) + addr 1) (~~~addr (entries m a)) true).2 = _
    rw [addrPlus]
  by_cases h13 : index m a + 1 < entries m a
  case neg =>
    rw [ite_eq_right h13] at sem
    have w55 := quietStep (i := ⟨55,by decide⟩) ha p55.frame p55.pc rfl rfl sem ⟨rfl,rfl⟩
    let s57 := s55.setPC (s55.pc+8)
    have p57 : At e s57 57 := p55.forward 8 (by decide)
    obtain ⟨t,post,res⟩ := run14 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p57
      (by simp (config := {decide := true}) only [s57,s55,s54,s53,s52,s51,s50,s49,s48,getNext,getPutSame,getPutOther,getFlags,
          getPc,r9,r10,r12,r13,r14] <;> rfl) (by simp (config := {decide := true}) only [s57,s55,s54,s53,s52,s51,s50,s49,s48,
          getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r12,r13,r14] <;> rfl)
          (by simp (config := {decide := true}) only [s57,s55,s54,s53,s52,s51,s50,s49,s48,getNext,getPutSame,getPutOther,
          getFlags,getPc,r9,r10,r12,r13,r14] <;> rfl) (by simp (config := {decide := true}) only [s57,s55,s54,s53,s52,s51,s50,
          s49,s48,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r12,r13,r14] <;> rfl)
          (by simp (config := {decide := true}) only [s57,s55,s54,s53,s52,s51,s50,s49,s48,getNext,getPutSame,getPutOther,
          getFlags,getPc,r9,r10,r12,r13,r14];rw [hi,ite_eq_right h13])
    refine ⟨t,?_,res⟩
    rw [trace13,ite_eq_right h13,List.append_nil]
    exact fragmentAppend (fragmentAppend w47 (fragmentAppend w48 (fragmentAppend w49 (fragmentAppend w50
        (fragmentAppend w51 (fragmentAppend w52 (fragmentAppend w53 (fragmentAppend w54 w55)))))))) post
  rw [ite_eq_left h13] at sem
  let s56 := s55.advancePC
  have p56 : At e s56 56 := p55.next
  have w55 := quietStep (i := ⟨55,by decide⟩) ha p55.frame p55.pc rfl rfl sem ⟨rfl,rfl⟩
  let s57 := (put s56 15 (addr (offset m (item m a+4)))).advancePC
  have p57 : At e s57 57 := (p56.write (d := 15) (by decide) _).next
  have loc56 : get s56 12 + addr 4 = addr (item m a+4) := by
    simp (config := {decide := true}) only [s56,s55,s54,s53,s52,s51,s50,s49,s48,getNext,getPutSame,getPutOther,getFlags,getPc,r9,r10,r12,r13,r14]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  have w56 := read32Step (i := ⟨56,by decide⟩) ha p56 15 (addr 4) (item m a+4) loc56 rfl
    (fun _ hj => readNext he hdr dir h13 hj)
  have next9 : get s57 9 = addr (extent m a) := by
    simp (config := {decide := true}) only [s57,s56,s55,s54,s53,s52,s51,s50,s49,s48,getNext,getPutSame,getPutOther,getFlags,
        getPc,r9,r10,r12,r13,r14] <;> rfl
  have next10 : get s57 10 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s57,s56,s55,s54,s53,s52,s51,s50,s49,s48,getNext,getPutSame,getPutOther,getFlags,
        getPc,r9,r10,r12,r13,r14] <;> rfl
  have next11 : get s57 11 = addr (lo m a) := by
    simp (config := {decide := true}) only [s57,s56,s55,s54,s53,s52,s51,s50,s49,s48,getNext,getPutSame,getPutOther,getFlags,
        getPc,r9,r10,r12,r13,r14] <;> rfl
  have next14 : get s57 14 = addr (entries m a) := by
    simp (config := {decide := true}) only [s57,s56,s55,s54,s53,s52,s51,s50,s49,s48,getNext,getPutSame,getPutOther,getFlags,
        getPc,r9,r10,r12,r13,r14] <;> rfl
  have next15 : get s57 15 = addr (hi m a) := by
    simp (config := {decide := true}) only [s57,s56,s55,s54,s53,s52,s51,s50,s49,s48,getNext,getPutSame,getPutOther,getFlags,
        getPc,r9,r10,r12,r13,r14]
    rw [hi,ite_eq_left h13,width]
  obtain ⟨t,post,res⟩ := run14 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p57 next9 next10 next11 next14 next15
  refine ⟨t,?_,res⟩
  rw [trace13,ite_eq_left h13]
  have path := fragmentAppend (fragmentAppend w47 (fragmentAppend w48 (fragmentAppend w49 (fragmentAppend w50
      (fragmentAppend w51 (fragmentAppend w52 (fragmentAppend w53 (fragmentAppend w54 (fragmentAppend w55 w56))))))))) post
  exact path

theorem run12 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
    {s44 : State} (p44 : At e s44 44)
    (r1 : get s44 1 = addr a.query)
    (r9 : get s44 9 = addr (extent m a))
    (r10 : get s44 10 = addr (listPos m a))
    (r12 : get s44 12 = addr (base m a))
    (r14 : get s44 14 = addr (entries m a)) :
    ∃ t, Fragment e s44 t (trace12 e m a) ∧ Outcome e m a t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have dir : Directory m a := directoryOK h8 h9 h10 h11
  let s45 := (put s44 13 (addr (u64At m (a.query+8)))).advancePC
  have p45 : At e s45 45 := (p44.write (d := 13) (by decide) _).next
  have w44 : Fragment e s44 s45 [readEvent e 44 (a.query+8)] :=
    queryWordStep (i := ⟨44,by decide⟩) ha p44 (by simp (config := {decide := true}) only [getNext,getPutSame,getPutOther,
        getFlags,getPc,r1,r9,r10,r12,r14]) rfl
      (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readQuery he (d := 8) (by decide) hj)))
  let s46 := (s45.setPState (AddWithCarry64 (get s45 13) (~~~(get s45 14 : Word)) true).2).advancePC
  have p46 : At e s46 46 := (p45.flags _).next
  have w45 := quietStep (i := ⟨45,by decide⟩) ha p45.frame p45.pc rfl rfl
    (show eval a.preset e.prog 45 s45 = s46 from cmpStep _ _ 13 14) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 46 s46 =
      if index m a < entries m a then s46.advancePC else s46.setPC (s46.pc+76) := by
    apply branchHigh (x := (index m a)) (y := (entries m a)) _ _ 76 (indexLt ..) (Nat.lt_trans (entriesLt ..) (by decide))
    change (AddWithCarry64 (get s45 13) (~~~(get s45 14 : Word)) true).2 = _
    simp (config := {decide := true}) only [s45,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r12,r14] <;> rfl
  by_cases h12 : index m a < entries m a
  case neg =>
    rw [ite_eq_right h12] at sem
    have w46 := quietStep (i := ⟨46,by decide⟩) ha p46.frame p46.pc rfl rfl sem ⟨rfl,rfl⟩
    let s65 := s46.setPC (s46.pc+76)
    have p65 : At e s65 65 := p46.forward 76 (by decide)
    let s66 := (put s65 10 (0)).advancePC
    have p66 : At e s66 66 := (p65.write (d := 10) (by decide) _).next
    have w65 := quietStep (i := ⟨65,by decide⟩) ha p65.frame p65.pc rfl rfl
      (show eval a.preset e.prog 65 s65 = s66 from movZStep _ _ 10 0) ⟨rfl,rfl⟩
    let s67 := (put s66 9 (0)).advancePC
    have p67 : At e s67 67 := (p66.write (d := 9) (by decide) _).next
    have w66 := quietStep (i := ⟨66,by decide⟩) ha p66.frame p66.pc rfl rfl
      (show eval a.preset e.prog 66 s66 = s67 from movZStep _ _ 9 0) ⟨rfl,rfl⟩
    refine ⟨s67,?_,Or.inl ⟨⟨hdr,Or.inr ⟨dir,Or.inl (Nat.le_of_not_lt h12)⟩⟩,p67,?_,?_,?_⟩⟩
    · rw [trace12,ite_eq_right h12]
      exact fragmentAppend (fragmentAppend w44 (fragmentAppend w45 w46)) (fragmentAppend w65 w66)
    · simp (config := {decide := true}) only [s67,s66,s65,s46,s45,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r12,
        r14] <;> simp [position,length,total,h7,Nat.not_lt.mpr (Nat.le_of_not_lt h12),addr]
    · simp (config := {decide := true}) only [s67,s66,s65,s46,s45,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r12,
        r14] <;> simp [position,length,total,h7,Nat.not_lt.mpr (Nat.le_of_not_lt h12),addr]
    · simp (config := {decide := true}) only [s67,s66,s65,s46,s45,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r12,
        r14] <;> simp [position,length,total,h7,Nat.not_lt.mpr (Nat.le_of_not_lt h12),addr]
  rw [ite_eq_left h12] at sem
  let s47 := s46.advancePC
  have p47 : At e s47 47 := p46.next
  have w46 := quietStep (i := ⟨46,by decide⟩) ha p46.frame p46.pc rfl rfl sem ⟨rfl,rfl⟩
  have next9 : get s47 9 = addr (extent m a) := by
    simp (config := {decide := true}) only [s47,s46,s45,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r12,r14] <;> rfl
  have next10 : get s47 10 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s47,s46,s45,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r12,r14] <;> rfl
  have next12 : get s47 12 = addr (base m a) := by
    simp (config := {decide := true}) only [s47,s46,s45,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r12,r14] <;> rfl
  have next13 : get s47 13 = addr (index m a) := by
    simp (config := {decide := true}) only [s47,s46,s45,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r12,r14] <;> rfl
  have next14 : get s47 14 = addr (entries m a) := by
    simp (config := {decide := true}) only [s47,s46,s45,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r12,r14] <;> rfl
  obtain ⟨t,post,res⟩ := run13 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p47 next9 next10 next12 next13 next14
  refine ⟨t,?_,res⟩
  rw [trace12,ite_eq_left h12]
  exact fragmentAppend (fragmentAppend w44 (fragmentAppend w45 w46)) post

theorem run11 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0)
    {s40 : State} (p40 : At e s40 40)
    (r1 : get s40 1 = addr a.query)
    (r9 : get s40 9 = addr (extent m a))
    (r10 : get s40 10 = addr (listPos m a))
    (r11 : get s40 11 = addr (table m a))
    (r12 : get s40 12 = addr (base m a))
    (r14 : get s40 14 = addr (entries m a)) :
    ∃ t, Fragment e s40 t (trace11 e m a) ∧ Outcome e m a t := by
  let s41 := (put s40 13 (get s40 14 + get s40 14)).advancePC
  have p41 : At e s41 41 := (p40.write (d := 13) (by decide) _).next
  have w40 := quietStep (i := ⟨40,by decide⟩) ha p40.frame p40.pc rfl rfl
    (show eval a.preset e.prog 40 s40 = s41 from plusStep _ _ 13 14 14) ⟨rfl,rfl⟩
  let s42 := (put s41 13 (get s41 13 + get s41 13)).advancePC
  have p42 : At e s42 42 := (p41.write (d := 13) (by decide) _).next
  have w41 := quietStep (i := ⟨41,by decide⟩) ha p41.frame p41.pc rfl rfl
    (show eval a.preset e.prog 41 s41 = s42 from plusStep _ _ 13 13 13) ⟨rfl,rfl⟩
  let s43 := (s42.setPState (AddWithCarry64 (get s42 13) (~~~(get s42 11 : Word)) true).2).advancePC
  have p43 : At e s43 43 := (p42.flags _).next
  have w42 := quietStep (i := ⟨42,by decide⟩) ha p42.frame p42.pc rfl rfl
    (show eval a.preset e.prog 42 s42 = s43 from cmpStep _ _ 13 11) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 43 s43 =
      if table m a ≤ entries m a * 4 then s43.advancePC else s43.setPC (s43.pc+116) := by
    apply branchSmall (x := (entries m a * 4)) (y := (table m a)) _ _ 116 (byteCountLt ..) (Nat.lt_trans (tableLt ..) (by decide))
    change (AddWithCarry64 (get s42 13) (~~~(get s42 11 : Word)) true).2 = _
    simp (config := {decide := true}) only [s42,s41,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12,r14]
    rw [addrPlus,addrPlus,show entries m a + entries m a + (entries m a + entries m a) = entries m a * 4 by omega]
  by_cases h11 : table m a ≤ entries m a * 4
  case neg =>
    rw [ite_eq_right h11] at sem
    have w43 := quietStep (i := ⟨43,by decide⟩) ha p43.frame p43.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s43.setPC (s43.pc+116)
    have p72 : At e s72 72 := p43.forward 116 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject11 h7 h11,p72⟩⟩
    rw [trace11,ite_eq_right h11,List.append_nil]
    exact (fragmentAppend w40 (fragmentAppend w41 (fragmentAppend w42 w43)))
  rw [ite_eq_left h11] at sem
  let s44 := s43.advancePC
  have p44 : At e s44 44 := p43.next
  have w43 := quietStep (i := ⟨43,by decide⟩) ha p43.frame p43.pc rfl rfl sem ⟨rfl,rfl⟩
  have next1 : get s44 1 = addr a.query := by
    simp (config := {decide := true}) only [s44,s43,s42,s41,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12,r14] <;> rfl
  have next9 : get s44 9 = addr (extent m a) := by
    simp (config := {decide := true}) only [s44,s43,s42,s41,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12,r14] <;> rfl
  have next10 : get s44 10 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s44,s43,s42,s41,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12,r14] <;> rfl
  have next12 : get s44 12 = addr (base m a) := by
    simp (config := {decide := true}) only [s44,s43,s42,s41,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12,r14] <;> rfl
  have next14 : get s44 14 = addr (entries m a) := by
    simp (config := {decide := true}) only [s44,s43,s42,s41,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12,r14] <;> rfl
  obtain ⟨t,post,res⟩ := run12 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 p44 next1 next9 next10 next12 next14
  refine ⟨t,?_,res⟩
  rw [trace11,ite_eq_left h11]
  exact fragmentAppend (fragmentAppend w40 (fragmentAppend w41 (fragmentAppend w42 w43))) post

theorem run10 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a)
    {s38 : State} (p38 : At e s38 38)
    (r1 : get s38 1 = addr a.query)
    (r9 : get s38 9 = addr (extent m a))
    (r10 : get s38 10 = addr (listPos m a))
    (r11 : get s38 11 = addr (table m a))
    (r12 : get s38 12 = addr (base m a)) :
    ∃ t, Fragment e s38 t (trace10 e m a) ∧ Outcome e m a t := by
  let s39 := (put s38 14 (get s38 11 >>> (2:Nat))).advancePC
  have p39 : At e s39 39 := (p38.write (d := 14) (by decide) _).next
  have w38 := quietStep (i := ⟨38,by decide⟩) ha p38.frame p38.pc rfl rfl
    (show eval a.preset e.prog 38 s38 = s39 from shrinkStep ..) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 39 s39 =
      if entries m a ≠ 0 then s39.advancePC else s39.setPC (s39.pc+132) := by
    apply zeroBranch (k := 14) (x := (entries m a)) _ _ 132 (Nat.lt_trans (entriesLt ..) (by decide))
    simp (config := {decide := true}) only [s39,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12]
    exact quarter ..
  by_cases h10 : entries m a ≠ 0
  case neg =>
    rw [ite_eq_right h10] at sem
    have w39 := quietStep (i := ⟨39,by decide⟩) ha p39.frame p39.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s39.setPC (s39.pc+132)
    have p72 : At e s72 72 := p39.forward 132 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject10 h7 h10,p72⟩⟩
    rw [trace10,ite_eq_right h10,List.append_nil]
    exact (fragmentAppend w38 w39)
  rw [ite_eq_left h10] at sem
  let s40 := s39.advancePC
  have p40 : At e s40 40 := p39.next
  have w39 := quietStep (i := ⟨39,by decide⟩) ha p39.frame p39.pc rfl rfl sem ⟨rfl,rfl⟩
  have next1 : get s40 1 = addr a.query := by
    simp (config := {decide := true}) only [s40,s39,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12] <;> rfl
  have next9 : get s40 9 = addr (extent m a) := by
    simp (config := {decide := true}) only [s40,s39,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12] <;> rfl
  have next10 : get s40 10 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s40,s39,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12] <;> rfl
  have next11 : get s40 11 = addr (table m a) := by
    simp (config := {decide := true}) only [s40,s39,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12] <;> rfl
  have next12 : get s40 12 = addr (base m a) := by
    simp (config := {decide := true}) only [s40,s39,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12] <;> rfl
  have next14 : get s40 14 = addr (entries m a) := by
    simp (config := {decide := true}) only [s40,s39,getNext,getPutSame,getPutOther,getFlags,getPc,r1,r9,r10,r11,r12]
    exact quarter ..
  obtain ⟨t,post,res⟩ := run11 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 p40 next1 next9 next10 next11 next12 next14
  refine ⟨t,?_,res⟩
  rw [trace10,ite_eq_left h10]
  exact fragmentAppend (fragmentAppend w38 w39) post

theorem run9 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0) (h8 : 4 ≤ extent m a)
    {s34 : State} (p34 : At e s34 34)
    (r0 : get s34 0 = addr a.view)
    (r1 : get s34 1 = addr a.query)
    (r9 : get s34 9 = addr (extent m a))
    (r10 : get s34 10 = addr (listPos m a)) :
    ∃ t, Fragment e s34 t (trace9 e m a) ∧ Outcome e m a t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  let s35 := (put s34 12 (get s34 0 + get s34 10)).advancePC
  have p35 : At e s35 35 := (p34.write (d := 12) (by decide) _).next
  have w34 := quietStep (i := ⟨34,by decide⟩) ha p34.frame p34.pc rfl rfl
    (show eval a.preset e.prog 34 s34 = s35 from plusStep _ _ 12 0 10) ⟨rfl,rfl⟩
  let s36 := (put s35 11 (addr (offset m (base m a)))).advancePC
  have p36 : At e s36 36 := (p35.write (d := 11) (by decide) _).next
  have loc35 : get s35 12 + addr 0 = addr (base m a) := by
    simp (config := {decide := true}) only [s35,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  have w35 := read32Step (i := ⟨35,by decide⟩) ha p35 11 (addr 0) (base m a) loc35 rfl
    (fun _ hj => readTable he hdr h8 hj)
  let s37 := (s36.setPState (AddWithCarry64 (get s36 9) (~~~(get s36 11 : Word)) true).2).advancePC
  have p37 : At e s37 37 := (p36.flags _).next
  have w36 := quietStep (i := ⟨36,by decide⟩) ha p36.frame p36.pc rfl rfl
    (show eval a.preset e.prog 36 s36 = s37 from cmpStep _ _ 9 11) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 37 s37 =
      if table m a ≤ extent m a then s37.advancePC else s37.setPC (s37.pc+140) := by
    apply branchSmall (x := (extent m a)) (y := (table m a)) _ _ 140 (extentLt ..) (Nat.lt_trans (tableLt ..) (by decide))
    change (AddWithCarry64 (get s36 9) (~~~(get s36 11 : Word)) true).2 = _
    simp (config := {decide := true}) only [s36,s35,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  by_cases h9 : table m a ≤ extent m a
  case neg =>
    rw [ite_eq_right h9] at sem
    have w37 := quietStep (i := ⟨37,by decide⟩) ha p37.frame p37.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s37.setPC (s37.pc+140)
    have p72 : At e s72 72 := p37.forward 140 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject9 h7 h9,p72⟩⟩
    rw [trace9,ite_eq_right h9,List.append_nil]
    exact (fragmentAppend w34 (fragmentAppend w35 (fragmentAppend w36 w37)))
  rw [ite_eq_left h9] at sem
  let s38 := s37.advancePC
  have p38 : At e s38 38 := p37.next
  have w37 := quietStep (i := ⟨37,by decide⟩) ha p37.frame p37.pc rfl rfl sem ⟨rfl,rfl⟩
  have next1 : get s38 1 = addr a.query := by
    simp (config := {decide := true}) only [s38,s37,s36,s35,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next9 : get s38 9 = addr (extent m a) := by
    simp (config := {decide := true}) only [s38,s37,s36,s35,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next10 : get s38 10 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s38,s37,s36,s35,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next11 : get s38 11 = addr (table m a) := by
    simp (config := {decide := true}) only [s38,s37,s36,s35,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next12 : get s38 12 = addr (base m a) := by
    simp (config := {decide := true}) only [s38,s37,s36,s35,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10]
    exact addrPlus ..
  obtain ⟨t,post,res⟩ := run10 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 p38 next1 next9 next10 next11 next12
  refine ⟨t,?_,res⟩
  rw [trace9,ite_eq_left h9]
  exact fragmentAppend (fragmentAppend w34 (fragmentAppend w35 (fragmentAppend w36 w37))) post

theorem run8 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
    {s32 : State} (p32 : At e s32 32)
    (r0 : get s32 0 = addr a.view)
    (r1 : get s32 1 = addr a.query)
    (r9 : get s32 9 = addr (extent m a))
    (r10 : get s32 10 = addr (listPos m a)) :
    ∃ t, Fragment e s32 t (trace8 e m a) ∧ Outcome e m a t := by
  let s33 := (s32.setPState (AddWithCarry64 (get s32 9) (~~~(4 : Word)) true).2).advancePC
  have p33 : At e s33 33 := (p32.flags _).next
  have w32 := quietStep (i := ⟨32,by decide⟩) ha p32.frame p32.pc rfl rfl
    (show eval a.preset e.prog 32 s32 = s33 from checkStep _ _ 4) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 33 s33 =
      if 4 ≤ extent m a then s33.advancePC else s33.setPC (s33.pc+156) := by
    apply branchSmall (x := (extent m a)) (y := 4) _ _ 156 (extentLt ..) (by decide)
    change (AddWithCarry64 (get s32 9) (~~~(4 : Word)) true).2 = _
    simp (config := {decide := true}) only [getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  by_cases h8 : 4 ≤ extent m a
  case neg =>
    rw [ite_eq_right h8] at sem
    have w33 := quietStep (i := ⟨33,by decide⟩) ha p33.frame p33.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s33.setPC (s33.pc+156)
    have p72 : At e s72 72 := p33.forward 156 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject8 h7 h8,p72⟩⟩
    rw [trace8,ite_eq_right h8,List.append_nil]
    exact (fragmentAppend w32 w33)
  rw [ite_eq_left h8] at sem
  let s34 := s33.advancePC
  have p34 : At e s34 34 := p33.next
  have w33 := quietStep (i := ⟨33,by decide⟩) ha p33.frame p33.pc rfl rfl sem ⟨rfl,rfl⟩
  have next0 : get s34 0 = addr a.view := by
    simp (config := {decide := true}) only [s34,s33,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next1 : get s34 1 = addr a.query := by
    simp (config := {decide := true}) only [s34,s33,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next9 : get s34 9 = addr (extent m a) := by
    simp (config := {decide := true}) only [s34,s33,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next10 : get s34 10 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s34,s33,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  obtain ⟨t,post,res⟩ := run9 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 p34 next0 next1 next9 next10
  refine ⟨t,?_,res⟩
  rw [trace8,ite_eq_left h8]
  exact fragmentAppend (fragmentAppend w32 w33) post

theorem run7 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a)
    {s29 : State} (p29 : At e s29 29)
    (r0 : get s29 0 = addr a.view)
    (r1 : get s29 1 = addr a.query)
    (r10 : get s29 10 = addr (bodyPos m a))
    (r11 : get s29 11 = addr (limit m a))
    (r14 : get s29 14 = addr (first m a)) :
    ∃ t, Fragment e s29 t (trace7 e m a) ∧ Outcome e m a t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  let s30 := (put s29 9 (get s29 11 - get s29 14)).advancePC
  have p30 : At e s30 30 := (p29.write (d := 9) (by decide) _).next
  have w29 := quietStep (i := ⟨29,by decide⟩) ha p29.frame p29.pc rfl rfl
    (show eval a.preset e.prog 29 s29 = s30 from minusStep _ _ 9 11 14) ⟨rfl,rfl⟩
  let s31 := (put s30 10 (get s30 10 + get s30 14)).advancePC
  have p31 : At e s31 31 := (p30.write (d := 10) (by decide) _).next
  have w30 := quietStep (i := ⟨30,by decide⟩) ha p30.frame p30.pc rfl rfl
    (show eval a.preset e.prog 30 s30 = s31 from plusStep _ _ 10 10 14) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 31 s31 =
      if extent m a ≠ 0 then s31.advancePC else s31.setPC (s31.pc+132) := by
    apply zeroBranch (k := 9) (x := (extent m a)) _ _ 132 (extentLt ..)
    simp (config := {decide := true}) only [s31,s30,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r10,r11,r14]
    exact diff (Nat.lt_trans (offsetLt ..) (by decide)) h5
  by_cases h7 : extent m a ≠ 0
  case neg =>
    rw [ite_eq_right h7] at sem
    have w31 := quietStep (i := ⟨31,by decide⟩) ha p31.frame p31.pc rfl rfl sem ⟨rfl,rfl⟩
    let s64 := s31.setPC (s31.pc+132)
    have p64 : At e s64 64 := p31.forward 132 (by decide)
    let s65 := (put s64 14 (0)).advancePC
    have p65 : At e s65 65 := (p64.write (d := 14) (by decide) _).next
    have w64 := quietStep (i := ⟨64,by decide⟩) ha p64.frame p64.pc rfl rfl
      (show eval a.preset e.prog 64 s64 = s65 from movZStep _ _ 14 0) ⟨rfl,rfl⟩
    let s66 := (put s65 10 (0)).advancePC
    have p66 : At e s66 66 := (p65.write (d := 10) (by decide) _).next
    have w65 := quietStep (i := ⟨65,by decide⟩) ha p65.frame p65.pc rfl rfl
      (show eval a.preset e.prog 65 s65 = s66 from movZStep _ _ 10 0) ⟨rfl,rfl⟩
    let s67 := (put s66 9 (0)).advancePC
    have p67 : At e s67 67 := (p66.write (d := 9) (by decide) _).next
    have w66 := quietStep (i := ⟨66,by decide⟩) ha p66.frame p66.pc rfl rfl
      (show eval a.preset e.prog 66 s66 = s67 from movZStep _ _ 9 0) ⟨rfl,rfl⟩
    refine ⟨s67,?_,Or.inl ⟨⟨hdr,Or.inl (Decidable.of_not_not h7)⟩,p67,?_,?_,?_⟩⟩
    · rw [trace7,ite_eq_right h7]
      exact fragmentAppend (fragmentAppend w29 (fragmentAppend w30 w31)) (fragmentAppend w64 (fragmentAppend w65 w66))
    · simp (config := {decide := true}) only [s67,s66,s65,s64,s31,s30,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r10,
        r11,r14] <;> simp [position,length,total,show extent m a = 0 from Decidable.of_not_not h7,addr]
    · simp (config := {decide := true}) only [s67,s66,s65,s64,s31,s30,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r10,
        r11,r14] <;> simp [position,length,total,show extent m a = 0 from Decidable.of_not_not h7,addr]
    · simp (config := {decide := true}) only [s67,s66,s65,s64,s31,s30,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r10,
        r11,r14] <;> simp [position,length,total,show extent m a = 0 from Decidable.of_not_not h7,addr]
  rw [ite_eq_left h7] at sem
  let s32 := s31.advancePC
  have p32 : At e s32 32 := p31.next
  have w31 := quietStep (i := ⟨31,by decide⟩) ha p31.frame p31.pc rfl rfl sem ⟨rfl,rfl⟩
  have next0 : get s32 0 = addr a.view := by
    simp (config := {decide := true}) only [s32,s31,s30,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r10,r11,r14] <;> rfl
  have next1 : get s32 1 = addr a.query := by
    simp (config := {decide := true}) only [s32,s31,s30,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r10,r11,r14] <;> rfl
  have next9 : get s32 9 = addr (extent m a) := by
    simp (config := {decide := true}) only [s32,s31,s30,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r10,r11,r14]
    exact diff (Nat.lt_trans (offsetLt ..) (by decide)) h5
  have next10 : get s32 10 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s32,s31,s30,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r10,r11,r14]
    exact addrPlus ..
  obtain ⟨t,post,res⟩ := run8 he ha h0 h1 h2 h3 h4 h5 h6 h7 p32 next0 next1 next9 next10
  refine ⟨t,?_,res⟩
  rw [trace7,ite_eq_left h7]
  exact fragmentAppend (fragmentAppend w29 (fragmentAppend w30 w31)) post

theorem run6 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a)
    {s27 : State} (p27 : At e s27 27)
    (r0 : get s27 0 = addr a.view)
    (r1 : get s27 1 = addr a.query)
    (r9 : get s27 9 = addr (bodyLen m a))
    (r10 : get s27 10 = addr (bodyPos m a))
    (r11 : get s27 11 = addr (limit m a))
    (r14 : get s27 14 = addr (first m a)) :
    ∃ t, Fragment e s27 t (trace6 e m a) ∧ Outcome e m a t := by
  let s28 := (s27.setPState (AddWithCarry64 (get s27 9) (~~~(get s27 11 : Word)) true).2).advancePC
  have p28 : At e s28 28 := (p27.flags _).next
  have w27 := quietStep (i := ⟨27,by decide⟩) ha p27.frame p27.pc rfl rfl
    (show eval a.preset e.prog 27 s27 = s28 from cmpStep _ _ 9 11) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 28 s28 =
      if limit m a ≤ bodyLen m a then s28.advancePC else s28.setPC (s28.pc+176) := by
    apply branchSmall (x := (bodyLen m a)) (y := (limit m a)) _ _ 176 (bodyLt ..) (Nat.lt_trans (offsetLt ..) (by decide))
    change (AddWithCarry64 (get s27 9) (~~~(get s27 11 : Word)) true).2 = _
    simp (config := {decide := true}) only [getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11,r14] <;> rfl
  by_cases h6 : limit m a ≤ bodyLen m a
  case neg =>
    rw [ite_eq_right h6] at sem
    have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s28.setPC (s28.pc+176)
    have p72 : At e s72 72 := p28.forward 176 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject6 h6,p72⟩⟩
    rw [trace6,ite_eq_right h6,List.append_nil]
    exact (fragmentAppend w27 w28)
  rw [ite_eq_left h6] at sem
  let s29 := s28.advancePC
  have p29 : At e s29 29 := p28.next
  have w28 := quietStep (i := ⟨28,by decide⟩) ha p28.frame p28.pc rfl rfl sem ⟨rfl,rfl⟩
  have next0 : get s29 0 = addr a.view := by
    simp (config := {decide := true}) only [s29,s28,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11,r14] <;> rfl
  have next1 : get s29 1 = addr a.query := by
    simp (config := {decide := true}) only [s29,s28,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11,r14] <;> rfl
  have next10 : get s29 10 = addr (bodyPos m a) := by
    simp (config := {decide := true}) only [s29,s28,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11,r14] <;> rfl
  have next11 : get s29 11 = addr (limit m a) := by
    simp (config := {decide := true}) only [s29,s28,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11,r14] <;> rfl
  have next14 : get s29 14 = addr (first m a) := by
    simp (config := {decide := true}) only [s29,s28,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11,r14] <;> rfl
  obtain ⟨t,post,res⟩ := run7 he ha h0 h1 h2 h3 h4 h5 h6 p29 next0 next1 next10 next11 next14
  refine ⟨t,?_,res⟩
  rw [trace6,ite_eq_left h6]
  exact fragmentAppend (fragmentAppend w27 w28) post

theorem run5 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a) (h4 : 216 ≤ bodyLen m a)
    {s20 : State} (p20 : At e s20 20)
    (r0 : get s20 0 = addr a.view)
    (r1 : get s20 1 = addr a.query)
    (r9 : get s20 9 = addr (bodyLen m a))
    (r10 : get s20 10 = addr (bodyPos m a)) :
    ∃ t, Fragment e s20 t (trace5 e m a) ∧ Outcome e m a t := by
  let s21 := (put s20 13 (addr (u64At m (a.query+0)))).advancePC
  have p21 : At e s21 21 := (p20.write (d := 13) (by decide) _).next
  have w20 : Fragment e s20 s21 [readEvent e 20 (a.query+0)] :=
    queryWordStep (i := ⟨20,by decide⟩) ha p20 (by simp (config := {decide := true}) only [getNext,getPutSame,getPutOther,
        getFlags,getPc,r0,r1,r9,r10]) rfl
      (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readQuery he (d := 0) (by decide) hj)))
  let s22 := (put s21 12 (get s21 0 + get s21 10)).advancePC
  have p22 : At e s22 22 := (p21.write (d := 12) (by decide) _).next
  have w21 := quietStep (i := ⟨21,by decide⟩) ha p21.frame p21.pc rfl rfl
    (show eval a.preset e.prog 21 s21 = s22 from plusStep _ _ 12 0 10) ⟨rfl,rfl⟩
  let s23 := (put s22 12 (get s22 12 + get s22 13)).advancePC
  have p23 : At e s23 23 := (p22.write (d := 12) (by decide) _).next
  have w22 := quietStep (i := ⟨22,by decide⟩) ha p22.frame p22.pc rfl rfl
    (show eval a.preset e.prog 22 s22 = s23 from plusStep _ _ 12 12 13) ⟨rfl,rfl⟩
  let s24 := (put s23 14 (addr (offset m (directory m a+204)))).advancePC
  have p24 : At e s24 24 := (p23.write (d := 14) (by decide) _).next
  have loc23 : get s23 12 + addr 204 = addr (directory m a+204) := by
    simp (config := {decide := true}) only [s23,s22,s21,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  have w23 := read32Step (i := ⟨23,by decide⟩) ha p23 14 (addr 204) (directory m a+204) loc23 rfl
    (fun _ hj => readField he h4 (d := 204) (by decide) hj)
  let s25 := (put s24 11 (addr (offset m (directory m a+208)))).advancePC
  have p25 : At e s25 25 := (p24.write (d := 11) (by decide) _).next
  have loc24 : get s24 12 + addr 208 = addr (directory m a+208) := by
    simp (config := {decide := true}) only [s24,s23,s22,s21,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  have w24 := read32Step (i := ⟨24,by decide⟩) ha p24 11 (addr 208) (directory m a+208) loc24 rfl
    (fun _ hj => readField he h4 (d := 208) (by decide) hj)
  let s26 := (s25.setPState (AddWithCarry64 (get s25 11) (~~~(get s25 14 : Word)) true).2).advancePC
  have p26 : At e s26 26 := (p25.flags _).next
  have w25 := quietStep (i := ⟨25,by decide⟩) ha p25.frame p25.pc rfl rfl
    (show eval a.preset e.prog 25 s25 = s26 from cmpStep _ _ 11 14) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 26 s26 =
      if first m a ≤ limit m a then s26.advancePC else s26.setPC (s26.pc+184) := by
    apply branchSmall (x := (limit m a)) (y := (first m a)) _ _ 184 (Nat.lt_trans (offsetLt ..) (by decide)) (Nat.lt_trans (offsetLt ..) (by decide))
    change (AddWithCarry64 (get s25 11) (~~~(get s25 14 : Word)) true).2 = _
    simp (config := {decide := true}) only [s25,s24,s23,s22,s21,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  by_cases h5 : first m a ≤ limit m a
  case neg =>
    rw [ite_eq_right h5] at sem
    have w26 := quietStep (i := ⟨26,by decide⟩) ha p26.frame p26.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s26.setPC (s26.pc+184)
    have p72 : At e s72 72 := p26.forward 184 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject5 h5,p72⟩⟩
    rw [trace5,ite_eq_right h5,List.append_nil]
    exact (fragmentAppend w20 (fragmentAppend w21 (fragmentAppend w22 (fragmentAppend w23 (fragmentAppend w24 (fragmentAppend w25 w26))))))
  rw [ite_eq_left h5] at sem
  let s27 := s26.advancePC
  have p27 : At e s27 27 := p26.next
  have w26 := quietStep (i := ⟨26,by decide⟩) ha p26.frame p26.pc rfl rfl sem ⟨rfl,rfl⟩
  have next0 : get s27 0 = addr a.view := by
    simp (config := {decide := true}) only [s27,s26,s25,s24,s23,s22,s21,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next1 : get s27 1 = addr a.query := by
    simp (config := {decide := true}) only [s27,s26,s25,s24,s23,s22,s21,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next9 : get s27 9 = addr (bodyLen m a) := by
    simp (config := {decide := true}) only [s27,s26,s25,s24,s23,s22,s21,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next10 : get s27 10 = addr (bodyPos m a) := by
    simp (config := {decide := true}) only [s27,s26,s25,s24,s23,s22,s21,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next11 : get s27 11 = addr (limit m a) := by
    simp (config := {decide := true}) only [s27,s26,s25,s24,s23,s22,s21,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next14 : get s27 14 = addr (first m a) := by
    simp (config := {decide := true}) only [s27,s26,s25,s24,s23,s22,s21,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  obtain ⟨t,post,res⟩ := run6 he ha h0 h1 h2 h3 h4 h5 p27 next0 next1 next9 next10 next11 next14
  refine ⟨t,?_,res⟩
  rw [trace5,ite_eq_left h5]
  exact fragmentAppend (fragmentAppend w20 (fragmentAppend w21 (fragmentAppend w22 (fragmentAppend w23
      (fragmentAppend w24 (fragmentAppend w25 w26)))))) post

theorem run4 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
    {s16 : State} (p16 : At e s16 16)
    (r0 : get s16 0 = addr a.view)
    (r1 : get s16 1 = addr a.query)
    (r9 : get s16 9 = addr (rest m a))
    (r10 : get s16 10 = addr (msgPos m a))
    (r11 : get s16 11 = addr (inner m a)) :
    ∃ t, Fragment e s16 t (trace4 e m a) ∧ Outcome e m a t := by
  let s17 := (put s16 10 (get s16 10 + get s16 11)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 10) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval a.preset e.prog 16 s16 = s17 from plusStep _ _ 10 10 11) ⟨rfl,rfl⟩
  let s18 := (put s17 9 (get s17 9 - get s17 11)).advancePC
  have p18 : At e s18 18 := (p17.write (d := 9) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval a.preset e.prog 17 s17 = s18 from minusStep _ _ 9 9 11) ⟨rfl,rfl⟩
  let s19 := (s18.setPState (AddWithCarry64 (get s18 9) (~~~(216 : Word)) true).2).advancePC
  have p19 : At e s19 19 := (p18.flags _).next
  have w18 := quietStep (i := ⟨18,by decide⟩) ha p18.frame p18.pc rfl rfl
    (show eval a.preset e.prog 18 s18 = s19 from checkStep _ _ 216) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 19 s19 =
      if 216 ≤ bodyLen m a then s19.advancePC else s19.setPC (s19.pc+212) := by
    apply branchSmall (x := (bodyLen m a)) (y := 216) _ _ 212 (bodyLt ..) (by decide)
    change (AddWithCarry64 (get s18 9) (~~~(216 : Word)) true).2 = _
    simp (config := {decide := true}) only [s18,s17,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11]
    rw [diff (restLt ..) h3] <;> rfl
  by_cases h4 : 216 ≤ bodyLen m a
  case neg =>
    rw [ite_eq_right h4] at sem
    have w19 := quietStep (i := ⟨19,by decide⟩) ha p19.frame p19.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s19.setPC (s19.pc+212)
    have p72 : At e s72 72 := p19.forward 212 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject4 h4,p72⟩⟩
    rw [trace4,ite_eq_right h4,List.append_nil]
    exact (fragmentAppend w16 (fragmentAppend w17 (fragmentAppend w18 w19)))
  rw [ite_eq_left h4] at sem
  let s20 := s19.advancePC
  have p20 : At e s20 20 := p19.next
  have w19 := quietStep (i := ⟨19,by decide⟩) ha p19.frame p19.pc rfl rfl sem ⟨rfl,rfl⟩
  have next0 : get s20 0 = addr a.view := by
    simp (config := {decide := true}) only [s20,s19,s18,s17,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11] <;> rfl
  have next1 : get s20 1 = addr a.query := by
    simp (config := {decide := true}) only [s20,s19,s18,s17,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11] <;> rfl
  have next9 : get s20 9 = addr (bodyLen m a) := by
    simp (config := {decide := true}) only [s20,s19,s18,s17,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11]
    exact diff (restLt ..) h3
  have next10 : get s20 10 = addr (bodyPos m a) := by
    simp (config := {decide := true}) only [s20,s19,s18,s17,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11]
    exact addrPlus ..
  obtain ⟨t,post,res⟩ := run5 he ha h0 h1 h2 h3 h4 p20 next0 next1 next9 next10
  refine ⟨t,?_,res⟩
  rw [trace4,ite_eq_left h4]
  exact fragmentAppend (fragmentAppend w16 (fragmentAppend w17 (fragmentAppend w18 w19))) post

theorem run3 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a)
    {s11 : State} (p11 : At e s11 11)
    (r0 : get s11 0 = addr a.view)
    (r1 : get s11 1 = addr a.query)
    (r9 : get s11 9 = addr (rest m a))
    (r10 : get s11 10 = addr (start m a))
    (r11 : get s11 11 = addr (message m a)) :
    ∃ t, Fragment e s11 t (trace3 e m a) ∧ Outcome e m a t := by
  let s12 := (put s11 10 (get s11 10 + get s11 11)).advancePC
  have p12 : At e s12 12 := (p11.write (d := 10) (by decide) _).next
  have w11 := quietStep (i := ⟨11,by decide⟩) ha p11.frame p11.pc rfl rfl
    (show eval a.preset e.prog 11 s11 = s12 from plusStep _ _ 10 10 11) ⟨rfl,rfl⟩
  let s13 := (put s12 12 (get s12 0 + get s12 10)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 12) (by decide) _).next
  have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl
    (show eval a.preset e.prog 12 s12 = s13 from plusStep _ _ 12 0 10) ⟨rfl,rfl⟩
  let s14 := (put s13 11 (addr (offset m (a.view+msgPos m a+80)))).advancePC
  have p14 : At e s14 14 := (p13.write (d := 11) (by decide) _).next
  have loc13 : get s13 12 + addr 80 = addr (a.view+msgPos m a+80) := by
    simp (config := {decide := true}) only [s13,s12,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  have w13 := read32Step (i := ⟨13,by decide⟩) ha p13 11 (addr 80) (a.view+msgPos m a+80) loc13 rfl
    (fun _ hj => readInner he h2 hj)
  let s15 := (s14.setPState (AddWithCarry64 (get s14 9) (~~~(get s14 11 : Word)) true).2).advancePC
  have p15 : At e s15 15 := (p14.flags _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval a.preset e.prog 14 s14 = s15 from cmpStep _ _ 9 11) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 15 s15 =
      if inner m a ≤ rest m a then s15.advancePC else s15.setPC (s15.pc+228) := by
    apply branchSmall (x := (rest m a)) (y := (inner m a)) _ _ 228 (restLt ..) (Nat.lt_trans (offsetLt ..) (by decide))
    change (AddWithCarry64 (get s14 9) (~~~(get s14 11 : Word)) true).2 = _
    simp (config := {decide := true}) only [s14,s13,s12,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11] <;> rfl
  by_cases h3 : inner m a ≤ rest m a
  case neg =>
    rw [ite_eq_right h3] at sem
    have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s15.setPC (s15.pc+228)
    have p72 : At e s72 72 := p15.forward 228 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject3 h3,p72⟩⟩
    rw [trace3,ite_eq_right h3,List.append_nil]
    exact (fragmentAppend w11 (fragmentAppend w12 (fragmentAppend w13 (fragmentAppend w14 w15))))
  rw [ite_eq_left h3] at sem
  let s16 := s15.advancePC
  have p16 : At e s16 16 := p15.next
  have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl sem ⟨rfl,rfl⟩
  have next0 : get s16 0 = addr a.view := by
    simp (config := {decide := true}) only [s16,s15,s14,s13,s12,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11] <;> rfl
  have next1 : get s16 1 = addr a.query := by
    simp (config := {decide := true}) only [s16,s15,s14,s13,s12,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11] <;> rfl
  have next9 : get s16 9 = addr (rest m a) := by
    simp (config := {decide := true}) only [s16,s15,s14,s13,s12,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11] <;> rfl
  have next10 : get s16 10 = addr (msgPos m a) := by
    simp (config := {decide := true}) only [s16,s15,s14,s13,s12,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11]
    exact addrPlus ..
  have next11 : get s16 11 = addr (inner m a) := by
    simp (config := {decide := true}) only [s16,s15,s14,s13,s12,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11] <;> rfl
  obtain ⟨t,post,res⟩ := run4 he ha h0 h1 h2 h3 p16 next0 next1 next9 next10 next11
  refine ⟨t,?_,res⟩
  rw [trace3,ite_eq_left h3]
  exact fragmentAppend (fragmentAppend w11 (fragmentAppend w12 (fragmentAppend w13 (fragmentAppend w14 w15)))) post

theorem run2 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a)
    {s8 : State} (p8 : At e s8 8)
    (r0 : get s8 0 = addr a.view)
    (r1 : get s8 1 = addr a.query)
    (r9 : get s8 9 = addr (count m a))
    (r10 : get s8 10 = addr (start m a))
    (r11 : get s8 11 = addr (message m a)) :
    ∃ t, Fragment e s8 t (trace2 e m a) ∧ Outcome e m a t := by
  let s9 := (put s8 9 (get s8 9 - get s8 11)).advancePC
  have p9 : At e s9 9 := (p8.write (d := 9) (by decide) _).next
  have w8 := quietStep (i := ⟨8,by decide⟩) ha p8.frame p8.pc rfl rfl
    (show eval a.preset e.prog 8 s8 = s9 from minusStep _ _ 9 9 11) ⟨rfl,rfl⟩
  let s10 := (s9.setPState (AddWithCarry64 (get s9 9) (~~~(88 : Word)) true).2).advancePC
  have p10 : At e s10 10 := (p9.flags _).next
  have w9 := quietStep (i := ⟨9,by decide⟩) ha p9.frame p9.pc rfl rfl
    (show eval a.preset e.prog 9 s9 = s10 from checkStep _ _ 88) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 10 s10 =
      if 88 ≤ rest m a then s10.advancePC else s10.setPC (s10.pc+248) := by
    apply branchSmall (x := (rest m a)) (y := 88) _ _ 248 (restLt ..) (by decide)
    change (AddWithCarry64 (get s9 9) (~~~(88 : Word)) true).2 = _
    simp (config := {decide := true}) only [s9,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11]
    rw [diff (countLt ..) h1] <;> rfl
  by_cases h2 : 88 ≤ rest m a
  case neg =>
    rw [ite_eq_right h2] at sem
    have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s10.setPC (s10.pc+248)
    have p72 : At e s72 72 := p10.forward 248 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject2 h2,p72⟩⟩
    rw [trace2,ite_eq_right h2,List.append_nil]
    exact (fragmentAppend w8 (fragmentAppend w9 w10))
  rw [ite_eq_left h2] at sem
  let s11 := s10.advancePC
  have p11 : At e s11 11 := p10.next
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl sem ⟨rfl,rfl⟩
  have next0 : get s11 0 = addr a.view := by
    simp (config := {decide := true}) only [s11,s10,s9,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11] <;> rfl
  have next1 : get s11 1 = addr a.query := by
    simp (config := {decide := true}) only [s11,s10,s9,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11] <;> rfl
  have next9 : get s11 9 = addr (rest m a) := by
    simp (config := {decide := true}) only [s11,s10,s9,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11]
    exact diff (countLt ..) h1
  have next10 : get s11 10 = addr (start m a) := by
    simp (config := {decide := true}) only [s11,s10,s9,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11] <;> rfl
  have next11 : get s11 11 = addr (message m a) := by
    simp (config := {decide := true}) only [s11,s10,s9,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10,r11] <;> rfl
  obtain ⟨t,post,res⟩ := run3 he ha h0 h1 h2 p11 next0 next1 next9 next10 next11
  refine ⟨t,?_,res⟩
  rw [trace2,ite_eq_left h2]
  exact fragmentAppend (fragmentAppend w8 (fragmentAppend w9 w10)) post

theorem run1 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a)
    {s4 : State} (p4 : At e s4 4)
    (r0 : get s4 0 = addr a.view)
    (r1 : get s4 1 = addr a.query)
    (r9 : get s4 9 = addr (count m a))
    (r10 : get s4 10 = addr (start m a)) :
    ∃ t, Fragment e s4 t (trace1 e m a) ∧ Outcome e m a t := by
  let s5 := (put s4 12 (get s4 0 + get s4 10)).advancePC
  have p5 : At e s5 5 := (p4.write (d := 12) (by decide) _).next
  have w4 := quietStep (i := ⟨4,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval a.preset e.prog 4 s4 = s5 from plusStep _ _ 12 0 10) ⟨rfl,rfl⟩
  let s6 := (put s5 11 (addr (offset m (payload m a)))).advancePC
  have p6 : At e s6 6 := (p5.write (d := 11) (by decide) _).next
  have loc5 : get s5 12 + addr 0 = addr (payload m a) := by
    simp (config := {decide := true}) only [s5,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  have w5 := read32Step (i := ⟨5,by decide⟩) ha p5 11 (addr 0) (payload m a) loc5 rfl
    (fun _ hj => readMessage he (by omega) hj)
  let s7 := (s6.setPState (AddWithCarry64 (get s6 9) (~~~(get s6 11 : Word)) true).2).advancePC
  have p7 : At e s7 7 := (p6.flags _).next
  have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl
    (show eval a.preset e.prog 6 s6 = s7 from cmpStep _ _ 9 11) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 7 s7 =
      if message m a ≤ count m a then s7.advancePC else s7.setPC (s7.pc+260) := by
    apply branchSmall (x := (count m a)) (y := (message m a)) _ _ 260 (countLt ..) (Nat.lt_trans (offsetLt ..) (by decide))
    change (AddWithCarry64 (get s6 9) (~~~(get s6 11 : Word)) true).2 = _
    simp (config := {decide := true}) only [s6,s5,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  by_cases h1 : message m a ≤ count m a
  case neg =>
    rw [ite_eq_right h1] at sem
    have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s7.setPC (s7.pc+260)
    have p72 : At e s72 72 := p7.forward 260 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject1 h1,p72⟩⟩
    rw [trace1,ite_eq_right h1,List.append_nil]
    exact (fragmentAppend w4 (fragmentAppend w5 (fragmentAppend w6 w7)))
  rw [ite_eq_left h1] at sem
  let s8 := s7.advancePC
  have p8 : At e s8 8 := p7.next
  have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl sem ⟨rfl,rfl⟩
  have next0 : get s8 0 = addr a.view := by
    simp (config := {decide := true}) only [s8,s7,s6,s5,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next1 : get s8 1 = addr a.query := by
    simp (config := {decide := true}) only [s8,s7,s6,s5,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next9 : get s8 9 = addr (count m a) := by
    simp (config := {decide := true}) only [s8,s7,s6,s5,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next10 : get s8 10 = addr (start m a) := by
    simp (config := {decide := true}) only [s8,s7,s6,s5,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  have next11 : get s8 11 = addr (message m a) := by
    simp (config := {decide := true}) only [s8,s7,s6,s5,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1,r9,r10] <;> rfl
  obtain ⟨t,post,res⟩ := run2 he ha h0 h1 p8 next0 next1 next9 next10 next11
  refine ⟨t,?_,res⟩
  rw [trace1,ite_eq_left h1]
  exact fragmentAppend (fragmentAppend w4 (fragmentAppend w5 (fragmentAppend w6 w7))) post

theorem run0 (he : Entry m a) (ha : admitted e m a)

    {s0 : State} (p0 : At e s0 0)
    (r0 : get s0 0 = addr a.view)
    (r1 : get s0 1 = addr a.query) :
    ∃ t, Fragment e s0 t (trace0 e m a) ∧ Outcome e m a t := by
  let s1 := (put s0 9 (addr (u64At m (a.view+16)))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 9) (by decide) _).next
  have w0 : Fragment e s0 s1 [readEvent e 0 (a.view+16)] :=
    readWordStep (i := ⟨0,by decide⟩) ha p0 (by simp (config := {decide := true}) only [getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1]) rfl
      (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readHeader he (d := 16) (by decide) hj)))
  let s2 := (put s1 10 (addr (u64At m (a.view+8)))).advancePC
  have p2 : At e s2 2 := (p1.write (d := 10) (by decide) _).next
  have w1 : Fragment e s1 s2 [readEvent e 1 (a.view+8)] :=
    readWordStep (i := ⟨1,by decide⟩) ha p1 (by simp (config := {decide := true}) only [s1,getNext,getPutSame,getPutOther,
        getFlags,getPc,r0,r1]) rfl
      (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readHeader he (d := 8) (by decide) hj)))
  let s3 := (s2.setPState (AddWithCarry64 (get s2 9) (~~~(184 : Word)) true).2).advancePC
  have p3 : At e s3 3 := (p2.flags _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval a.preset e.prog 2 s2 = s3 from checkStep _ _ 184) ⟨rfl,rfl⟩
  have sem : eval a.preset e.prog 3 s3 =
      if 184 ≤ count m a then s3.advancePC else s3.setPC (s3.pc+276) := by
    apply branchSmall (x := (count m a)) (y := 184) _ _ 276 (countLt ..) (by decide)
    change (AddWithCarry64 (get s2 9) (~~~(184 : Word)) true).2 = _
    simp (config := {decide := true}) only [s2,s1,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1] <;> rfl
  by_cases h0 : 184 ≤ count m a
  case neg =>
    rw [ite_eq_right h0] at sem
    have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl sem ⟨rfl,rfl⟩
    let s72 := s3.setPC (s3.pc+276)
    have p72 : At e s72 72 := p3.forward 276 (by decide)
    refine ⟨s72,?_,Or.inr ⟨reject0 h0,p72⟩⟩
    rw [trace0,ite_eq_right h0,List.append_nil]
    exact (fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 w3)))
  rw [ite_eq_left h0] at sem
  let s4 := s3.advancePC
  have p4 : At e s4 4 := p3.next
  have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl sem ⟨rfl,rfl⟩
  have next0 : get s4 0 = addr a.view := by
    simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1] <;> rfl
  have next1 : get s4 1 = addr a.query := by
    simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1] <;> rfl
  have next9 : get s4 9 = addr (count m a) := by
    simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1] <;> rfl
  have next10 : get s4 10 = addr (start m a) := by
    simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPutSame,getPutOther,getFlags,getPc,r0,r1] <;> rfl
  obtain ⟨t,post,res⟩ := run1 he ha h0 p4 next0 next1 next9 next10
  refine ⟨t,?_,res⟩
  rw [trace0,ite_eq_left h0]
  exact fragmentAppend (fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 w3))) post

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, Fragment e e.state t (prefixTrace e m a) ∧ Outcome e m a t := by
  have p : At e e.state 0 := ⟨CoreFrame.refl _, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  exact run0 he ha p (ha.2.argRegs 0 (by simp [argsList])) (ha.2.argRegs 1 (by simp [argsList]))

end Lantern.Proofs.ARM64.lantern_node_body_item

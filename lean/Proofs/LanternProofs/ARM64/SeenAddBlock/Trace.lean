import LanternProofs.ARM64.SeenAddBlock.Bounds

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}



def machine : Machine Args where
  Env := Contract.Env
  Final := Arm64.State
  admissible e m a := Admit e m a ∧ ∃ l, Layout e a l
  stack := stack
  exec := Exec
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout e a l) → (∃ l, Layout d a l) →
      ∃ l, Layout e a l ∧ Layout d a l




set_option maxHeartbeats 4300000

def Allowed (e : Env) (m : Lantern.Reference.Memory) (a : Args) (x : DataAccess) :=
  ∀ j < x.bytes, stack e (x.address + addr j) ∨
    if x.write then Writable m a (x.address + addr j) else Readable a (x.address + addr j)

theorem input {b : Nat} (iw : InputWord a b) : Allowed e m a ⟨false,addr b,8⟩ := by
  intro j hj
  right
  exact iw.rd _ (addr_within_sub iw.fit (by decide : 0 + 8 ≤ 8) hj)

theorem outputWord {b : Nat} (ow : OutputWord m a b) : Allowed e m a ⟨true,addr b,8⟩ := by
  intro j hj
  right
  exact ow.wr _ (addr_within_sub ow.fit (by decide : 0 + 8 ≤ 8) hj)

theorem permitted (v : Admit e m a) (ent : Entry m a) (p : Ready e m a l s) (x : DataAccess)
    (hx : x ∈ (trace e m a l s).flatMap Event.accesses) : Allowed e m a x := by
  have safe := Lantern.ARM64.RootLookup.safety (child e l s) s.mem.read8 (callee e a) (p.data.entry ent)
  have slot {k : Nat} {b : Bool} (hk : k+8 ≤ 112) : Allowed e m a ⟨b,cell e a k,8⟩ :=
    fun j hj => Or.inl (slotByte e v hk hj)
  simp only [trace,List.flatMap_append,List.mem_append] at hx
  rcases hx with (before|inside)|after
  · revert before
    simp only [preTrace,saveTrace,reserveEvent,row,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,List.append_assoc,false_or]
    intro hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact slot (k:=0) (by decide)
    · exact slot (k:=8) (by decide)
    · exact input ent.pay
    · exact input ent.time
    · exact slot (k:=16) (by decide)
    · exact slot (k:=24) (by decide)
    · exact slot (k:=32) (by decide)
    · exact slot (k:=40) (by decide)
    · exact input (ent.header 40 (by decide) (by decide))
    · exact input (ent.header 48 (by decide) (by decide))
    · exact slot (k:=80) (by decide)
    · exact slot (k:=88) (by decide)
    · exact slot (k:=104) (by decide)
    · exact input (ent.key 0 (by decide) (by decide))
    · exact input (ent.key 8 (by decide) (by decide))
    · exact slot (k:=48) (by decide)
    · exact slot (k:=56) (by decide)
    · exact input (ent.key 16 (by decide) (by decide))
    · exact input (ent.key 24 (by decide) (by decide))
    · exact slot (k:=64) (by decide)
    · exact slot (k:=72) (by decide)
  · have tab : Fits (addr (table a)).toNat (a.count*48) := (p.data.entry ent).tableFit


    have inp (x) (hx : Within (query e a) 48 x) : stack e x := by
      have := room v
      unfold stack
      rw [v.entry.stackBytes]
      unfold query Within at hx
      unfold bound own at *
      omega
    have out (x) (hx : Within (output e a) 8 x) := slotInside v (k:=96) (by decide) x hx
    rcases safe.accesses x inside with rfl|⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
    · intro j hj;left
      change stack e (addr (output e a)+addr j)
      have hw := addr_within_sub p.data.outFits (by decide : 0+8 ≤ 8) hj
      exact out _ hw
    · intro j hj;right
      change Readable a (addr ((addr (table a)).toNat + d) + addr j)
      exact ent.readTable (addr_within_sub tab hd hj)
    · intro j hj;left
      change stack e (addr (query e a+d)+addr j)
      exact inp _ (addr_within_sub p.data.fits hd hj)
  · revert after
    by_cases miss : found m a = missing
    · by_cases ok : a.count < capacity a
      · have hs : sufficient m a := .inr ok
        simp only [tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,dispatchTrace,epilogue,atStep,row,miss,ok,ite_true,ite_false,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,List.append_assoc,false_or]
        intro hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact slot (k:=96) (by decide)
        · exact slot (k:=104) (by decide)
        · exact slot (k:=16) (by decide)
        · exact slot (k:=24) (by decide)
        · exact input (ent.header 40 (by decide) (by decide))
        · exact input (ent.header 48 (by decide) (by decide))
        · exact input (ent.header 96 (by decide) (by decide))
        · exact input (ent.header 40 (by decide) (by decide))
        · exact outputWord (ent.counter miss hs)
        · exact input (ent.key 0 (by decide) (by decide))
        · exact input (ent.key 8 (by decide) (by decide))
        · exact outputWord (ent.target (d:=0) hs (by decide) (by decide) (.inl miss))
        · exact outputWord (ent.target (d:=8) hs (by decide) (by decide) (.inl miss))
        · exact input (ent.key 16 (by decide) (by decide))
        · exact input (ent.key 24 (by decide) (by decide))
        · exact outputWord (ent.target (d:=16) hs (by decide) (by decide) (.inl miss))
        · exact outputWord (ent.target (d:=24) hs (by decide) (by decide) (.inl miss))
        · exact slot (k:=32) (by decide)
        · exact slot (k:=40) (by decide)
        · exact outputWord (ent.target (d:=32) hs (by decide) (by decide) (.inr (by decide)))
        · exact outputWord (ent.target (d:=40) hs (by decide) (by decide) (.inr (by decide)))
        · exact slot (k:=0) (by decide)
        · exact slot (k:=8) (by decide)
      · simp only [tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,dispatchTrace,epilogue,atStep,row,miss,ok,ite_true,ite_false,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,List.append_assoc,false_or]
        intro hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact slot (k:=96) (by decide)
        · exact slot (k:=104) (by decide)
        · exact slot (k:=16) (by decide)
        · exact slot (k:=24) (by decide)
        · exact input (ent.header 40 (by decide) (by decide))
        · exact input (ent.header 48 (by decide) (by decide))
        · exact input (ent.header 96 (by decide) (by decide))
        · exact input (ent.header 40 (by decide) (by decide))
        · exact slot (k:=0) (by decide)
        · exact slot (k:=8) (by decide)
    · have hs : sufficient m a := .inl miss
      simp only [tailTrace,goodTrace,fullTrace,appendTrace,countTrace,limitTrace,copy0Trace,copy2Trace,copy4Trace,dispatchTrace,epilogue,atStep,row,miss,ite_true,ite_false,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,List.append_assoc,false_or]
      intro hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact slot (k:=96) (by decide)
      · exact slot (k:=104) (by decide)
      · exact slot (k:=32) (by decide)
      · exact slot (k:=40) (by decide)
      · exact outputWord (ent.target (d:=32) hs (by decide) (by decide) (.inr (by decide)))
      · exact outputWord (ent.target (d:=40) hs (by decide) (by decide) (.inr (by decide)))
      · exact slot (k:=0) (by decide)
      · exact slot (k:=8) (by decide)

theorem access (v : Admit e m a) (ent : Entry m a) (p : Ready e m a l s)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (trace e m a l s)) :
    if w then Writable m a q else Readable a q := by
  have outside := (List.mem_filter.mp h).2
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases permitted v ent p x hx j (List.mem_range.mp hj) with st|ok
  · unfold addr at st;simp [st] at outside
  exact ok

end Lantern.Proofs.ARM64.SeenAddBlock

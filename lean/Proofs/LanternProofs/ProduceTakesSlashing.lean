import LanternReference.ProduceTakesSlashing

namespace Lantern.Reference.ProduceTakesSlashing
open Lantern.Models
set_option maxHeartbeats 1200000

inductive Encoding where
  | arm
  | amd
  | rv

inductive Touch where
  | quiet
  | src (offset count : Nat)
  | len (offset : Nat)
  | draftWord (offset : Nat)
  | flag

abbrev Row := Nat × Touch

def Allowed (a : Args) : Touch → Prop
  | .quiet | .flag => True
  | .src d k => d+k ≤ a.size
  | .len d => d+8 ≤ 16
  | .draftWord d => d+8 ≤ used a.draft

def Checked (a : Args) (l : List Row) (n : Nat) :=
  l.length ≤ n ∧ ∀ r ∈ l, Allowed a r.2

variable {a : Args} {n k b : Nat} {l r : List Row}

theorem Checked.join (h : Checked a l n) (g : Checked a r k) : Checked a (l++r) (n+k) :=
  ⟨by rw [List.length_append];exact Nat.add_le_add h.1 g.1, by
    intro x hx;rcases List.mem_append.mp hx with hx|hx
    · exact h.2 _ hx
    · exact g.2 _ hx⟩

theorem Checked.weaken (h : Checked a l n) (le : n ≤ b) : Checked a l b :=
  ⟨Nat.le_trans h.1 le,h.2⟩

def checkSize : Encoding → List Row
  | .arm => [(0,.len 0), (1,.quiet), (2,.quiet)]
  | .amd => [(0,.len 0), (1,.quiet), (2,.quiet)]
  | .rv => [(0,.len 0), (1,.quiet), (2,.quiet)]

theorem checkSizeOk (a : Args) (c : Encoding) :
    Checked a (checkSize c) 3 := by
  cases c <;> simp [Checked,checkSize,Allowed] <;> omega

def checkAlignment : Encoding → List Row
  | .arm => [(3,.quiet), (4,.quiet)]
  | .amd => [(3,.quiet), (4,.quiet)]
  | .rv => [(3,.quiet), (4,.quiet)]

theorem checkAlignmentOk (a : Args) (c : Encoding) :
    Checked a (checkAlignment c) 2 := by
  cases c <;> simp [Checked,checkAlignment,Allowed] <;> omega

def checkFirst : Encoding → List Row
  | .arm => [(5,.src 0 4), (6,.quiet), (7,.quiet)]
  | .amd => [(5,.src 0 4), (6,.quiet), (7,.quiet)]
  | .rv => [(5,.src 0 4), (6,.quiet), (7,.quiet)]

theorem checkFirstOk (a : Args) (c : Encoding) (h : 4 ≤ a.size) :
    Checked a (checkFirst c) 3 := by
  cases c <;> simp [Checked,checkFirst,Allowed] <;> omega

def checkMiddle : Encoding → List Row
  | .arm => [(8,.src 4 4), (9,.quiet), (10,.quiet)]
  | .amd => [(8,.src 4 4), (9,.quiet), (10,.quiet)]
  | .rv => [(8,.src 4 4), (9,.quiet), (10,.quiet)]

theorem checkMiddleOk (a : Args) (c : Encoding) (h : 8 ≤ a.size) :
    Checked a (checkMiddle c) 3 := by
  cases c <;> simp [Checked,checkMiddle,Allowed] <;> omega

def checkResidue : Encoding → List Row
  | .arm => [(11,.quiet), (12,.quiet), (13,.quiet)]
  | .amd => [(11,.quiet), (12,.quiet), (13,.quiet), (14,.quiet)]
  | .rv => [(11,.quiet), (12,.quiet), (13,.quiet)]

theorem checkResidueOk (a : Args) (c : Encoding) :
    Checked a (checkResidue c) 4 := by
  cases c <;> simp [Checked,checkResidue,Allowed] <;> omega

def checkEnd : Encoding → List Row
  | .arm => [(14,.quiet), (15,.quiet), (16,.quiet)]
  | .amd => [(15,.quiet), (16,.quiet), (17,.quiet), (18,.quiet)]
  | .rv => [(14,.quiet), (15,.quiet)]

theorem checkEndOk (a : Args) (c : Encoding) :
    Checked a (checkEnd c) 4 := by
  cases c <;> simp [Checked,checkEnd,Allowed] <;> omega

def checkInner : Encoding → List Row
  | .arm => [(17,.src 8 4), (18,.quiet), (19,.quiet)]
  | .amd => [(19,.src 8 4), (20,.quiet), (21,.quiet)]
  | .rv => [(16,.src 8 4), (17,.quiet), (18,.quiet)]

theorem checkInnerOk (a : Args) (c : Encoding) (h : 12 ≤ a.size) :
    Checked a (checkInner c) 3 := by
  cases c <;> simp [Checked,checkInner,Allowed] <;> omega

def checkSecond (a : Args) : Encoding → List Row
  | .arm => [(20,.quiet), (21,.src a.mid 4), (22,.quiet), (23,.quiet)]
  | .amd => [(22,.src a.mid 4), (23,.quiet), (24,.quiet)]
  | .rv => [(19,.quiet), (20,.src a.mid 4), (21,.quiet)]

theorem checkSecondOk (a : Args) (c : Encoding) (h : a.mid+4 ≤ a.size) :
    Checked a (checkSecond a c) 4 := by
  cases c <;> simp [Checked,checkSecond,Allowed] <;> omega

def setStart : Encoding → List Row
  | .arm => [(24,.quiet), (25,.len 8)]
  | .amd => [(25,.quiet), (26,.quiet)]
  | .rv => [(22,.quiet), (23,.len 8)]

theorem setStartOk (a : Args) (c : Encoding) :
    Checked a (setStart c) 2 := by
  cases c <;> simp [Checked,setStart,Allowed] <;> omega

def leftEnd : Encoding → List Row
  | .arm => [(26,.quiet), (27,.quiet)]
  | .amd => [(27,.src 4 4), (28,.quiet), (29,.quiet)]
  | .rv => [(24,.quiet)]

theorem leftEndOk (a : Args) (c : Encoding) (h : 8 ≤ a.size) :
    Checked a (leftEnd c) 3 := by
  cases c <;> simp [Checked,leftEnd,Allowed] <;> omega

def rightEnd : Encoding → List Row
  | .arm => [(28,.quiet), (29,.quiet)]
  | .amd => [(30,.len 0), (31,.quiet), (32,.quiet)]
  | .rv => [(25,.quiet)]

theorem rightEndOk (a : Args) (c : Encoding) :
    Checked a (rightEnd c) 3 := by
  cases c <;> simp [Checked,rightEnd,Allowed] <;> omega

def loadPair (i j : Nat) : Encoding → List Row
  | .arm => [(30,.quiet), (31,.src i 8), (32,.quiet), (33,.src j 8), (34,.quiet), (35,.quiet)]
  | .amd => [(33,.src i 8), (34,.src j 8), (35,.quiet), (36,.quiet)]
  | .rv => [(26,.quiet), (27,.src i 4), (28,.src (i+4) 4), (29,.quiet), (30,.quiet), (31,.quiet), (32,.src j 8), (33,.quiet)]

theorem loadPairOk (a : Args) (c : Encoding) (i j : Nat) (h : i+8 ≤ a.size ∧ j+8 ≤ a.size) :
    Checked a (loadPair i j c) 8 := by
  cases c <;> simp [Checked,loadPair,Allowed] <;> omega

def compareGreater : Encoding → List Row
  | .arm => [(36,.quiet)]
  | .amd => [(37,.quiet)]
  | .rv => [(34,.quiet)]

theorem compareGreaterOk (a : Args) (c : Encoding) :
    Checked a (compareGreater c) 1 := by
  cases c <;> simp [Checked,compareGreater,Allowed] <;> omega

def resetRecords : Encoding → List Row
  | .arm => [(37,.quiet)]
  | .amd => [(38,.quiet)]
  | .rv => [(35,.quiet)]

theorem resetRecordsOk (a : Args) (c : Encoding) :
    Checked a (resetRecords c) 1 := by
  cases c <;> simp [Checked,resetRecords,Allowed] <;> omega

def recordEnd : Encoding → List Row
  | .arm => [(38,.quiet), (39,.quiet)]
  | .amd => [(39,.len 8), (40,.quiet), (41,.quiet)]
  | .rv => [(36,.quiet)]

theorem recordEndOk (a : Args) (c : Encoding) :
    Checked a (recordEnd c) 3 := by
  cases c <;> simp [Checked,recordEnd,Allowed] <;> omega

def loadTopic (p : Nat) : Encoding → List Row
  | .arm => [(40,.quiet), (41,.draftWord p), (42,.quiet), (43,.quiet)]
  | .amd => [(42,.draftWord p), (43,.quiet), (44,.quiet)]
  | .rv => [(37,.quiet), (38,.draftWord p), (39,.quiet), (40,.quiet)]

theorem loadTopicOk (a : Args) (c : Encoding) (p : Nat) (h : p+8 ≤ used a.draft) :
    Checked a (loadTopic p c) 4 := by
  cases c <;> simp [Checked,loadTopic,Allowed] <;> omega

def readProposer (p : Nat) : Encoding → List Row
  | .arm => [(44,.draftWord (p+24)), (45,.quiet), (46,.quiet)]
  | .amd => [(45,.draftWord (p+24)), (46,.quiet), (47,.quiet)]
  | .rv => [(41,.draftWord (p+24)), (42,.quiet)]

theorem readProposerOk (a : Args) (c : Encoding) (p : Nat) (h : p+32 ≤ used a.draft) :
    Checked a (readProposer p c) 3 := by
  cases c <;> simp [Checked,readProposer,Allowed] <;> omega

def skipRecord (p : Nat) : Encoding → List Row
  | .arm => [(47,.draftWord (p+8)), (48,.quiet), (49,.quiet), (50,.quiet), (51,.quiet)]
  | .amd => [(48,.draftWord (p+8)), (49,.quiet), (50,.quiet), (51,.quiet), (52,.quiet)]
  | .rv => [(43,.draftWord (p+8)), (44,.quiet), (45,.quiet), (46,.quiet), (47,.quiet)]

theorem skipRecordOk (a : Args) (c : Encoding) (p : Nat) (h : p+16 ≤ used a.draft) :
    Checked a (skipRecord p c) 5 := by
  cases c <;> simp [Checked,skipRecord,Allowed] <;> omega

def bothTick : Encoding → List Row
  | .arm => [(52,.quiet)]
  | .amd => [(53,.quiet)]
  | .rv => [(48,.quiet)]

theorem bothTickOk (a : Args) (c : Encoding) :
    Checked a (bothTick c) 1 := by
  cases c <;> simp [Checked,bothTick,Allowed] <;> omega

def leftTick : Encoding → List Row
  | .arm => [(53,.quiet), (54,.quiet)]
  | .amd => [(54,.quiet), (55,.quiet)]
  | .rv => [(49,.quiet), (50,.quiet)]

theorem leftTickOk (a : Args) (c : Encoding) :
    Checked a (leftTick c) 2 := by
  cases c <;> simp [Checked,leftTick,Allowed] <;> omega

def rightTick : Encoding → List Row
  | .arm => [(55,.quiet), (56,.quiet)]
  | .amd => [(56,.quiet), (57,.quiet)]
  | .rv => [(51,.quiet), (52,.quiet)]

theorem rightTickOk (a : Args) (c : Encoding) :
    Checked a (rightTick c) 2 := by
  cases c <;> simp [Checked,rightTick,Allowed] <;> omega

def reject : Encoding → List Row
  | .arm => [(57,.quiet), (58,.quiet)]
  | .amd => [(58,.quiet), (59,.quiet)]
  | .rv => [(53,.quiet), (54,.quiet)]

theorem rejectOk (a : Args) (c : Encoding) :
    Checked a (reject c) 2 := by
  cases c <;> simp [Checked,reject,Allowed] <;> omega

def accept : Encoding → List Row
  | .arm => [(59,.quiet)]
  | .amd => [(60,.quiet)]
  | .rv => [(55,.quiet)]

theorem acceptOk (a : Args) (c : Encoding) :
    Checked a (accept c) 1 := by
  cases c <;> simp [Checked,accept,Allowed] <;> omega

def publishFlag : Encoding → List Row
  | .arm => [(60,.flag), (61,.quiet), (62,.quiet)]
  | .amd => [(61,.flag), (62,.quiet), (63,.quiet)]
  | .rv => [(56,.flag), (57,.quiet), (58,.quiet)]

theorem publishFlagOk (a : Args) (c : Encoding) :
    Checked a (publishFlag c) 3 := by
  cases c <;> simp [Checked,publishFlag,Allowed] <;> omega

def doneRows (c : Encoding) := reject c ++ publishFlag c

def recordRows (c : Encoding) (x : Nat) (cont : List Row) : Nat → List Record → List Row
  | _, [] => recordEnd c ++ accept c ++ publishFlag c
  | p, r::rs =>
    recordEnd c ++ (loadTopic p c ++
      if r.kind = 5 then readProposer p c ++
        (if r.proposer = x then cont else skipRecord p c ++ recordRows c x cont (p+stride r) rs)
      else skipRecord p c ++ recordRows c x cont (p+stride r) rs)

def walk (c : Encoding) (a : Args) : Nat → Nat → Nat → List Nat → List Nat → List Row
  | 0, _, _, _, _ => doneRows c
  | _+1, _, _, [], _ => leftEnd c ++ doneRows c
  | _+1, _, _, _::_, [] => leftEnd c ++ (rightEnd c ++ doneRows c)
  | n+1, i, j, x::xs, y::ys =>
    leftEnd c ++ (rightEnd c ++ (loadPair i j c ++
      if x < y then leftTick c ++ walk c a n (i+8) j xs (y::ys)
      else compareGreater c ++
        (if y < x then rightTick c ++ walk c a n i (j+8) (x::xs) ys
         else resetRecords c ++ recordRows c x
           (bothTick c ++ (leftTick c ++ walk c a n (i+8) (j+8) xs ys)) 0 a.draft)))

def total (a : Args) := a.first.length + a.second.length
def perPair (a : Args) := 40+20*a.draft.length
def budget (a : Args) := 80 + total a * perPair a

def path (c : Encoding) (a : Args) :=
  checkSize c ++ if a.size < 464 then doneRows c else
  checkAlignment c ++ if a.size % 8 ≠ 0 then doneRows c else
  checkFirst c ++ if a.firstOffset ≠ 8 then doneRows c else
  checkMiddle c ++ if a.mid < 236 then doneRows c else
  checkResidue c ++ if a.mid % 8 ≠ 4 then doneRows c else
  checkEnd c ++ if a.size < a.mid+228 then doneRows c else
  checkInner c ++ if a.inside1 ≠ 228 then doneRows c else
  checkSecond a c ++ if a.inside2 ≠ 228 then doneRows c else
  setStart c ++ walk c a (total a+1) 236 (a.mid+228) a.first a.second

theorem doneOk (a : Args) (c : Encoding) : Checked a (doneRows c) 5 :=
  (rejectOk a c).join (publishFlagOk a c)

theorem recordOk (a : Args) (c : Encoding) (x p : Nat) (rs : List Record)
    (m : Memory) (hr : Records m (a.records+p) rs) (hi : p+used rs = used a.draft)
    (cont : List Row) (h : Checked a cont n) :
    Checked a (recordRows c x cont p rs) (n+7+rs.length*20) := by
  induction rs generalizing p with
  | nil =>
    rw [recordRows]
    exact (((recordEndOk a c).join (acceptOk a c)).join (publishFlagOk a c)).weaken (by omega)
  | cons r rs ih =>
    rw [Records] at hr
    rw [used] at hi
    have len : 16+r.size ≤ stride r := by unfold stride roundUp8;omega
    have tail := ih (p+stride r) (by rw [← Nat.add_assoc];exact hr.2.2.2) (by omega)
    have step := (skipRecordOk a c p (by omega)).join tail
    have pref := loadTopicOk a c p (by omega)
    rw [recordRows,List.length_cons,Nat.add_mul,Nat.one_mul]
    split
    next hk =>
      have := (hr.2.2.1 hk).1
      have hit := readProposerOk a c p (by omega)
      split
      · exact ((recordEndOk a c).join (pref.join (hit.join h))).weaken (by omega)
      · exact ((recordEndOk a c).join (pref.join (hit.join step))).weaken (by omega)
    next => exact ((recordEndOk a c).join (pref.join step)).weaken (by omega)

theorem walkOk (a : Args) (c : Encoding) (m : Memory) (he : Entry m a)
    (size : 464 ≤ a.size) (n i j : Nat) (xs ys : List Nat)
    (hi : i+8*xs.length ≤ a.size) (hj : j+8*ys.length ≤ a.size)
    (fuel : xs.length + ys.length < n) :
    Checked a (walk c a n i j xs ys) (12+(n-1)*perPair a) := by
  induction n generalizing i j xs ys with
  | zero => omega
  | succ n ih =>
    rw [Nat.add_sub_cancel]
    have e := leftEndOk a c (by omega)
    have f := rightEndOk a c
    cases xs with
    | nil =>
      rw [walk]
      exact (e.join (doneOk a c)).weaken (by omega)
    | cons x xs =>
      cases ys with
      | nil =>
        rw [walk]
        exact (e.join (f.join (doneOk a c))).weaken (by omega)
      | cons y ys =>
        simp only [List.length_cons] at hi hj fuel
        have load := loadPairOk a c i j (by omega)
        rw [walk]
        have nw : n*perPair a = (n-1)*perPair a + (40+20*a.draft.length) := by
          rw [← show perPair a = 40+20*a.draft.length by rfl,← Nat.succ_mul,show (n-1).succ = n by omega]
        split
        next =>
          have tail := ih (i+8) j xs (y::ys) (by omega) hj (by simp only [List.length_cons];omega)
          exact (e.join (f.join (load.join ((leftTickOk a c).join tail)))).weaken (by omega)
        next =>
          have g := compareGreaterOk a c
          split
          next =>
            have tail := ih i (j+8) (x::xs) ys hi (by omega) (by simp only [List.length_cons];omega)
            exact (e.join (f.join (load.join (g.join ((rightTickOk a c).join tail))))).weaken (by omega)
          next =>
            have tail := ih (i+8) (j+8) xs ys (by omega) (by omega) (by omega)
            have cont := (bothTickOk a c).join ((leftTickOk a c).join tail)
            have recs := recordOk a c x 0 a.draft m he.validDraft (Nat.zero_add _) _ cont
            exact (e.join (f.join (load.join (g.join ((resetRecordsOk a c).join recs))))).weaken (by omega)

theorem pathOk (a : Args) (c : Encoding) (m : Memory) (he : Entry m a) :
    Checked a (path c a) (budget a) := by
  unfold path budget
  split
  · exact ((checkSizeOk a c).join (doneOk a c)).weaken (by omega)
  split
  · exact ((checkSizeOk a c).join ((checkAlignmentOk a c).join (doneOk a c))).weaken (by omega)
  split
  · exact ((checkSizeOk a c).join ((checkAlignmentOk a c).join ((checkFirstOk a c (by omega)).join (doneOk a c)))).weaken (by omega)
  split
  · exact ((checkSizeOk a c).join ((checkAlignmentOk a c).join ((checkFirstOk a c (by omega)).join ((checkMiddleOk a c (by omega)).join (doneOk a c))))).weaken (by omega)
  split
  · exact ((checkSizeOk a c).join ((checkAlignmentOk a c).join ((checkFirstOk a c (by omega)).join ((checkMiddleOk a c (by omega)).join ((checkResidueOk a c).join (doneOk a c)))))).weaken (by omega)
  split
  · exact ((checkSizeOk a c).join ((checkAlignmentOk a c).join ((checkFirstOk a c (by omega)).join ((checkMiddleOk a c (by omega)).join ((checkResidueOk a c).join ((checkEndOk a c).join (doneOk a c))))))).weaken (by omega)
  split
  · exact ((checkSizeOk a c).join ((checkAlignmentOk a c).join ((checkFirstOk a c (by omega)).join ((checkMiddleOk a c (by omega)).join ((checkResidueOk a c).join ((checkEndOk a c).join ((checkInnerOk a c (by omega)).join (doneOk a c)))))))).weaken (by omega)
  split
  · exact ((checkSizeOk a c).join ((checkAlignmentOk a c).join ((checkFirstOk a c (by omega)).join ((checkMiddleOk a c (by omega)).join ((checkResidueOk a c).join ((checkEndOk a c).join ((checkInnerOk a c (by omega)).join ((checkSecondOk a c (by omega)).join (doneOk a c))))))))).weaken (by omega)
  have hf : framed a := by unfold framed outer;omega
  obtain ⟨h1,h2,_,_⟩ := he.lists hf
  have walked := walkOk a c m he hf.1.1 (total a+1) 236 (a.mid+228) a.first a.second
    (by omega) (by omega) (by unfold total; omega)
  rw [Nat.add_sub_cancel] at walked
  exact ((checkSizeOk a c).join ((checkAlignmentOk a c).join ((checkFirstOk a c (by omega)).join ((checkMiddleOk a c (by omega)).join ((checkResidueOk a c).join ((checkEndOk a c).join ((checkInnerOk a c (by omega)).join ((checkSecondOk a c (by omega)).join ((setStartOk a c).join walked))))))))).weaken (by omega)

/-- Cut points name the next instruction and the live values carried across it.
The three machines instantiate these rules with their own decoded transitions. -/
inductive Mark where
  | p0
  | p1
  | p2
  | p3
  | p4
  | p5
  | p6
  | p7
  | p8
  | p9 (i j : Nat)
  | p10 (i j : Nat)
  | p11 (i j : Nat)
  | p12 (i j x y : Nat)
  | p13 (i j x : Nat)
  | p14 (i j x p : Nat)
  | p15 (i j x p : Nat)
  | p16 (i j x p : Nat)
  | p17 (i j x p : Nat)
  | p18 (i j : Nat)
  | p19 (i j : Nat)
  | p20 (i j : Nat)
  | p21
  | p22

abbrev Obligation := Mark → Nat → List Row → Prop

structure Steps (a : Args) (m : Memory) (c : Encoding) (W : Obligation) : Prop where
  checkSizeTo21 (test : a.size < 464)
    {vout : Nat} {tail : List Row} (rest : W (.p21) vout tail) :
    W (.p0) vout (checkSize c ++ tail)
  checkSizeTo1 (test : ¬(a.size < 464))
    {vout : Nat} {tail : List Row} (rest : W (.p1) vout tail) :
    W (.p0) vout (checkSize c ++ tail)
  checkAlignmentTo21 (test : a.size % 8 ≠ 0)
    {vout : Nat} {tail : List Row} (rest : W (.p21) vout tail) :
    W (.p1) vout (checkAlignment c ++ tail)
  checkAlignmentTo2 (test : ¬(a.size % 8 ≠ 0))
    {vout : Nat} {tail : List Row} (rest : W (.p2) vout tail) :
    W (.p1) vout (checkAlignment c ++ tail)
  checkFirstTo21
    (h0 : 464 ≤ a.size) (test : a.firstOffset ≠ 8)
    {vout : Nat} {tail : List Row} (rest : W (.p21) vout tail) :
    W (.p2) vout (checkFirst c ++ tail)
  checkFirstTo3
    (h0 : 464 ≤ a.size) (test : ¬(a.firstOffset ≠ 8))
    {vout : Nat} {tail : List Row} (rest : W (.p3) vout tail) :
    W (.p2) vout (checkFirst c ++ tail)
  checkMiddleTo21
    (h0 : 464 ≤ a.size) (test : a.mid < 236)
    {vout : Nat} {tail : List Row} (rest : W (.p21) vout tail) :
    W (.p3) vout (checkMiddle c ++ tail)
  checkMiddleTo4
    (h0 : 464 ≤ a.size) (test : ¬(a.mid < 236))
    {vout : Nat} {tail : List Row} (rest : W (.p4) vout tail) :
    W (.p3) vout (checkMiddle c ++ tail)
  checkResidueTo21
    (h0 : a.mid < 2^32) (test : a.mid % 8 ≠ 4)
    {vout : Nat} {tail : List Row} (rest : W (.p21) vout tail) :
    W (.p4) vout (checkResidue c ++ tail)
  checkResidueTo5
    (h0 : a.mid < 2^32) (test : ¬(a.mid % 8 ≠ 4))
    {vout : Nat} {tail : List Row} (rest : W (.p5) vout tail) :
    W (.p4) vout (checkResidue c ++ tail)
  checkEndTo21
    (h0 : a.mid < 2^32) (test : a.size < a.mid+228)
    {vout : Nat} {tail : List Row} (rest : W (.p21) vout tail) :
    W (.p5) vout (checkEnd c ++ tail)
  checkEndTo6
    (h0 : a.mid < 2^32) (test : ¬(a.size < a.mid+228))
    {vout : Nat} {tail : List Row} (rest : W (.p6) vout tail) :
    W (.p5) vout (checkEnd c ++ tail)
  checkInnerTo21
    (h0 : outer a) (test : a.inside1 ≠ 228)
    {vout : Nat} {tail : List Row} (rest : W (.p21) vout tail) :
    W (.p6) vout (checkInner c ++ tail)
  checkInnerTo7
    (h0 : outer a) (test : ¬(a.inside1 ≠ 228))
    {vout : Nat} {tail : List Row} (rest : W (.p7) vout tail) :
    W (.p6) vout (checkInner c ++ tail)
  checkSecondTo21
    (h0 : outer a) (test : a.inside2 ≠ 228)
    {vout : Nat} {tail : List Row} (rest : W (.p21) vout tail) :
    W (.p7) vout (checkSecond a c ++ tail)
  checkSecondTo8
    (h0 : outer a) (test : ¬(a.inside2 ≠ 228))
    {vout : Nat} {tail : List Row} (rest : W (.p8) vout tail) :
    W (.p7) vout (checkSecond a c ++ tail)
  setStartTo9
    {vout : Nat} {tail : List Row} (rest : W (.p9 236 (a.mid+228)) vout tail) :
    W (.p8) vout (setStart c ++ tail)
  leftEndTo21 {i j : Nat}
    (h0 : 464 ≤ a.size) (h1 : a.mid < 2^32) (h2 : i < 2^64) (test : a.mid ≤ i)
    {vout : Nat} {tail : List Row} (rest : W (.p21) vout tail) :
    W (.p9 i j) vout (leftEnd c ++ tail)
  leftEndTo10 {i j : Nat}
    (h0 : 464 ≤ a.size) (h1 : a.mid < 2^32) (h2 : i < 2^64) (test : ¬(a.mid ≤ i))
    {vout : Nat} {tail : List Row} (rest : W (.p10 i j) vout tail) :
    W (.p9 i j) vout (leftEnd c ++ tail)
  rightEndTo21 {i j : Nat}
    (h0 : j < 2^64) (test : a.size ≤ j)
    {vout : Nat} {tail : List Row} (rest : W (.p21) vout tail) :
    W (.p10 i j) vout (rightEnd c ++ tail)
  rightEndTo11 {i j : Nat}
    (h0 : j < 2^64) (test : ¬(a.size ≤ j))
    {vout : Nat} {tail : List Row} (rest : W (.p11 i j) vout tail) :
    W (.p10 i j) vout (rightEnd c ++ tail)
  loadPairTo19 {i j x y : Nat}
    (h0 : i+8 ≤ a.size) (h1 : j+8 ≤ a.size) (h2 : i % 8 = 4) (h3 : j % 8 = 0) (h4 : u64At m (a.bytes+i) = x) (h5 : u64At m (a.bytes+j) = y) (test : x < y)
    {vout : Nat} {tail : List Row} (rest : W (.p19 i j) vout tail) :
    W (.p11 i j) vout (loadPair i j c ++ tail)
  loadPairTo12 {i j x y : Nat}
    (h0 : i+8 ≤ a.size) (h1 : j+8 ≤ a.size) (h2 : i % 8 = 4) (h3 : j % 8 = 0) (h4 : u64At m (a.bytes+i) = x) (h5 : u64At m (a.bytes+j) = y) (test : ¬(x < y))
    {vout : Nat} {tail : List Row} (rest : W (.p12 i j x y) vout tail) :
    W (.p11 i j) vout (loadPair i j c ++ tail)
  compareGreaterTo20 {i j x y : Nat}
    (h0 : x < 2^64) (h1 : y < 2^64) (test : y < x)
    {vout : Nat} {tail : List Row} (rest : W (.p20 i j) vout tail) :
    W (.p12 i j x y) vout (compareGreater c ++ tail)
  compareGreaterTo13 {i j x y : Nat}
    (h0 : x < 2^64) (h1 : y < 2^64) (test : ¬(y < x))
    {vout : Nat} {tail : List Row} (rest : W (.p13 i j x) vout tail) :
    W (.p12 i j x y) vout (compareGreater c ++ tail)
  resetRecordsTo14 {i j x : Nat}
    {vout : Nat} {tail : List Row} (rest : W (.p14 i j x 0) vout tail) :
    W (.p13 i j x) vout (resetRecords c ++ tail)
  recordEndTo22 {i j x p : Nat} (test : p = used a.draft)
    {vout : Nat} {tail : List Row} (rest : W (.p22) vout tail) :
    W (.p14 i j x p) vout (recordEnd c ++ tail)
  recordEndTo15 {i j x p : Nat} (test : p < used a.draft)
    {vout : Nat} {tail : List Row} (rest : W (.p15 i j x p) vout tail) :
    W (.p14 i j x p) vout (recordEnd c ++ tail)
  loadTopicTo17 {i j x p v : Nat}
    (h0 : p+8 ≤ used a.draft) (h1 : p % 8 = 0) (h2 : u64At m (a.records+p) = v) (test : v ≠ 5)
    {vout : Nat} {tail : List Row} (rest : W (.p17 i j x p) vout tail) :
    W (.p15 i j x p) vout (loadTopic p c ++ tail)
  loadTopicTo16 {i j x p v : Nat}
    (h0 : p+8 ≤ used a.draft) (h1 : p % 8 = 0) (h2 : u64At m (a.records+p) = v) (test : ¬(v ≠ 5))
    {vout : Nat} {tail : List Row} (rest : W (.p16 i j x p) vout tail) :
    W (.p15 i j x p) vout (loadTopic p c ++ tail)
  readProposerTo18 {i j x p v : Nat}
    (h0 : p+32 ≤ used a.draft) (h1 : p % 8 = 0) (h2 : u64At m (a.records+p+24) = v) (h3 : x < 2^64) (test : v = x)
    {vout : Nat} {tail : List Row} (rest : W (.p18 i j) vout tail) :
    W (.p16 i j x p) vout (readProposer p c ++ tail)
  readProposerTo17 {i j x p v : Nat}
    (h0 : p+32 ≤ used a.draft) (h1 : p % 8 = 0) (h2 : u64At m (a.records+p+24) = v) (h3 : x < 2^64) (test : ¬(v = x))
    {vout : Nat} {tail : List Row} (rest : W (.p17 i j x p) vout tail) :
    W (.p16 i j x p) vout (readProposer p c ++ tail)
  skipRecordTo14 {i j x p v : Nat}
    (h0 : p+16 ≤ used a.draft) (h1 : p % 8 = 0) (h2 : u64At m (a.records+p+8) = v) (h3 : v < 2^32)
    {vout : Nat} {tail : List Row} (rest : W (.p14 i j x (p + (16 + roundUp8 v))) vout tail) :
    W (.p17 i j x p) vout (skipRecord p c ++ tail)
  bothTickTo19 {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : W (.p19 i (j+8)) vout tail) :
    W (.p18 i j) vout (bothTick c ++ tail)
  leftTickTo9 {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : W (.p9 (i+8) j) vout tail) :
    W (.p19 i j) vout (leftTick c ++ tail)
  rightTickTo9 {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : W (.p9 i (j+8)) vout tail) :
    W (.p20 i j) vout (rightTick c ++ tail)
  miss : W .p21 0 (doneRows c)
  hit : W .p22 1 (accept c ++ publishFlag c)

variable {m : Memory} {c : Encoding} {W : Obligation}

theorem recordsRun (s : Steps a m c W) (i j x : Nat) (hx : x < 2^64) (p : Nat)
    (rs : List Record) (hr : Records m (a.records+p) rs) (hi : p+used rs = used a.draft)
    (al : p % 8 = 0) (hn : used a.draft < 2^32) (cont : W (.p18 i j) n l) :
    W (.p14 i j x p) (if clashes x rs then n else 1) (recordRows c x l p rs) := by
  induction rs generalizing p with
  | nil =>
    rw [recordRows,clashes,List.append_assoc]
    exact s.recordEndTo22 (by simpa [used] using hi) s.hit
  | cons r rs ih =>
    rw [Records] at hr
    rw [used] at hi
    have len : 16+r.size ≤ stride r := by unfold stride roundUp8;omega
    have align : stride r % 8 = 0 := by unfold stride roundUp8;omega
    have go := ih (p+stride r) (by rw [← Nat.add_assoc];exact hr.2.2.2) (by omega) (by omega)
    have skip := s.skipRecordTo14 (by omega : p+16 ≤ used a.draft) al hr.2.1 (by omega) go
    rw [recordRows,clashes]
    apply s.recordEndTo15 (by omega)
    by_cases kind : r.kind = 5
    · rw [ite_eq_left kind]
      apply s.loadTopicTo16 (by omega) al hr.1 (by simp [kind])
      obtain ⟨hs,hp⟩ := hr.2.2.1 kind
      by_cases clash : r.proposer = x
      · rw [ite_eq_left clash,ite_eq_left (And.intro kind clash)]
        exact s.readProposerTo18 (by omega) al hp hx clash cont
      rw [ite_eq_right clash,ite_eq_right (by simp [clash] : ¬(r.kind = 5 ∧ r.proposer = x))]
      exact s.readProposerTo17 (by omega) al hp hx clash skip
    · rw [ite_eq_right kind,ite_eq_right (by simp [kind] : ¬(r.kind = 5 ∧ r.proposer = x))]
      exact s.loadTopicTo17 (by omega) al hr.1 kind skip

theorem walkRun (s : Steps a m c W) (he : Entry m a) (hf : framed a)
    (n i j : Nat) (xs ys : List Nat)
    (hi : i+8*xs.length = a.mid) (hj : j+8*ys.length = a.size)
    (left : Indices m (a.bytes+i) xs) (right : Indices m (a.bytes+j) ys)
    (fuel : xs.length + ys.length < n) :
    W (.p9 i j) (merge a.draft (n-1) xs ys).toNat (walk c a n i j xs ys) := by
  obtain ⟨⟨size,al,_,_,res,lim⟩,_,_⟩ := hf
  have := he.small
  have mid : a.mid < 2^32 := by omega
  induction n generalizing i j xs ys with
  | zero => omega
  | succ n ih =>
    rw [Nat.add_sub_cancel]
    cases xs with
    | nil =>
      rw [walk]
      have hz : merge a.draft n [] ys = false := by cases n <;> rfl
      rw [hz]
      exact s.leftEndTo21 size mid (by omega) (by simp at hi;omega) s.miss
    | cons x xs =>
      rw [List.length_cons] at hi
      cases ys with
      | nil =>
        rw [walk]
        have hz : merge a.draft n (x::xs) [] = false := by cases n <;> rfl
        rw [hz]
        exact s.leftEndTo10 size mid (by omega) (by omega)
          (s.rightEndTo21 (by omega) (by simp at hj;omega) s.miss)
      | cons y ys =>
        rw [List.length_cons] at hj
        simp only [List.length_cons] at fuel
        cases n with
        | zero => omega
        | succ n =>
          rw [walk,merge]
          apply s.leftEndTo10 size mid (by omega) (by omega)
          apply s.rightEndTo11 (by omega) (by omega)
          rw [Indices] at left right
          have hx : x < 2^64 := left.1 ▸ SeenSize.u64At_lt m (a.bytes+i)
          have hy : y < 2^64 := right.1 ▸ SeenSize.u64At_lt m (a.bytes+j)
          rw [Nat.add_assoc] at left right
          split
          next h =>
            apply s.loadPairTo19 (by omega) (by omega) (by omega) (by omega) left.1 right.1 h
            apply s.leftTickTo9
            exact ih _ _ xs (y::ys) (by omega) (by rw [List.length_cons];omega) left.2
              (by rw [Indices,Nat.add_assoc];exact right) (by rw [List.length_cons];omega)
          next h =>
            apply s.loadPairTo12 (by omega) (by omega) (by omega) (by omega) left.1 right.1 h
            split
            next h' =>
              apply s.compareGreaterTo20 hx hy h'
              apply s.rightTickTo9
              exact ih _ _ (x::xs) ys (by rw [List.length_cons];omega) (by omega)
                (by rw [Indices,Nat.add_assoc];exact left) right.2 (by rw [List.length_cons];omega)
            next h' =>
              apply s.compareGreaterTo13 hx hy h'
              apply s.resetRecordsTo14
              have follow := ih (i+8) (j+8) xs ys (by omega) (by omega) left.2 right.2 (by omega)
              have hit := recordsRun s i j x hx 0 a.draft he.validDraft (Nat.zero_add _) rfl he.draftSmall
                (s.bothTickTo19 (s.leftTickTo9 follow))
              cases eq : clashes x a.draft <;> simp only [eq,ite_true,ite_false,Bool.false_eq_true] at hit ⊢ <;> exact hit

theorem u32At_lt (m : Memory) (p : Nat) : u32At m p < 2^32 := by
  change readLE m p 4 < 256 ^ 4
  rw [← SeenSize.ethRead_eq]
  exact EthLib.Base.ByteOrder.ofLE_lt _

theorem startRun (s : Steps a m c W) (he : Entry m a) : W .p0 (ref a) (path c a) := by
  have no (h : ¬framed a) : ref a = 0 := by simp [ref,h]
  unfold path
  split
  next test =>
    rw [no (by unfold framed outer;omega)]
    exact s.checkSizeTo21 test s.miss
  rename_i h0
  apply s.checkSizeTo1 h0
  split
  next test =>
    rw [no (by unfold framed outer;omega)]
    exact s.checkAlignmentTo21 test s.miss
  rename_i h1
  apply s.checkAlignmentTo2 h1
  have size : 464 ≤ a.size := by omega
  split
  next test =>
    rw [no (by unfold framed outer;omega)]
    exact s.checkFirstTo21 size test s.miss
  rename_i h2
  apply s.checkFirstTo3 size h2
  split
  next test =>
    rw [no (by unfold framed outer;omega)]
    exact s.checkMiddleTo21 size test s.miss
  rename_i h3
  apply s.checkMiddleTo4 size h3
  have mid : a.mid < 2^32 := (he.offsets size).2 ▸ u32At_lt m (a.bytes+4)
  split
  next test =>
    rw [no (by unfold framed outer;omega)]
    exact s.checkResidueTo21 mid test s.miss
  rename_i h4
  apply s.checkResidueTo5 mid h4
  split
  next test =>
    rw [no (by unfold framed outer;omega)]
    exact s.checkEndTo21 mid test s.miss
  rename_i h5
  apply s.checkEndTo6 mid h5
  have outerOk : outer a := by unfold outer;omega
  split
  next test =>
    rw [no (by unfold framed outer;omega)]
    exact s.checkInnerTo21 outerOk test s.miss
  rename_i h6
  apply s.checkInnerTo7 outerOk h6
  split
  next test =>
    rw [no (by unfold framed outer;omega)]
    exact s.checkSecondTo21 outerOk test s.miss
  rename_i h7
  apply s.checkSecondTo8 outerOk h7
  apply s.setStartTo9
  have hf : framed a := by unfold framed outer;omega
  obtain ⟨h1,h2,hl,hr⟩ := he.lists hf
  have out : ref a = (choose a).toNat := by unfold ref;cases choose a <;> simp [hf]
  rw [out]
  exact walkRun s he hf (total a+1) 236 (a.mid+228) a.first a.second h1.symm h2.symm hl hr
    (Nat.lt_succ_self _)

theorem lowBits (idx : Nat) :
    BitVec.ofNat 64 idx &&& 7#64 = BitVec.ofNat 64 (idx % 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
  have hk3 : k < 3 ∨ 3 ≤ k := by omega
  rcases hk3 with hk3 | hk3
  · have h7 : (7 : Nat).testBit k = true := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> decide
    have hmod : (idx % 8).testBit k = idx.testBit k := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, Nat.testBit_mod_two_pow, decide_eq_true hk3, Bool.true_and]
    rw [h7, Bool.and_true, hmod]
  · have h7 : (7 : Nat).testBit k = false := by
      have : 7 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
      exact Nat.testBit_lt_two_pow this
    have hmod : (idx % 8).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt idx (by decide : 8 > 0))
        (Nat.pow_le_pow_right (by decide : 0 < 2) hk3))
    rw [h7, Bool.and_false, hmod]

theorem roundAddr (n : Nat) :
    (addr (n+7) &&& (-8#64)) = addr (roundUp8 n) := by
  have h (v : Address) : v &&& (-8#64) = (v >>> (3:Nat)) <<< (3:Nat) := by
    have mask : ∀ k : Fin 64, (-8#64).getLsbD k.val = !decide (k.val < 3) := by decide +kernel
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and,show (-8#64).getLsbD i = _ from mask ⟨i,hi⟩,
      BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,decide_eq_true hi]
    by_cases h : i < 3
    · simp [h]
    · simp [h,show 3 + (i-3) = i by omega]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold roundUp8
  omega

theorem padded (v : Nat) :
    (addr (v+23) &&& (-8#64)) = addr (16 + roundUp8 v) := by
  rw [show v+23 = 16+v+7 by omega,roundAddr]
  unfold roundUp8
  congr 1
  omega

end Lantern.Reference.ProduceTakesSlashing

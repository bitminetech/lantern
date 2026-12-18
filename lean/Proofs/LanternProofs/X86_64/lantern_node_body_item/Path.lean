import LanternProofs.NodeBodyItemStores
import LanternProofs.X86_64.lantern_node_body_item.Body

namespace Lantern.Proofs.X86_64.lantern_node_body_item

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.NodeBodyItem
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def rows18 (_ : Memory) (_ : Args) : List Nat :=
  [261, 264]

def data18 (_ : Memory) (_ : Args) : List DataAccess :=
  []

def rows17 (m : Memory) (a : Args) : List Nat :=
  [258] ++ rows18 m a

def data17 (m : Memory) (a : Args) : List DataAccess :=
  [] ++ data18 m a

def rows16 (_ : Memory) (_ : Args) : List Nat :=
  [247, 250, 253, 256]

def data16 (_ : Memory) (_ : Args) : List DataAccess :=
  []

def rows15 (m : Memory) (a : Args) : List Nat :=
  [242, 245] ++
  if hi m a ≤ extent m a then rows16 m a else []

def data15 (m : Memory) (a : Args) : List DataAccess :=
  [] ++
  if hi m a ≤ extent m a then data16 m a else []

def rows14 (m : Memory) (a : Args) : List Nat :=
  [237, 240] ++
  if lo m a ≤ hi m a then rows15 m a else []

def data14 (m : Memory) (a : Args) : List DataAccess :=
  [] ++
  if lo m a ≤ hi m a then data15 m a else []

def rows13 (m : Memory) (a : Args) : List Nat :=
  [206, 209, 212, 215, 218, 221, 225, 228, 231] ++
  (if index m a + 1 < entries m a then [233] else []) ++ rows14 m a

def data13 (m : Memory) (a : Args) : List DataAccess :=
  [read4 (item m a)] ++
  (if index m a + 1 < entries m a then [read4 (item m a+4)] else []) ++ data14 m a

def rows12 (m : Memory) (a : Args) : List Nat :=
  [197, 201, 204] ++
  if index m a < entries m a then rows13 m a else rows18 m a

def data12 (m : Memory) (a : Args) : List DataAccess :=
  [⟨false,addr (a.query+8),8⟩] ++
  if index m a < entries m a then data13 m a else data18 m a

def rows11 (m : Memory) (a : Args) : List Nat :=
  [183, 186, 189, 192, 195] ++
  if table m a ≤ entries m a * 4 then rows12 m a else []

def data11 (m : Memory) (a : Args) : List DataAccess :=
  [] ++
  if table m a ≤ entries m a * 4 then data12 m a else []

def rows10 (m : Memory) (a : Args) : List Nat :=
  [171, 174, 178, 181] ++
  if entries m a ≠ 0 then rows11 m a else []

def data10 (m : Memory) (a : Args) : List DataAccess :=
  [] ++
  if entries m a ≠ 0 then data11 m a else []

def rows9 (m : Memory) (a : Args) : List Nat :=
  [157, 160, 163, 166, 169] ++
  if table m a ≤ extent m a then rows10 m a else []

def data9 (m : Memory) (a : Args) : List DataAccess :=
  [read4 (base m a)] ++
  if table m a ≤ extent m a then data10 m a else []

def rows8 (m : Memory) (a : Args) : List Nat :=
  [151, 155] ++
  if 4 ≤ extent m a then rows9 m a else []

def data8 (m : Memory) (a : Args) : List DataAccess :=
  [] ++
  if 4 ≤ extent m a then data9 m a else []

def rows7 (m : Memory) (a : Args) : List Nat :=
  [137, 140, 143, 146, 149] ++
  if extent m a ≠ 0 then rows8 m a else rows17 m a

def data7 (m : Memory) (a : Args) : List DataAccess :=
  [] ++
  if extent m a ≠ 0 then data8 m a else data17 m a

def rows6 (m : Memory) (a : Args) : List Nat :=
  [128, 131] ++
  if limit m a ≤ bodyLen m a then rows7 m a else []

def data6 (m : Memory) (a : Args) : List DataAccess :=
  [] ++
  if limit m a ≤ bodyLen m a then data7 m a else []

def rows5 (m : Memory) (a : Args) : List Nat :=
  [93, 96, 99, 102, 105, 112, 119, 122] ++
  if first m a ≤ limit m a then rows6 m a else []

def data5 (m : Memory) (a : Args) : List DataAccess :=
  [⟨false,addr a.query,8⟩, read4 (directory m a+204), read4 (directory m a+208)] ++
  if first m a ≤ limit m a then data6 m a else []

def rows4 (m : Memory) (a : Args) : List Nat :=
  [74, 77, 80, 87] ++
  if 216 ≤ bodyLen m a then rows5 m a else []

def data4 (m : Memory) (a : Args) : List DataAccess :=
  [] ++
  if 216 ≤ bodyLen m a then data5 m a else []

def rows3 (m : Memory) (a : Args) : List Nat :=
  [52, 55, 58, 61, 65, 68] ++
  if inner m a ≤ rest m a then rows4 m a else []

def data3 (m : Memory) (a : Args) : List DataAccess :=
  [read4 (a.view+msgPos m a+80)] ++
  if inner m a ≤ rest m a then data4 m a else []

def rows2 (m : Memory) (a : Args) : List Nat :=
  [39, 42, 46] ++
  if 88 ≤ rest m a then rows3 m a else []

def data2 (m : Memory) (a : Args) : List DataAccess :=
  [] ++
  if 88 ≤ rest m a then data3 m a else []

def rows1 (m : Memory) (a : Args) : List Nat :=
  [21, 24, 27, 30, 33] ++
  if message m a ≤ count m a then rows2 m a else []

def data1 (m : Memory) (a : Args) : List DataAccess :=
  [read4 (payload m a)] ++
  if message m a ≤ count m a then data2 m a else []

def rows0 (m : Memory) (a : Args) : List Nat :=
  [0, 4, 8, 15] ++
  if 184 ≤ count m a then rows1 m a else []

def data0 (m : Memory) (a : Args) : List DataAccess :=
  [readAt a 16, readAt a 8] ++
  if 184 ≤ count m a then data1 m a else []

def stemRows := rows0
def stemAccess := data0

def Outcome (e : Env) (m : Memory) (a : Args) (t : Cpu) :=
  (Valid m a ∧ At e t 267 ∧ get t .r11 = addr (total m a) ∧ get t .r9 = addr (position m a) ∧
    get t .r8 = addr (length m a)) ∨ (¬Valid m a ∧ At e t 281)

private theorem flagB {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.b.eval (Flags.sub .q (addr x) (addr y) f) = !decide (y ≤ x) := by
  rw [carryFlag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy]
  by_cases h : y ≤ x <;> simp [h] <;> omega

private theorem flagAE {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.ae.eval (Flags.sub .q (addr x) (addr y) f) = !decide (x < y) := by
  change (!Cc.b.eval (Flags.sub .q (addr x) (addr y) f)) = _
  rw [carryFlag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy]

private theorem flagE {x : Nat} (hx : x < 2^64) (s : Cpu) (g : GPR) (v : get s g = addr x) :
    Cc.e.eval (tested s g).flags = !decide (x ≠ 0) := by
  have eq : addr x = 0 ↔ x = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
    rfl
  rw [testFlag,show s.regs.get g = addr x from v]
  by_cases h : x = 0 <;> simp only [eq,h,ne_eq,decide_true,decide_false,Bool.not_true,Bool.not_false,not_true_eq_false,not_false_eq_true] <;> rfl

private theorem getTest (s : Cpu) (r d : GPR) : get (tested s d) r = get s r := rfl
private theorem getClear (s : Cpu) (r d : GPR) : get (xorClear s d) r = get (put s d 0) r := rfl
private def relocate (s : Cpu) (v : Val) : Cpu := {s with rip := v}
private theorem readRelocate (s : Cpu) (r : GPR) (v : Val) : get (relocate s v) r = get s r := rfl
private theorem getJump (s : Cpu) (r : GPR) (v : Val) : get {s with rip := v} r = get s r := rfl

theorem run16 (_he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a) (h14 : lo m a ≤ hi m a) (h15 : hi m a ≤ extent m a)
    {s247 : Cpu} (p247 : At e s247 247)
    (r10 : get s247 .r9 = addr (listPos m a))
    (r11 : get s247 .rax = addr (lo m a))
    (r14 : get s247 .r11 = addr (entries m a))
    (r15 : get s247 .rsi = addr (hi m a)) :
    ∃ t, Fragment a.preset e s247 t (rows16 m a) (data16 m a) ∧ Outcome e m a t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have dir : Directory m a := directoryOK h8 h9 h10 h11
  let s250 := addResult s247 .r9 (get s247 .rax) 3
  have p250 : At e s250 250 := p247.add (by simp [kept,sysvCalleeSaved]) _ _
  have w247 := single (acs := []) (i := binReg .add .r9 .rax) ha p247 rfl (by decide)
    (show step (binReg .add .r9 .rax) s247 = s250 from addStep _ _ _ p247.frame.live) rfl ⟨rfl,rfl⟩
  let s253 := subResult s250 .rsi (get s250 .rax) 3
  have p253 : At e s253 253 := p250.sub (by simp [kept,sysvCalleeSaved]) _ _
  have w250 := single (acs := []) (i := binReg .sub .rsi .rax) ha p250 rfl (by decide)
    (show step (binReg .sub .rsi .rax) s250 = s253 from subStep _ _ _ p250.frame.live) rfl ⟨rfl,rfl⟩
  let s256 := next (put s253 .r8 (get s253 .rsi)) 3
  have p256 : At e s256 256 := (p253.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next _
  have w253 := single (acs := []) (i := copyReg .r8 .rsi) ha p253 rfl (by decide)
    (show step (copyReg .r8 .rsi) s253 = s256 from movStep _ _ _ p253.frame.live) rfl ⟨rfl,rfl⟩
  have loaded : bytesLoaded (bytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have loc : s256.rip + 2#64 + 9 = e.base + addr 267 := by
    rw [p256.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canon := bytesLoaded_canonical_at loaded 267 (by rw [size];decide)
  let s267 := relocate s256 (e.base + addr 267)
  have p267 : At e s267 267 := p256.jump 267
  have w256 := single (acs := []) (i := jump 9) ha p256 rfl (by decide)
    (show step (jump 9) s256 = s267 from by rw [jump,step_jmp_rel 9 p256.frame.live (by rw [loc];exact canon),loc];rfl) rfl ⟨rfl,rfl⟩
  have done := (Fragment.append w247 (Fragment.append w250 (Fragment.append w253 w256)))
  refine ⟨s267,done,Or.inl ⟨⟨hdr,Or.inr ⟨dir,Or.inr ⟨h14,h15⟩⟩⟩,p267,?_,?_,?_⟩⟩
  · simp (config := {decide := true}) only [s267,s256,s253,s250,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
      readRelocate,readNext,readPutOther,readPutSame,r10,r11,r14,r15];rw [total,ite_eq_right h7]
  · simp (config := {decide := true}) only [s267,s256,s253,s250,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
      readRelocate,readNext,readPutOther,readPutSame,r10,r11,r14,r15];rw [position,total,ite_eq_right h7,ite_eq_left h12,addrPlus]
  · simp (config := {decide := true}) only [s267,s256,s253,s250,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
      readRelocate,readNext,readPutOther,readPutSame,r10,r11,r14,r15];rw [length,total,ite_eq_right h7,ite_eq_left h12,
      diff (highLt ..) h14]

theorem run15 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a) (h14 : lo m a ≤ hi m a)
    {s242 : Cpu} (p242 : At e s242 242)
    (r9 : get s242 .r8 = addr (extent m a))
    (r10 : get s242 .r9 = addr (listPos m a))
    (r11 : get s242 .rax = addr (lo m a))
    (r14 : get s242 .r11 = addr (entries m a))
    (r15 : get s242 .rsi = addr (hi m a)) :
    ∃ t, Fragment a.preset e s242 t (rows15 m a) (data15 m a) ∧ Outcome e m a t := by
  let s245 := compared s242 (Flags.sub .q (get s242 .r8) (get s242 .rsi) s242.flags) 3
  have p245 : At e s245 245 := (p242.flags (f := (Flags.sub .q (get s242 .r8) (get s242 .rsi) s242.flags)) rfl).next _
  have w242 := single (acs := []) (i := binReg .cmp .r8 .rsi) ha p242 rfl (by decide)
    (show step (binReg .cmp .r8 .rsi) s242 = s245 from cmpReg _ _ _ p242.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s245.flags = !decide (hi m a ≤ extent m a) := by
    change Cc.b.eval (Flags.sub .q (get s242 .r8) (get s242 .rsi) s242.flags) = _
    have x : get s242 .r8 = addr (extent m a) := by
      simp (config := {decide := true}) only [getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,
          readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
    have y : (get s242 .rsi) = addr (hi m a) := by simp (config := {decide := true}) only [getShift,readCompared,readAdd,
        readSub,getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
    rw [x,y]
    exact flagB (extentLt ..) (highLt ..) _
  have go := branchLong (c := .b) (target := 281) ha p245 2 34 (by decide) (by decide)
  by_cases h15 : hi m a ≤ extent m a
  case neg =>
    let s281 := relocate s245 (e.base + addr 281)
    have p281 : At e s281 281 := p245.jump _
    have w245 := single (acs := []) (i := condJump .b 34 2) ha p245 rfl (by decide)
      (show step (condJump .b 34 2) s245 = s281 from by rw [go,flag,decide_eq_false h15];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w242 w245)
    refine ⟨s281,?_,Or.inr ⟨reject15 h7 h12 h15,p281⟩⟩
    simp only [rows15,data15,ite_eq_right h15]
    exact final
  let s247 := next s245 2
  have p247 : At e s247 247 := p245.next _
  have w245 := single (acs := []) (i := condJump .b 34 2) ha p245 rfl (by decide)
    (show step (condJump .b 34 2) s245 = s247 from by rw [go,flag,decide_eq_true h15];rfl) rfl ⟨rfl,rfl⟩
  have next10 : get s247 .r9 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s247,s245,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
  have next11 : get s247 .rax = addr (lo m a) := by
    simp (config := {decide := true}) only [s247,s245,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
  have next14 : get s247 .r11 = addr (entries m a) := by
    simp (config := {decide := true}) only [s247,s245,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
  have next15 : get s247 .rsi = addr (hi m a) := by
    simp (config := {decide := true}) only [s247,s245,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
  obtain ⟨t,post,res⟩ := run16 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h14 h15 p247 next10 next11 next14 next15
  have final := Fragment.append (Fragment.append w242 w245) post
  refine ⟨t,?_,res⟩
  simp only [rows15,data15,ite_eq_left h15]
  exact final

theorem run14 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a)
    {s237 : Cpu} (p237 : At e s237 237)
    (r9 : get s237 .r8 = addr (extent m a))
    (r10 : get s237 .r9 = addr (listPos m a))
    (r11 : get s237 .rax = addr (lo m a))
    (r14 : get s237 .r11 = addr (entries m a))
    (r15 : get s237 .rsi = addr (hi m a)) :
    ∃ t, Fragment a.preset e s237 t (rows14 m a) (data14 m a) ∧ Outcome e m a t := by
  let s240 := compared s237 (Flags.sub .q (get s237 .rsi) (get s237 .rax) s237.flags) 3
  have p240 : At e s240 240 := (p237.flags (f := (Flags.sub .q (get s237 .rsi) (get s237 .rax) s237.flags)) rfl).next _
  have w237 := single (acs := []) (i := binReg .cmp .rsi .rax) ha p237 rfl (by decide)
    (show step (binReg .cmp .rsi .rax) s237 = s240 from cmpReg _ _ _ p237.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s240.flags = !decide (lo m a ≤ hi m a) := by
    change Cc.b.eval (Flags.sub .q (get s237 .rsi) (get s237 .rax) s237.flags) = _
    have x : get s237 .rsi = addr (hi m a) := by
      simp (config := {decide := true}) only [getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,
          readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
    have y : (get s237 .rax) = addr (lo m a) := by simp (config := {decide := true}) only [getShift,readCompared,readAdd,
        readSub,getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
    rw [x,y]
    exact flagB (highLt ..) (Nat.lt_trans (offsetLt ..) (by decide)) _
  have go := branchLong (c := .b) (target := 281) ha p240 2 39 (by decide) (by decide)
  by_cases h14 : lo m a ≤ hi m a
  case neg =>
    let s281 := relocate s240 (e.base + addr 281)
    have p281 : At e s281 281 := p240.jump _
    have w240 := single (acs := []) (i := condJump .b 39 2) ha p240 rfl (by decide)
      (show step (condJump .b 39 2) s240 = s281 from by rw [go,flag,decide_eq_false h14];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w237 w240)
    refine ⟨s281,?_,Or.inr ⟨reject14 h7 h12 h14,p281⟩⟩
    simp only [rows14,data14,ite_eq_right h14]
    exact final
  let s242 := next s240 2
  have p242 : At e s242 242 := p240.next _
  have w240 := single (acs := []) (i := condJump .b 39 2) ha p240 rfl (by decide)
    (show step (condJump .b 39 2) s240 = s242 from by rw [go,flag,decide_eq_true h14];rfl) rfl ⟨rfl,rfl⟩
  have next9 : get s242 .r8 = addr (extent m a) := by
    simp (config := {decide := true}) only [s242,s240,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
  have next10 : get s242 .r9 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s242,s240,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
  have next11 : get s242 .rax = addr (lo m a) := by
    simp (config := {decide := true}) only [s242,s240,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
  have next14 : get s242 .r11 = addr (entries m a) := by
    simp (config := {decide := true}) only [s242,s240,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
  have next15 : get s242 .rsi = addr (hi m a) := by
    simp (config := {decide := true}) only [s242,s240,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r9,r10,r11,r14,r15] <;> rfl
  obtain ⟨t,post,res⟩ := run15 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h14 p242 next9 next10 next11 next14 next15
  have final := Fragment.append (Fragment.append w237 w240) post
  refine ⟨t,?_,res⟩
  simp only [rows14,data14,ite_eq_left h14]
  exact final

theorem locate (ha : admitted e m a)
    {s206 : Cpu} (p206 : At e s206 206)
    (r9 : get s206 .r8 = addr (extent m a))
    (r10 : get s206 .r9 = addr (listPos m a))
    (r12 : get s206 .r10 = addr (base m a))
    (r13 : get s206 .rcx = addr (index m a))
    (r14 : get s206 .r11 = addr (entries m a)) :
    ∃ s218, At e s218 218 ∧ Fragment a.preset e s206 s218 [206,209,212,215] [] ∧
      get s218 .r8 = addr (extent m a) ∧ get s218 .r9 = addr (listPos m a) ∧
      get s218 .r10 = addr (item m a) ∧ get s218 .rcx = addr (index m a) ∧ get s218 .r11 = addr (entries m a) := by
  let s209 := addResult s206 .r10 (get s206 .rcx) 3
  have p209 : At e s209 209 := p206.add (by simp [kept,sysvCalleeSaved]) _ _
  have w206 := single (acs := []) (i := binReg .add .r10 .rcx) ha p206 rfl (by decide)
    (show step (binReg .add .r10 .rcx) s206 = s209 from addStep _ _ _ p206.frame.live) rfl ⟨rfl,rfl⟩
  let s212 := addResult s209 .r10 (get s209 .rcx) 3
  have p212 : At e s212 212 := p209.add (by simp [kept,sysvCalleeSaved]) _ _
  have w209 := single (acs := []) (i := binReg .add .r10 .rcx) ha p209 rfl (by decide)
    (show step (binReg .add .r10 .rcx) s209 = s212 from addStep _ _ _ p209.frame.live) rfl ⟨rfl,rfl⟩
  let s215 := addResult s212 .r10 (get s212 .rcx) 3
  have p215 : At e s215 215 := p212.add (by simp [kept,sysvCalleeSaved]) _ _
  have w212 := single (acs := []) (i := binReg .add .r10 .rcx) ha p212 rfl (by decide)
    (show step (binReg .add .r10 .rcx) s212 = s215 from addStep _ _ _ p212.frame.live) rfl ⟨rfl,rfl⟩
  let s218 := addResult s215 .r10 (get s215 .rcx) 3
  have p218 : At e s218 218 := p215.add (by simp [kept,sysvCalleeSaved]) _ _
  have w215 := single (acs := []) (i := binReg .add .r10 .rcx) ha p215 rfl (by decide)
    (show step (binReg .add .r10 .rcx) s215 = s218 from addStep _ _ _ p215.frame.live) rfl ⟨rfl,rfl⟩
  have loc218 : get s218 .r10 = addr (item m a) := by
    simp (config := {decide := true}) only [s218,s215,s212,s209,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  refine ⟨s218,p218,Fragment.append w206 (Fragment.append w209 (Fragment.append w212 w215)),?_,?_,loc218,?_,?_⟩
  all_goals simp (config := {decide := true}) only [s218,s215,s212,s209,getShift,readCompared,readAdd,readSub,getTest,getClear,
      getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14]

theorem run13 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a)
    {s206 : Cpu} (p206 : At e s206 206)
    (r9 : get s206 .r8 = addr (extent m a))
    (r10 : get s206 .r9 = addr (listPos m a))
    (r12 : get s206 .r10 = addr (base m a))
    (r13 : get s206 .rcx = addr (index m a))
    (r14 : get s206 .r11 = addr (entries m a)) :
    ∃ t, Fragment a.preset e s206 t (rows13 m a) (data13 m a) ∧ Outcome e m a t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have dir : Directory m a := directoryOK h8 h9 h10 h11
  obtain ⟨s218,p218,head,r9,r10,r12,r13,r14⟩ := locate ha p206 r9 r10 r12 r13 r14
  have loc218 : get s218 .r10 + addr 0 = addr (item m a) := by rw [r12,addrPlus,Nat.add_zero]
  have fit218 : Fits (item m a) 4 := by
    have := he.viewFits
    have := he.capacity
    have := he.selector
    unfold Fits
    unfold Fits at *
    have := listBound he hdr
    unfold Directory at dir
    simp only [item,width] at *
    omega
  let s221 := next (put s218 .rax (addr (offset m (item m a)))) 3
  obtain ⟨p221,w218⟩ := loadOffset ha p218 .rax (by simp [kept,sysvCalleeSaved]) 0 (item m a) 3 rfl (by decide) loc218 (fit218)
  have p221 : At e s221 221 := p221
  let s225 := addResult s221 .rcx 1 4
  have p225 : At e s225 225 := p221.add (by simp [kept,sysvCalleeSaved]) _ _
  have w221 := single (acs := []) (i := immediate .add .rcx 1 4) ha p221 rfl (by decide)
    (show step (immediate .add .rcx 1 4) s221 = s225 from addImmStep _ _ _ p221.frame.live) rfl ⟨rfl,rfl⟩
  let s228 := next (put s225 .rsi (get s225 .r8)) 3
  have p228 : At e s228 228 := (p225.write (d := .rsi) (by simp [kept,sysvCalleeSaved]) _).next _
  have w225 := single (acs := []) (i := copyReg .rsi .r8) ha p225 rfl (by decide)
    (show step (copyReg .rsi .r8) s225 = s228 from movStep _ _ _ p225.frame.live) rfl ⟨rfl,rfl⟩
  let s231 := compared s228 (Flags.sub .q (get s228 .rcx) (get s228 .r11) s228.flags) 3
  have p231 : At e s231 231 := (p228.flags (f := (Flags.sub .q (get s228 .rcx) (get s228 .r11) s228.flags)) rfl).next _
  have w228 := single (acs := []) (i := binReg .cmp .rcx .r11) ha p228 rfl (by decide)
    (show step (binReg .cmp .rcx .r11) s228 = s231 from cmpReg _ _ _ p228.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.ae.eval s231.flags = !decide (index m a + 1 < entries m a) := by
    change Cc.ae.eval (Flags.sub .q (get s228 .rcx) (get s228 .r11) s228.flags) = _
    have x : get s228 .rcx = addr (index m a + 1) := by
      simp (config := {decide := true}) only [s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
          readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14]
      exact addrPlus ..
    have y : (get s228 .r11) = addr (entries m a) := by simp (config := {decide := true}) only [s228,s225,s221,getShift,
        readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14] <;> rfl
    rw [x,y]
    exact flagAE (by have := entriesLt m a;omega) (Nat.lt_trans (entriesLt ..) (by decide)) _
  have go := branchLong (c := .ae) (target := 237) ha p231 2 4 (by decide) (by decide)
  by_cases h13 : index m a + 1 < entries m a
  case neg =>
    let s237 := relocate s231 (e.base + addr 237)
    have p237 : At e s237 237 := p231.jump _
    have w231 := single (acs := []) (i := condJump .ae 4 2) ha p231 rfl (by decide)
      (show step (condJump .ae 4 2) s231 = s237 from by rw [go,flag,decide_eq_false h13];rfl) rfl ⟨rfl,rfl⟩
    obtain ⟨t,post,res⟩ := run14 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p237
      (by simp (config := {decide := true}) only [s237,s231,s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,
          getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14] <;> rfl)
          (by simp (config := {decide := true}) only [s237,s231,s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,
          getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14] <;> rfl)
          (by simp (config := {decide := true}) only [s237,s231,s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,
          getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14] <;> rfl)
          (by simp (config := {decide := true}) only [s237,s231,s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,
          getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14] <;> rfl)
          (by simp (config := {decide := true}) only [s237,s231,s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,
          getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14];rw [hi,ite_eq_right h13])
    have final := Fragment.append (Fragment.append head (Fragment.append w218 (Fragment.append w221
        (Fragment.append w225 (Fragment.append w228 w231))))) post
    refine ⟨t,?_,res⟩
    simp only [rows13,data13,ite_eq_right h13]
    exact final
  let s233 := next s231 2
  have p233 : At e s233 233 := p231.next _
  have w231 := single (acs := []) (i := condJump .ae 4 2) ha p231 rfl (by decide)
    (show step (condJump .ae 4 2) s231 = s233 from by rw [go,flag,decide_eq_true h13];rfl) rfl ⟨rfl,rfl⟩
  have loc233 : get s233 .r10 + addr 4 = addr (item m a+4) := by
    simp (config := {decide := true}) only [s233,s231,s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  have fit233 : Fits (item m a+4) 4 := by
    have := he.viewFits
    have := he.capacity
    have := he.selector
    unfold Fits
    unfold Fits at *
    have := listBound he hdr
    unfold Directory at dir
    simp only [item,width] at *
    omega
  let s237 := next (put s233 .rsi (addr (offset m (item m a+4)))) 4
  obtain ⟨p237,w233⟩ := loadOffset ha p233 .rsi (by simp [kept,sysvCalleeSaved]) 4 (item m a+4) 4 rfl (by decide) loc233 (fit233)
  have p237 : At e s237 237 := p237
  have next9 : get s237 .r8 = addr (extent m a) := by
    simp (config := {decide := true}) only [s237,s233,s231,s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,
        getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14] <;> rfl
  have next10 : get s237 .r9 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s237,s233,s231,s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,
        getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14] <;> rfl
  have next11 : get s237 .rax = addr (lo m a) := by
    simp (config := {decide := true}) only [s237,s233,s231,s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,
        getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14] <;> rfl
  have next14 : get s237 .r11 = addr (entries m a) := by
    simp (config := {decide := true}) only [s237,s233,s231,s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,
        getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14] <;> rfl
  have next15 : get s237 .rsi = addr (hi m a) := by
    simp (config := {decide := true}) only [s237,s233,s231,s228,s225,s221,getShift,readCompared,readAdd,readSub,getTest,
        getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r9,r10,r12,r13,r14];rw [hi,ite_eq_left h13,width]
  obtain ⟨t,post,res⟩ := run14 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p237 next9 next10 next11 next14 next15
  have final := Fragment.append (Fragment.append head (Fragment.append w218 (Fragment.append w221
      (Fragment.append w225 (Fragment.append w228 (Fragment.append w231 w233)))))) post
  refine ⟨t,?_,res⟩
  simp only [rows13,data13,ite_eq_left h13]
  exact final

theorem run12 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
    {s197 : Cpu} (p197 : At e s197 197)
    (r1 : get s197 .rsi = addr a.query)
    (r9 : get s197 .r8 = addr (extent m a))
    (r10 : get s197 .r9 = addr (listPos m a))
    (r12 : get s197 .r10 = addr (base m a))
    (r14 : get s197 .r11 = addr (entries m a)) :
    ∃ t, Fragment a.preset e s197 t (rows12 m a) (data12 m a) ∧ Outcome e m a t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have dir : Directory m a := directoryOK h8 h9 h10 h11
  let s201 := next (put s197 .rcx (addr (index m a))) 4
  obtain ⟨p201,w197⟩ := queryLoad he ha p197 r1 8 4 rfl (by decide) (by decide)
  have p201 : At e s201 201 := p201
  let s204 := compared s201 (Flags.sub .q (get s201 .rcx) (get s201 .r11) s201.flags) 3
  have p204 : At e s204 204 := (p201.flags (f := (Flags.sub .q (get s201 .rcx) (get s201 .r11) s201.flags)) rfl).next _
  have w201 := single (acs := []) (i := binReg .cmp .rcx .r11) ha p201 rfl (by decide)
    (show step (binReg .cmp .rcx .r11) s201 = s204 from cmpReg _ _ _ p201.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.ae.eval s204.flags = !decide (index m a < entries m a) := by
    change Cc.ae.eval (Flags.sub .q (get s201 .rcx) (get s201 .r11) s201.flags) = _
    have x : get s201 .rcx = addr (index m a) := by
      simp (config := {decide := true}) only [s201,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,
          readNext,readPutOther,readPutSame,r1,r9,r10,r12,r14] <;> rfl
    have y : (get s201 .r11) = addr (entries m a) := by simp (config := {decide := true}) only [s201,getShift,readCompared,
        readAdd,readSub,getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r12,r14] <;> rfl
    rw [x,y]
    exact flagAE (indexLt ..) (Nat.lt_trans (entriesLt ..) (by decide)) _
  have go := branchLong (c := .ae) (target := 261) ha p204 2 55 (by decide) (by decide)
  by_cases h12 : index m a < entries m a
  case neg =>
    let s261 := relocate s204 (e.base + addr 261)
    have p261 : At e s261 261 := p204.jump _
    have w204 := single (acs := []) (i := condJump .ae 55 2) ha p204 rfl (by decide)
      (show step (condJump .ae 55 2) s204 = s261 from by rw [go,flag,decide_eq_false h12];rfl) rfl ⟨rfl,rfl⟩
    let s264 := xorClear s261 .r9
    have p264 : At e s264 264 := p261.clear (by simp [kept,sysvCalleeSaved])
    have w261 := single (acs := []) (i := clear .r9) ha p261 rfl (by decide)
      (show step (clear .r9) s261 = s264 from clearStep _ _ p261.frame.live) rfl ⟨rfl,rfl⟩
    let s267 := xorClear s264 .r8
    have p267 : At e s267 267 := p264.clear (by simp [kept,sysvCalleeSaved])
    have w264 := single (acs := []) (i := clear .r8) ha p264 rfl (by decide)
      (show step (clear .r8) s264 = s267 from clearStep _ _ p264.frame.live) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w197 (Fragment.append w201 (Fragment.append w204 (Fragment.append w261 w264))))
    refine ⟨s267,?_,Or.inl ⟨⟨hdr,Or.inr ⟨dir,Or.inl (Nat.le_of_not_lt h12)⟩⟩,p267,?_,?_,?_⟩⟩
    · simp only [rows12,data12,ite_eq_right h12]
      exact final
    · simp (config := {decide := true}) only [s267,s264,s261,s204,s201,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r12,r14] <;> simp [position,length,total,h7,
        Nat.not_lt.mpr (Nat.le_of_not_lt h12),addr]
    · simp (config := {decide := true}) only [s267,s264,s261,s204,s201,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r12,r14] <;> simp [position,length,total,h7,
        Nat.not_lt.mpr (Nat.le_of_not_lt h12),addr]
    · simp (config := {decide := true}) only [s267,s264,s261,s204,s201,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r12,r14] <;> simp [position,length,total,h7,
        Nat.not_lt.mpr (Nat.le_of_not_lt h12),addr]
  let s206 := next s204 2
  have p206 : At e s206 206 := p204.next _
  have w204 := single (acs := []) (i := condJump .ae 55 2) ha p204 rfl (by decide)
    (show step (condJump .ae 55 2) s204 = s206 from by rw [go,flag,decide_eq_true h12];rfl) rfl ⟨rfl,rfl⟩
  have next9 : get s206 .r8 = addr (extent m a) := by
    simp (config := {decide := true}) only [s206,s204,s201,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r12,r14] <;> rfl
  have next10 : get s206 .r9 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s206,s204,s201,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r12,r14] <;> rfl
  have next12 : get s206 .r10 = addr (base m a) := by
    simp (config := {decide := true}) only [s206,s204,s201,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r12,r14] <;> rfl
  have next13 : get s206 .rcx = addr (index m a) := by
    simp (config := {decide := true}) only [s206,s204,s201,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r12,r14] <;> rfl
  have next14 : get s206 .r11 = addr (entries m a) := by
    simp (config := {decide := true}) only [s206,s204,s201,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r12,r14] <;> rfl
  obtain ⟨t,post,res⟩ := run13 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p206 next9 next10 next12 next13 next14
  have final := Fragment.append (Fragment.append w197 (Fragment.append w201 w204)) post
  refine ⟨t,?_,res⟩
  simp only [rows12,data12,ite_eq_left h12]
  exact final

theorem run11 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0)
    {s183 : Cpu} (p183 : At e s183 183)
    (r1 : get s183 .rsi = addr a.query)
    (r9 : get s183 .r8 = addr (extent m a))
    (r10 : get s183 .r9 = addr (listPos m a))
    (r11 : get s183 .rax = addr (table m a))
    (r12 : get s183 .r10 = addr (base m a))
    (r14 : get s183 .r11 = addr (entries m a)) :
    ∃ t, Fragment a.preset e s183 t (rows11 m a) (data11 m a) ∧ Outcome e m a t := by
  let s186 := next (put s183 .rcx (get s183 .r11)) 3
  have p186 : At e s186 186 := (p183.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next _
  have w183 := single (acs := []) (i := copyReg .rcx .r11) ha p183 rfl (by decide)
    (show step (copyReg .rcx .r11) s183 = s186 from movStep _ _ _ p183.frame.live) rfl ⟨rfl,rfl⟩
  let s189 := addResult s186 .rcx (get s186 .rcx) 3
  have p189 : At e s189 189 := p186.add (by simp [kept,sysvCalleeSaved]) _ _
  have w186 := single (acs := []) (i := binReg .add .rcx .rcx) ha p186 rfl (by decide)
    (show step (binReg .add .rcx .rcx) s186 = s189 from addStep _ _ _ p186.frame.live) rfl ⟨rfl,rfl⟩
  let s192 := addResult s189 .rcx (get s189 .rcx) 3
  have p192 : At e s192 192 := p189.add (by simp [kept,sysvCalleeSaved]) _ _
  have w189 := single (acs := []) (i := binReg .add .rcx .rcx) ha p189 rfl (by decide)
    (show step (binReg .add .rcx .rcx) s189 = s192 from addStep _ _ _ p189.frame.live) rfl ⟨rfl,rfl⟩
  let s195 := compared s192 (Flags.sub .q (get s192 .rcx) (get s192 .rax) s192.flags) 3
  have p195 : At e s195 195 := (p192.flags (f := (Flags.sub .q (get s192 .rcx) (get s192 .rax) s192.flags)) rfl).next _
  have w192 := single (acs := []) (i := binReg .cmp .rcx .rax) ha p192 rfl (by decide)
    (show step (binReg .cmp .rcx .rax) s192 = s195 from cmpReg _ _ _ p192.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s195.flags = !decide (table m a ≤ entries m a * 4) := by
    change Cc.b.eval (Flags.sub .q (get s192 .rcx) (get s192 .rax) s192.flags) = _
    have x : get s192 .rcx = addr (entries m a * 4) := by
      simp (config := {decide := true}) only [s192,s189,s186,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
          readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12,r14]
      rw [addrPlus,addrPlus,show entries m a + entries m a + (entries m a + entries m a) = entries m a * 4 by omega]
    have y : (get s192 .rax) = addr (table m a) := by simp (config := {decide := true}) only [s192,s189,s186,getShift,
        readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12,
        r14] <;> rfl
    rw [x,y]
    exact flagB (byteCountLt ..) (Nat.lt_trans (tableLt ..) (by decide)) _
  have go := branchLong (c := .b) (target := 281) ha p195 2 84 (by decide) (by decide)
  by_cases h11 : table m a ≤ entries m a * 4
  case neg =>
    let s281 := relocate s195 (e.base + addr 281)
    have p281 : At e s281 281 := p195.jump _
    have w195 := single (acs := []) (i := condJump .b 84 2) ha p195 rfl (by decide)
      (show step (condJump .b 84 2) s195 = s281 from by rw [go,flag,decide_eq_false h11];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w183 (Fragment.append w186 (Fragment.append w189 (Fragment.append w192 w195))))
    refine ⟨s281,?_,Or.inr ⟨reject11 h7 h11,p281⟩⟩
    simp only [rows11,data11,ite_eq_right h11]
    exact final
  let s197 := next s195 2
  have p197 : At e s197 197 := p195.next _
  have w195 := single (acs := []) (i := condJump .b 84 2) ha p195 rfl (by decide)
    (show step (condJump .b 84 2) s195 = s197 from by rw [go,flag,decide_eq_true h11];rfl) rfl ⟨rfl,rfl⟩
  have next1 : get s197 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s197,s195,s192,s189,s186,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12,r14] <;> rfl
  have next9 : get s197 .r8 = addr (extent m a) := by
    simp (config := {decide := true}) only [s197,s195,s192,s189,s186,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12,r14] <;> rfl
  have next10 : get s197 .r9 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s197,s195,s192,s189,s186,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12,r14] <;> rfl
  have next12 : get s197 .r10 = addr (base m a) := by
    simp (config := {decide := true}) only [s197,s195,s192,s189,s186,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12,r14] <;> rfl
  have next14 : get s197 .r11 = addr (entries m a) := by
    simp (config := {decide := true}) only [s197,s195,s192,s189,s186,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12,r14] <;> rfl
  obtain ⟨t,post,res⟩ := run12 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 p197 next1 next9 next10 next12 next14
  have final := Fragment.append (Fragment.append w183 (Fragment.append w186 (Fragment.append w189 (Fragment.append w192 w195)))) post
  refine ⟨t,?_,res⟩
  simp only [rows11,data11,ite_eq_left h11]
  exact final

theorem run10 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a)
    {s171 : Cpu} (p171 : At e s171 171)
    (r1 : get s171 .rsi = addr a.query)
    (r9 : get s171 .r8 = addr (extent m a))
    (r10 : get s171 .r9 = addr (listPos m a))
    (r11 : get s171 .rax = addr (table m a))
    (r12 : get s171 .r10 = addr (base m a)) :
    ∃ t, Fragment a.preset e s171 t (rows10 m a) (data10 m a) ∧ Outcome e m a t := by
  let s174 := next (put s171 .r11 (get s171 .rax)) 3
  have p174 : At e s174 174 := (p171.write (d := .r11) (by simp [kept,sysvCalleeSaved]) _).next _
  have w171 := single (acs := []) (i := copyReg .r11 .rax) ha p171 rfl (by decide)
    (show step (copyReg .r11 .rax) s171 = s174 from movStep _ _ _ p171.frame.live) rfl ⟨rfl,rfl⟩
  let s178 := shifted s174
  have p178 : At e s178 178 := p174.scale
  have w174 := single (acs := []) (i := shrink) ha p174 rfl (by decide)
    (show step (shrink) s174 = s178 from scaleStep _ p174.frame.live) rfl ⟨rfl,rfl⟩
  let s181 := tested s178 .r11
  have p181 : At e s181 181 := p178.testedAt .r11
  have w178 := single (acs := []) (i := binReg .test .r11 .r11) ha p178 rfl (by decide)
    (show step (binReg .test .r11 .r11) s178 = s181 from doTest _ _ p178.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.e.eval s181.flags = !decide (entries m a ≠ 0) := by
    apply flagE (Nat.lt_trans (entriesLt ..) (by decide)) s178 .r11
    simp (config := {decide := true}) only [s178,s174,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12]
    exact quarter ..
  have go := branchLong (c := .e) (target := 281) ha p181 2 98 (by decide) (by decide)
  by_cases h10 : entries m a ≠ 0
  case neg =>
    let s281 := relocate s181 (e.base + addr 281)
    have p281 : At e s281 281 := p181.jump _
    have w181 := single (acs := []) (i := condJump .e 98 2) ha p181 rfl (by decide)
      (show step (condJump .e 98 2) s181 = s281 from by rw [go,flag,decide_eq_false h10];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w171 (Fragment.append w174 (Fragment.append w178 w181)))
    refine ⟨s281,?_,Or.inr ⟨reject10 h7 h10,p281⟩⟩
    simp only [rows10,data10,ite_eq_right h10]
    exact final
  let s183 := next s181 2
  have p183 : At e s183 183 := p181.next _
  have w181 := single (acs := []) (i := condJump .e 98 2) ha p181 rfl (by decide)
    (show step (condJump .e 98 2) s181 = s183 from by rw [go,flag,decide_eq_true h10];rfl) rfl ⟨rfl,rfl⟩
  have next1 : get s183 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s183,s181,s178,s174,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12] <;> rfl
  have next9 : get s183 .r8 = addr (extent m a) := by
    simp (config := {decide := true}) only [s183,s181,s178,s174,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12] <;> rfl
  have next10 : get s183 .r9 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s183,s181,s178,s174,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12] <;> rfl
  have next11 : get s183 .rax = addr (table m a) := by
    simp (config := {decide := true}) only [s183,s181,s178,s174,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12] <;> rfl
  have next12 : get s183 .r10 = addr (base m a) := by
    simp (config := {decide := true}) only [s183,s181,s178,s174,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12] <;> rfl
  have next14 : get s183 .r11 = addr (entries m a) := by
    simp (config := {decide := true}) only [s183,s181,s178,s174,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r1,r9,r10,r11,r12]
    exact quarter ..
  obtain ⟨t,post,res⟩ := run11 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 p183 next1 next9 next10 next11 next12 next14
  have final := Fragment.append (Fragment.append w171 (Fragment.append w174 (Fragment.append w178 w181))) post
  refine ⟨t,?_,res⟩
  simp only [rows10,data10,ite_eq_left h10]
  exact final

theorem run9 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0) (h8 : 4 ≤ extent m a)
    {s157 : Cpu} (p157 : At e s157 157)
    (r0 : get s157 .rdi = addr a.view)
    (r1 : get s157 .rsi = addr a.query)
    (r9 : get s157 .r8 = addr (extent m a))
    (r10 : get s157 .r9 = addr (listPos m a)) :
    ∃ t, Fragment a.preset e s157 t (rows9 m a) (data9 m a) ∧ Outcome e m a t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  let s160 := next (put s157 .r10 (get s157 .rdi)) 3
  have p160 : At e s160 160 := (p157.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next _
  have w157 := single (acs := []) (i := copyReg .r10 .rdi) ha p157 rfl (by decide)
    (show step (copyReg .r10 .rdi) s157 = s160 from movStep _ _ _ p157.frame.live) rfl ⟨rfl,rfl⟩
  let s163 := addResult s160 .r10 (get s160 .r9) 3
  have p163 : At e s163 163 := p160.add (by simp [kept,sysvCalleeSaved]) _ _
  have w160 := single (acs := []) (i := binReg .add .r10 .r9) ha p160 rfl (by decide)
    (show step (binReg .add .r10 .r9) s160 = s163 from addStep _ _ _ p160.frame.live) rfl ⟨rfl,rfl⟩
  have loc163 : get s163 .r10 + addr 0 = addr (base m a) := by
    simp (config := {decide := true}) only [s163,s160,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  have fit163 : Fits (base m a) 4 := by
    have := he.viewFits
    have := he.capacity
    have := he.selector
    unfold Fits
    unfold Fits at *
    have := listBound he hdr
    omega
  let s166 := next (put s163 .rax (addr (offset m (base m a)))) 3
  obtain ⟨p166,w163⟩ := loadOffset ha p163 .rax (by simp [kept,sysvCalleeSaved]) 0 (base m a) 3 rfl (by decide) loc163 (fit163)
  have p166 : At e s166 166 := p166
  let s169 := compared s166 (Flags.sub .q (get s166 .r8) (get s166 .rax) s166.flags) 3
  have p169 : At e s169 169 := (p166.flags (f := (Flags.sub .q (get s166 .r8) (get s166 .rax) s166.flags)) rfl).next _
  have w166 := single (acs := []) (i := binReg .cmp .r8 .rax) ha p166 rfl (by decide)
    (show step (binReg .cmp .r8 .rax) s166 = s169 from cmpReg _ _ _ p166.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s169.flags = !decide (table m a ≤ extent m a) := by
    change Cc.b.eval (Flags.sub .q (get s166 .r8) (get s166 .rax) s166.flags) = _
    have x : get s166 .r8 = addr (extent m a) := by
      simp (config := {decide := true}) only [s166,s163,s160,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
          readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
    have y : (get s166 .rax) = addr (table m a) := by simp (config := {decide := true}) only [s166,s163,s160,getShift,
        readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
    rw [x,y]
    exact flagB (extentLt ..) (Nat.lt_trans (tableLt ..) (by decide)) _
  have go := branchLong (c := .b) (target := 281) ha p169 2 110 (by decide) (by decide)
  by_cases h9 : table m a ≤ extent m a
  case neg =>
    let s281 := relocate s169 (e.base + addr 281)
    have p281 : At e s281 281 := p169.jump _
    have w169 := single (acs := []) (i := condJump .b 110 2) ha p169 rfl (by decide)
      (show step (condJump .b 110 2) s169 = s281 from by rw [go,flag,decide_eq_false h9];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w157 (Fragment.append w160 (Fragment.append w163 (Fragment.append w166 w169))))
    refine ⟨s281,?_,Or.inr ⟨reject9 h7 h9,p281⟩⟩
    simp only [rows9,data9,ite_eq_right h9]
    exact final
  let s171 := next s169 2
  have p171 : At e s171 171 := p169.next _
  have w169 := single (acs := []) (i := condJump .b 110 2) ha p169 rfl (by decide)
    (show step (condJump .b 110 2) s169 = s171 from by rw [go,flag,decide_eq_true h9];rfl) rfl ⟨rfl,rfl⟩
  have next1 : get s171 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s171,s169,s166,s163,s160,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next9 : get s171 .r8 = addr (extent m a) := by
    simp (config := {decide := true}) only [s171,s169,s166,s163,s160,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next10 : get s171 .r9 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s171,s169,s166,s163,s160,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next11 : get s171 .rax = addr (table m a) := by
    simp (config := {decide := true}) only [s171,s169,s166,s163,s160,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next12 : get s171 .r10 = addr (base m a) := by
    simp (config := {decide := true}) only [s171,s169,s166,s163,s160,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10]
    exact addrPlus ..
  obtain ⟨t,post,res⟩ := run10 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 p171 next1 next9 next10 next11 next12
  have final := Fragment.append (Fragment.append w157 (Fragment.append w160 (Fragment.append w163 (Fragment.append w166 w169)))) post
  refine ⟨t,?_,res⟩
  simp only [rows9,data9,ite_eq_left h9]
  exact final

theorem run8 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
    {s151 : Cpu} (p151 : At e s151 151)
    (r0 : get s151 .rdi = addr a.view)
    (r1 : get s151 .rsi = addr a.query)
    (r9 : get s151 .r8 = addr (extent m a))
    (r10 : get s151 .r9 = addr (listPos m a)) :
    ∃ t, Fragment a.preset e s151 t (rows8 m a) (data8 m a) ∧ Outcome e m a t := by
  let s155 := compared s151 (Flags.sub .q (get s151 .r8) 4 s151.flags) 4
  have p155 : At e s155 155 := (p151.flags (f := (Flags.sub .q (get s151 .r8) 4 s151.flags)) rfl).next _
  have w151 := single (acs := []) (i := immediate .cmp .r8 4 4) ha p151 rfl (by decide)
    (show step (immediate .cmp .r8 4 4) s151 = s155 from cmpImm _ _ _ p151.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s155.flags = !decide (4 ≤ extent m a) := by
    change Cc.b.eval (Flags.sub .q (get s151 .r8) 4 s151.flags) = _
    have x : get s151 .r8 = addr (extent m a) := by
      simp (config := {decide := true}) only [getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,
          readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
    rw [x]
    exact flagB (extentLt ..) (by decide) _
  have go := branchLong (c := .b) (target := 281) ha p155 2 124 (by decide) (by decide)
  by_cases h8 : 4 ≤ extent m a
  case neg =>
    let s281 := relocate s155 (e.base + addr 281)
    have p281 : At e s281 281 := p155.jump _
    have w155 := single (acs := []) (i := condJump .b 124 2) ha p155 rfl (by decide)
      (show step (condJump .b 124 2) s155 = s281 from by rw [go,flag,decide_eq_false h8];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w151 w155)
    refine ⟨s281,?_,Or.inr ⟨reject8 h7 h8,p281⟩⟩
    simp only [rows8,data8,ite_eq_right h8]
    exact final
  let s157 := next s155 2
  have p157 : At e s157 157 := p155.next _
  have w155 := single (acs := []) (i := condJump .b 124 2) ha p155 rfl (by decide)
    (show step (condJump .b 124 2) s155 = s157 from by rw [go,flag,decide_eq_true h8];rfl) rfl ⟨rfl,rfl⟩
  have next0 : get s157 .rdi = addr a.view := by
    simp (config := {decide := true}) only [s157,s155,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next1 : get s157 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s157,s155,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next9 : get s157 .r8 = addr (extent m a) := by
    simp (config := {decide := true}) only [s157,s155,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next10 : get s157 .r9 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s157,s155,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  obtain ⟨t,post,res⟩ := run9 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 p157 next0 next1 next9 next10
  have final := Fragment.append (Fragment.append w151 w155) post
  refine ⟨t,?_,res⟩
  simp only [rows8,data8,ite_eq_left h8]
  exact final

theorem run7 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a)
    {s137 : Cpu} (p137 : At e s137 137)
    (r0 : get s137 .rdi = addr a.view)
    (r1 : get s137 .rsi = addr a.query)
    (r10 : get s137 .r9 = addr (bodyPos m a))
    (r11 : get s137 .rax = addr (limit m a))
    (r14 : get s137 .r11 = addr (first m a)) :
    ∃ t, Fragment a.preset e s137 t (rows7 m a) (data7 m a) ∧ Outcome e m a t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  let s140 := next (put s137 .r8 (get s137 .rax)) 3
  have p140 : At e s140 140 := (p137.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next _
  have w137 := single (acs := []) (i := copyReg .r8 .rax) ha p137 rfl (by decide)
    (show step (copyReg .r8 .rax) s137 = s140 from movStep _ _ _ p137.frame.live) rfl ⟨rfl,rfl⟩
  let s143 := subResult s140 .r8 (get s140 .r11) 3
  have p143 : At e s143 143 := p140.sub (by simp [kept,sysvCalleeSaved]) _ _
  have w140 := single (acs := []) (i := binReg .sub .r8 .r11) ha p140 rfl (by decide)
    (show step (binReg .sub .r8 .r11) s140 = s143 from subStep _ _ _ p140.frame.live) rfl ⟨rfl,rfl⟩
  let s146 := addResult s143 .r9 (get s143 .r11) 3
  have p146 : At e s146 146 := p143.add (by simp [kept,sysvCalleeSaved]) _ _
  have w143 := single (acs := []) (i := binReg .add .r9 .r11) ha p143 rfl (by decide)
    (show step (binReg .add .r9 .r11) s143 = s146 from addStep _ _ _ p143.frame.live) rfl ⟨rfl,rfl⟩
  let s149 := tested s146 .r8
  have p149 : At e s149 149 := p146.testedAt .r8
  have w146 := single (acs := []) (i := binReg .test .r8 .r8) ha p146 rfl (by decide)
    (show step (binReg .test .r8 .r8) s146 = s149 from doTest _ _ p146.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.e.eval s149.flags = !decide (extent m a ≠ 0) := by
    apply flagE (extentLt ..) s146 .r8
    simp (config := {decide := true}) only [s146,s143,s140,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r10,r11,r14]
    exact diff (Nat.lt_trans (offsetLt ..) (by decide)) h5
  have go := branchLong (c := .e) (target := 258) ha p149 2 107 (by decide) (by decide)
  by_cases h7 : extent m a ≠ 0
  case neg =>
    let s258 := relocate s149 (e.base + addr 258)
    have p258 : At e s258 258 := p149.jump _
    have w149 := single (acs := []) (i := condJump .e 107 2) ha p149 rfl (by decide)
      (show step (condJump .e 107 2) s149 = s258 from by rw [go,flag,decide_eq_false h7];rfl) rfl ⟨rfl,rfl⟩
    let s261 := xorClear s258 .r11
    have p261 : At e s261 261 := p258.clear (by simp [kept,sysvCalleeSaved])
    have w258 := single (acs := []) (i := clear .r11) ha p258 rfl (by decide)
      (show step (clear .r11) s258 = s261 from clearStep _ _ p258.frame.live) rfl ⟨rfl,rfl⟩
    let s264 := xorClear s261 .r9
    have p264 : At e s264 264 := p261.clear (by simp [kept,sysvCalleeSaved])
    have w261 := single (acs := []) (i := clear .r9) ha p261 rfl (by decide)
      (show step (clear .r9) s261 = s264 from clearStep _ _ p261.frame.live) rfl ⟨rfl,rfl⟩
    let s267 := xorClear s264 .r8
    have p267 : At e s267 267 := p264.clear (by simp [kept,sysvCalleeSaved])
    have w264 := single (acs := []) (i := clear .r8) ha p264 rfl (by decide)
      (show step (clear .r8) s264 = s267 from clearStep _ _ p264.frame.live) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w137 (Fragment.append w140 (Fragment.append w143 (Fragment.append w146
        (Fragment.append w149 (Fragment.append w258 (Fragment.append w261 w264)))))))
    refine ⟨s267,?_,Or.inl ⟨⟨hdr,Or.inl (Decidable.of_not_not h7)⟩,p267,?_,?_,?_⟩⟩
    · simp only [rows7,data7,ite_eq_right h7]
      exact final
    · simp (config := {decide := true}) only [s267,s264,s261,s258,s149,s146,s143,s140,getShift,readCompared,readAdd,readSub,
        getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r10,r11,r14] <;> simp [position,length,
        total,show extent m a = 0 from Decidable.of_not_not h7,addr]
    · simp (config := {decide := true}) only [s267,s264,s261,s258,s149,s146,s143,s140,getShift,readCompared,readAdd,readSub,
        getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r10,r11,r14] <;> simp [position,length,
        total,show extent m a = 0 from Decidable.of_not_not h7,addr]
    · simp (config := {decide := true}) only [s267,s264,s261,s258,s149,s146,s143,s140,getShift,readCompared,readAdd,readSub,
        getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r10,r11,r14] <;> simp [position,length,
        total,show extent m a = 0 from Decidable.of_not_not h7,addr]
  let s151 := next s149 2
  have p151 : At e s151 151 := p149.next _
  have w149 := single (acs := []) (i := condJump .e 107 2) ha p149 rfl (by decide)
    (show step (condJump .e 107 2) s149 = s151 from by rw [go,flag,decide_eq_true h7];rfl) rfl ⟨rfl,rfl⟩
  have next0 : get s151 .rdi = addr a.view := by
    simp (config := {decide := true}) only [s151,s149,s146,s143,s140,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r10,r11,r14] <;> rfl
  have next1 : get s151 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s151,s149,s146,s143,s140,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r10,r11,r14] <;> rfl
  have next9 : get s151 .r8 = addr (extent m a) := by
    simp (config := {decide := true}) only [s151,s149,s146,s143,s140,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r10,r11,r14]
    exact diff (Nat.lt_trans (offsetLt ..) (by decide)) h5
  have next10 : get s151 .r9 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s151,s149,s146,s143,s140,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r10,r11,r14]
    exact addrPlus ..
  obtain ⟨t,post,res⟩ := run8 he ha h0 h1 h2 h3 h4 h5 h6 h7 p151 next0 next1 next9 next10
  have final := Fragment.append (Fragment.append w137 (Fragment.append w140 (Fragment.append w143 (Fragment.append w146 w149)))) post
  refine ⟨t,?_,res⟩
  simp only [rows7,data7,ite_eq_left h7]
  exact final

theorem run6 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a)
    {s128 : Cpu} (p128 : At e s128 128)
    (r0 : get s128 .rdi = addr a.view)
    (r1 : get s128 .rsi = addr a.query)
    (r9 : get s128 .r8 = addr (bodyLen m a))
    (r10 : get s128 .r9 = addr (bodyPos m a))
    (r11 : get s128 .rax = addr (limit m a))
    (r14 : get s128 .r11 = addr (first m a)) :
    ∃ t, Fragment a.preset e s128 t (rows6 m a) (data6 m a) ∧ Outcome e m a t := by
  let s131 := compared s128 (Flags.sub .q (get s128 .r8) (get s128 .rax) s128.flags) 3
  have p131 : At e s131 131 := (p128.flags (f := (Flags.sub .q (get s128 .r8) (get s128 .rax) s128.flags)) rfl).next _
  have w128 := single (acs := []) (i := binReg .cmp .r8 .rax) ha p128 rfl (by decide)
    (show step (binReg .cmp .r8 .rax) s128 = s131 from cmpReg _ _ _ p128.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s131.flags = !decide (limit m a ≤ bodyLen m a) := by
    change Cc.b.eval (Flags.sub .q (get s128 .r8) (get s128 .rax) s128.flags) = _
    have x : get s128 .r8 = addr (bodyLen m a) := by
      simp (config := {decide := true}) only [getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,
          readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11,r14] <;> rfl
    have y : (get s128 .rax) = addr (limit m a) := by simp (config := {decide := true}) only [getShift,readCompared,readAdd,
        readSub,getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11,r14] <;> rfl
    rw [x,y]
    exact flagB (bodyLt ..) (Nat.lt_trans (offsetLt ..) (by decide)) _
  have go := branchLong (c := .b) (target := 281) ha p131 6 144 (by decide) (by decide)
  by_cases h6 : limit m a ≤ bodyLen m a
  case neg =>
    let s281 := relocate s131 (e.base + addr 281)
    have p281 : At e s281 281 := p131.jump _
    have w131 := single (acs := []) (i := condJump .b 144 6) ha p131 rfl (by decide)
      (show step (condJump .b 144 6) s131 = s281 from by rw [go,flag,decide_eq_false h6];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w128 w131)
    refine ⟨s281,?_,Or.inr ⟨reject6 h6,p281⟩⟩
    simp only [rows6,data6,ite_eq_right h6]
    exact final
  let s137 := next s131 6
  have p137 : At e s137 137 := p131.next _
  have w131 := single (acs := []) (i := condJump .b 144 6) ha p131 rfl (by decide)
    (show step (condJump .b 144 6) s131 = s137 from by rw [go,flag,decide_eq_true h6];rfl) rfl ⟨rfl,rfl⟩
  have next0 : get s137 .rdi = addr a.view := by
    simp (config := {decide := true}) only [s137,s131,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11,r14] <;> rfl
  have next1 : get s137 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s137,s131,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11,r14] <;> rfl
  have next10 : get s137 .r9 = addr (bodyPos m a) := by
    simp (config := {decide := true}) only [s137,s131,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11,r14] <;> rfl
  have next11 : get s137 .rax = addr (limit m a) := by
    simp (config := {decide := true}) only [s137,s131,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11,r14] <;> rfl
  have next14 : get s137 .r11 = addr (first m a) := by
    simp (config := {decide := true}) only [s137,s131,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11,r14] <;> rfl
  obtain ⟨t,post,res⟩ := run7 he ha h0 h1 h2 h3 h4 h5 h6 p137 next0 next1 next10 next11 next14
  have final := Fragment.append (Fragment.append w128 w131) post
  refine ⟨t,?_,res⟩
  simp only [rows6,data6,ite_eq_left h6]
  exact final

theorem run5 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a) (h4 : 216 ≤ bodyLen m a)
    {s93 : Cpu} (p93 : At e s93 93)
    (r0 : get s93 .rdi = addr a.view)
    (r1 : get s93 .rsi = addr a.query)
    (r9 : get s93 .r8 = addr (bodyLen m a))
    (r10 : get s93 .r9 = addr (bodyPos m a)) :
    ∃ t, Fragment a.preset e s93 t (rows5 m a) (data5 m a) ∧ Outcome e m a t := by
  let s96 := next (put s93 .rcx (addr (field m a))) 3
  obtain ⟨p96,w93⟩ := queryLoad he ha p93 r1 0 3 rfl (by decide) (by decide)
  have p96 : At e s96 96 := p96
  let s99 := next (put s96 .r10 (get s96 .rdi)) 3
  have p99 : At e s99 99 := (p96.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next _
  have w96 := single (acs := []) (i := copyReg .r10 .rdi) ha p96 rfl (by decide)
    (show step (copyReg .r10 .rdi) s96 = s99 from movStep _ _ _ p96.frame.live) rfl ⟨rfl,rfl⟩
  let s102 := addResult s99 .r10 (get s99 .r9) 3
  have p102 : At e s102 102 := p99.add (by simp [kept,sysvCalleeSaved]) _ _
  have w99 := single (acs := []) (i := binReg .add .r10 .r9) ha p99 rfl (by decide)
    (show step (binReg .add .r10 .r9) s99 = s102 from addStep _ _ _ p99.frame.live) rfl ⟨rfl,rfl⟩
  let s105 := addResult s102 .r10 (get s102 .rcx) 3
  have p105 : At e s105 105 := p102.add (by simp [kept,sysvCalleeSaved]) _ _
  have w102 := single (acs := []) (i := binReg .add .r10 .rcx) ha p102 rfl (by decide)
    (show step (binReg .add .r10 .rcx) s102 = s105 from addStep _ _ _ p102.frame.live) rfl ⟨rfl,rfl⟩
  have loc105 : get s105 .r10 + addr 204 = addr (directory m a+204) := by
    simp (config := {decide := true}) only [s105,s102,s99,s96,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  have fit105 : Fits (directory m a+204) 4 := by
    have := he.viewFits
    have := he.capacity
    have := he.selector
    unfold Fits
    unfold Fits at *
    simp only [directory,bodyPos,msgPos,bodyLen,rest] at *
    omega
  let s112 := next (put s105 .r11 (addr (offset m (directory m a+204)))) 7
  obtain ⟨p112,w105⟩ := loadOffset ha p105 .r11 (by simp [kept,sysvCalleeSaved]) 204 (directory m a+204) 7 rfl (by decide) loc105 (fit105)
  have p112 : At e s112 112 := p112
  have loc112 : get s112 .r10 + addr 208 = addr (directory m a+208) := by
    simp (config := {decide := true}) only [s112,s105,s102,s99,s96,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  have fit112 : Fits (directory m a+208) 4 := by
    have := he.viewFits
    have := he.capacity
    have := he.selector
    unfold Fits
    unfold Fits at *
    simp only [directory,bodyPos,msgPos,bodyLen,rest] at *
    omega
  let s119 := next (put s112 .rax (addr (offset m (directory m a+208)))) 7
  obtain ⟨p119,w112⟩ := loadOffset ha p112 .rax (by simp [kept,sysvCalleeSaved]) 208 (directory m a+208) 7 rfl (by decide) loc112 (fit112)
  have p119 : At e s119 119 := p119
  let s122 := compared s119 (Flags.sub .q (get s119 .rax) (get s119 .r11) s119.flags) 3
  have p122 : At e s122 122 := (p119.flags (f := (Flags.sub .q (get s119 .rax) (get s119 .r11) s119.flags)) rfl).next _
  have w119 := single (acs := []) (i := binReg .cmp .rax .r11) ha p119 rfl (by decide)
    (show step (binReg .cmp .rax .r11) s119 = s122 from cmpReg _ _ _ p119.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s122.flags = !decide (first m a ≤ limit m a) := by
    change Cc.b.eval (Flags.sub .q (get s119 .rax) (get s119 .r11) s119.flags) = _
    have x : get s119 .rax = addr (limit m a) := by
      simp (config := {decide := true}) only [s119,s112,s105,s102,s99,s96,getShift,readCompared,readAdd,readSub,getTest,
          getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
    have y : (get s119 .r11) = addr (first m a) := by simp (config := {decide := true}) only [s119,s112,s105,s102,s99,s96,
        getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,
        r10] <;> rfl
    rw [x,y]
    exact flagB (Nat.lt_trans (offsetLt ..) (by decide)) (Nat.lt_trans (offsetLt ..) (by decide)) _
  have go := branchLong (c := .b) (target := 281) ha p122 6 153 (by decide) (by decide)
  by_cases h5 : first m a ≤ limit m a
  case neg =>
    let s281 := relocate s122 (e.base + addr 281)
    have p281 : At e s281 281 := p122.jump _
    have w122 := single (acs := []) (i := condJump .b 153 6) ha p122 rfl (by decide)
      (show step (condJump .b 153 6) s122 = s281 from by rw [go,flag,decide_eq_false h5];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w93 (Fragment.append w96 (Fragment.append w99 (Fragment.append w102
        (Fragment.append w105 (Fragment.append w112 (Fragment.append w119 w122)))))))
    refine ⟨s281,?_,Or.inr ⟨reject5 h5,p281⟩⟩
    simp only [rows5,data5,ite_eq_right h5]
    exact final
  let s128 := next s122 6
  have p128 : At e s128 128 := p122.next _
  have w122 := single (acs := []) (i := condJump .b 153 6) ha p122 rfl (by decide)
    (show step (condJump .b 153 6) s122 = s128 from by rw [go,flag,decide_eq_true h5];rfl) rfl ⟨rfl,rfl⟩
  have next0 : get s128 .rdi = addr a.view := by
    simp (config := {decide := true}) only [s128,s122,s119,s112,s105,s102,s99,s96,getShift,readCompared,readAdd,readSub,
        getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next1 : get s128 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s128,s122,s119,s112,s105,s102,s99,s96,getShift,readCompared,readAdd,readSub,
        getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next9 : get s128 .r8 = addr (bodyLen m a) := by
    simp (config := {decide := true}) only [s128,s122,s119,s112,s105,s102,s99,s96,getShift,readCompared,readAdd,readSub,
        getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next10 : get s128 .r9 = addr (bodyPos m a) := by
    simp (config := {decide := true}) only [s128,s122,s119,s112,s105,s102,s99,s96,getShift,readCompared,readAdd,readSub,
        getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next11 : get s128 .rax = addr (limit m a) := by
    simp (config := {decide := true}) only [s128,s122,s119,s112,s105,s102,s99,s96,getShift,readCompared,readAdd,readSub,
        getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next14 : get s128 .r11 = addr (first m a) := by
    simp (config := {decide := true}) only [s128,s122,s119,s112,s105,s102,s99,s96,getShift,readCompared,readAdd,readSub,
        getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  obtain ⟨t,post,res⟩ := run6 he ha h0 h1 h2 h3 h4 h5 p128 next0 next1 next9 next10 next11 next14
  have final := Fragment.append (Fragment.append w93 (Fragment.append w96 (Fragment.append w99
      (Fragment.append w102 (Fragment.append w105 (Fragment.append w112 (Fragment.append w119 w122))))))) post
  refine ⟨t,?_,res⟩
  simp only [rows5,data5,ite_eq_left h5]
  exact final

theorem run4 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
    {s74 : Cpu} (p74 : At e s74 74)
    (r0 : get s74 .rdi = addr a.view)
    (r1 : get s74 .rsi = addr a.query)
    (r9 : get s74 .r8 = addr (rest m a))
    (r10 : get s74 .r9 = addr (msgPos m a))
    (r11 : get s74 .rax = addr (inner m a)) :
    ∃ t, Fragment a.preset e s74 t (rows4 m a) (data4 m a) ∧ Outcome e m a t := by
  let s77 := addResult s74 .r9 (get s74 .rax) 3
  have p77 : At e s77 77 := p74.add (by simp [kept,sysvCalleeSaved]) _ _
  have w74 := single (acs := []) (i := binReg .add .r9 .rax) ha p74 rfl (by decide)
    (show step (binReg .add .r9 .rax) s74 = s77 from addStep _ _ _ p74.frame.live) rfl ⟨rfl,rfl⟩
  let s80 := subResult s77 .r8 (get s77 .rax) 3
  have p80 : At e s80 80 := p77.sub (by simp [kept,sysvCalleeSaved]) _ _
  have w77 := single (acs := []) (i := binReg .sub .r8 .rax) ha p77 rfl (by decide)
    (show step (binReg .sub .r8 .rax) s77 = s80 from subStep _ _ _ p77.frame.live) rfl ⟨rfl,rfl⟩
  let s87 := compared s80 (Flags.sub .q (get s80 .r8) 216 s80.flags) 7
  have p87 : At e s87 87 := (p80.flags (f := (Flags.sub .q (get s80 .r8) 216 s80.flags)) rfl).next _
  have w80 := single (acs := []) (i := immediate .cmp .r8 216 7) ha p80 rfl (by decide)
    (show step (immediate .cmp .r8 216 7) s80 = s87 from cmpImm _ _ _ p80.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s87.flags = !decide (216 ≤ bodyLen m a) := by
    change Cc.b.eval (Flags.sub .q (get s80 .r8) 216 s80.flags) = _
    have x : get s80 .r8 = addr (bodyLen m a) := by
      simp (config := {decide := true}) only [s80,s77,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
          readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11]
      exact diff (restLt ..) h3
    rw [x]
    exact flagB (bodyLt ..) (by decide) _
  have go := branchLong (c := .b) (target := 281) ha p87 6 188 (by decide) (by decide)
  by_cases h4 : 216 ≤ bodyLen m a
  case neg =>
    let s281 := relocate s87 (e.base + addr 281)
    have p281 : At e s281 281 := p87.jump _
    have w87 := single (acs := []) (i := condJump .b 188 6) ha p87 rfl (by decide)
      (show step (condJump .b 188 6) s87 = s281 from by rw [go,flag,decide_eq_false h4];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w74 (Fragment.append w77 (Fragment.append w80 w87)))
    refine ⟨s281,?_,Or.inr ⟨reject4 h4,p281⟩⟩
    simp only [rows4,data4,ite_eq_right h4]
    exact final
  let s93 := next s87 6
  have p93 : At e s93 93 := p87.next _
  have w87 := single (acs := []) (i := condJump .b 188 6) ha p87 rfl (by decide)
    (show step (condJump .b 188 6) s87 = s93 from by rw [go,flag,decide_eq_true h4];rfl) rfl ⟨rfl,rfl⟩
  have next0 : get s93 .rdi = addr a.view := by
    simp (config := {decide := true}) only [s93,s87,s80,s77,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
  have next1 : get s93 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s93,s87,s80,s77,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
  have next9 : get s93 .r8 = addr (bodyLen m a) := by
    simp (config := {decide := true}) only [s93,s87,s80,s77,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11]
    exact diff (restLt ..) h3
  have next10 : get s93 .r9 = addr (bodyPos m a) := by
    simp (config := {decide := true}) only [s93,s87,s80,s77,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11]
    exact addrPlus ..
  obtain ⟨t,post,res⟩ := run5 he ha h0 h1 h2 h3 h4 p93 next0 next1 next9 next10
  have final := Fragment.append (Fragment.append w74 (Fragment.append w77 (Fragment.append w80 w87))) post
  refine ⟨t,?_,res⟩
  simp only [rows4,data4,ite_eq_left h4]
  exact final

theorem run3 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a)
    {s52 : Cpu} (p52 : At e s52 52)
    (r0 : get s52 .rdi = addr a.view)
    (r1 : get s52 .rsi = addr a.query)
    (r9 : get s52 .r8 = addr (rest m a))
    (r10 : get s52 .r9 = addr (start m a))
    (r11 : get s52 .rax = addr (message m a)) :
    ∃ t, Fragment a.preset e s52 t (rows3 m a) (data3 m a) ∧ Outcome e m a t := by
  let s55 := addResult s52 .r9 (get s52 .rax) 3
  have p55 : At e s55 55 := p52.add (by simp [kept,sysvCalleeSaved]) _ _
  have w52 := single (acs := []) (i := binReg .add .r9 .rax) ha p52 rfl (by decide)
    (show step (binReg .add .r9 .rax) s52 = s55 from addStep _ _ _ p52.frame.live) rfl ⟨rfl,rfl⟩
  let s58 := next (put s55 .r10 (get s55 .rdi)) 3
  have p58 : At e s58 58 := (p55.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next _
  have w55 := single (acs := []) (i := copyReg .r10 .rdi) ha p55 rfl (by decide)
    (show step (copyReg .r10 .rdi) s55 = s58 from movStep _ _ _ p55.frame.live) rfl ⟨rfl,rfl⟩
  let s61 := addResult s58 .r10 (get s58 .r9) 3
  have p61 : At e s61 61 := p58.add (by simp [kept,sysvCalleeSaved]) _ _
  have w58 := single (acs := []) (i := binReg .add .r10 .r9) ha p58 rfl (by decide)
    (show step (binReg .add .r10 .r9) s58 = s61 from addStep _ _ _ p58.frame.live) rfl ⟨rfl,rfl⟩
  have loc61 : get s61 .r10 + addr 80 = addr (a.view+msgPos m a+80) := by
    simp (config := {decide := true}) only [s61,s58,s55,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  let s65 := next (put s61 .rax (addr (offset m (a.view+msgPos m a+80)))) 4
  obtain ⟨p65,w61⟩ := loadOffset ha p61 .rax (by simp [kept,sysvCalleeSaved]) 80 (a.view+msgPos m a+80) 4 rfl (by decide) loc61 (innerFit he h2)
  have p65 : At e s65 65 := p65
  let s68 := compared s65 (Flags.sub .q (get s65 .r8) (get s65 .rax) s65.flags) 3
  have p68 : At e s68 68 := (p65.flags (f := (Flags.sub .q (get s65 .r8) (get s65 .rax) s65.flags)) rfl).next _
  have w65 := single (acs := []) (i := binReg .cmp .r8 .rax) ha p65 rfl (by decide)
    (show step (binReg .cmp .r8 .rax) s65 = s68 from cmpReg _ _ _ p65.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s68.flags = !decide (inner m a ≤ rest m a) := by
    change Cc.b.eval (Flags.sub .q (get s65 .r8) (get s65 .rax) s65.flags) = _
    have x : get s65 .r8 = addr (rest m a) := by
      simp (config := {decide := true}) only [s65,s61,s58,s55,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
          readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
    have y : (get s65 .rax) = addr (inner m a) := by simp (config := {decide := true}) only [s65,s61,s58,s55,getShift,
        readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
    rw [x,y]
    exact flagB (restLt ..) (Nat.lt_trans (offsetLt ..) (by decide)) _
  have go := branchLong (c := .b) (target := 281) ha p68 6 207 (by decide) (by decide)
  by_cases h3 : inner m a ≤ rest m a
  case neg =>
    let s281 := relocate s68 (e.base + addr 281)
    have p281 : At e s281 281 := p68.jump _
    have w68 := single (acs := []) (i := condJump .b 207 6) ha p68 rfl (by decide)
      (show step (condJump .b 207 6) s68 = s281 from by rw [go,flag,decide_eq_false h3];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w52 (Fragment.append w55 (Fragment.append w58 (Fragment.append w61 (Fragment.append w65 w68)))))
    refine ⟨s281,?_,Or.inr ⟨reject3 h3,p281⟩⟩
    simp only [rows3,data3,ite_eq_right h3]
    exact final
  let s74 := next s68 6
  have p74 : At e s74 74 := p68.next _
  have w68 := single (acs := []) (i := condJump .b 207 6) ha p68 rfl (by decide)
    (show step (condJump .b 207 6) s68 = s74 from by rw [go,flag,decide_eq_true h3];rfl) rfl ⟨rfl,rfl⟩
  have next0 : get s74 .rdi = addr a.view := by
    simp (config := {decide := true}) only [s74,s68,s65,s61,s58,s55,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
  have next1 : get s74 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s74,s68,s65,s61,s58,s55,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
  have next9 : get s74 .r8 = addr (rest m a) := by
    simp (config := {decide := true}) only [s74,s68,s65,s61,s58,s55,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
  have next10 : get s74 .r9 = addr (msgPos m a) := by
    simp (config := {decide := true}) only [s74,s68,s65,s61,s58,s55,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11]
    exact addrPlus ..
  have next11 : get s74 .rax = addr (inner m a) := by
    simp (config := {decide := true}) only [s74,s68,s65,s61,s58,s55,getShift,readCompared,readAdd,readSub,getTest,getClear,
        getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
  obtain ⟨t,post,res⟩ := run4 he ha h0 h1 h2 h3 p74 next0 next1 next9 next10 next11
  have final := Fragment.append (Fragment.append w52 (Fragment.append w55 (Fragment.append w58
      (Fragment.append w61 (Fragment.append w65 w68))))) post
  refine ⟨t,?_,res⟩
  simp only [rows3,data3,ite_eq_left h3]
  exact final

theorem run2 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a)
    {s39 : Cpu} (p39 : At e s39 39)
    (r0 : get s39 .rdi = addr a.view)
    (r1 : get s39 .rsi = addr a.query)
    (r9 : get s39 .r8 = addr (count m a))
    (r10 : get s39 .r9 = addr (start m a))
    (r11 : get s39 .rax = addr (message m a)) :
    ∃ t, Fragment a.preset e s39 t (rows2 m a) (data2 m a) ∧ Outcome e m a t := by
  let s42 := subResult s39 .r8 (get s39 .rax) 3
  have p42 : At e s42 42 := p39.sub (by simp [kept,sysvCalleeSaved]) _ _
  have w39 := single (acs := []) (i := binReg .sub .r8 .rax) ha p39 rfl (by decide)
    (show step (binReg .sub .r8 .rax) s39 = s42 from subStep _ _ _ p39.frame.live) rfl ⟨rfl,rfl⟩
  let s46 := compared s42 (Flags.sub .q (get s42 .r8) 88 s42.flags) 4
  have p46 : At e s46 46 := (p42.flags (f := (Flags.sub .q (get s42 .r8) 88 s42.flags)) rfl).next _
  have w42 := single (acs := []) (i := immediate .cmp .r8 88 4) ha p42 rfl (by decide)
    (show step (immediate .cmp .r8 88 4) s42 = s46 from cmpImm _ _ _ p42.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s46.flags = !decide (88 ≤ rest m a) := by
    change Cc.b.eval (Flags.sub .q (get s42 .r8) 88 s42.flags) = _
    have x : get s42 .r8 = addr (rest m a) := by
      simp (config := {decide := true}) only [s42,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,
          readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11]
      exact diff (countLt ..) h1
    rw [x]
    exact flagB (restLt ..) (by decide) _
  have go := branchLong (c := .b) (target := 281) ha p46 6 229 (by decide) (by decide)
  by_cases h2 : 88 ≤ rest m a
  case neg =>
    let s281 := relocate s46 (e.base + addr 281)
    have p281 : At e s281 281 := p46.jump _
    have w46 := single (acs := []) (i := condJump .b 229 6) ha p46 rfl (by decide)
      (show step (condJump .b 229 6) s46 = s281 from by rw [go,flag,decide_eq_false h2];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w39 (Fragment.append w42 w46))
    refine ⟨s281,?_,Or.inr ⟨reject2 h2,p281⟩⟩
    simp only [rows2,data2,ite_eq_right h2]
    exact final
  let s52 := next s46 6
  have p52 : At e s52 52 := p46.next _
  have w46 := single (acs := []) (i := condJump .b 229 6) ha p46 rfl (by decide)
    (show step (condJump .b 229 6) s46 = s52 from by rw [go,flag,decide_eq_true h2];rfl) rfl ⟨rfl,rfl⟩
  have next0 : get s52 .rdi = addr a.view := by
    simp (config := {decide := true}) only [s52,s46,s42,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
  have next1 : get s52 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s52,s46,s42,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
  have next9 : get s52 .r8 = addr (rest m a) := by
    simp (config := {decide := true}) only [s52,s46,s42,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11]
    exact diff (countLt ..) h1
  have next10 : get s52 .r9 = addr (start m a) := by
    simp (config := {decide := true}) only [s52,s46,s42,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
  have next11 : get s52 .rax = addr (message m a) := by
    simp (config := {decide := true}) only [s52,s46,s42,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10,r11] <;> rfl
  obtain ⟨t,post,res⟩ := run3 he ha h0 h1 h2 p52 next0 next1 next9 next10 next11
  have final := Fragment.append (Fragment.append w39 (Fragment.append w42 w46)) post
  refine ⟨t,?_,res⟩
  simp only [rows2,data2,ite_eq_left h2]
  exact final

theorem run1 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a)
    {s21 : Cpu} (p21 : At e s21 21)
    (r0 : get s21 .rdi = addr a.view)
    (r1 : get s21 .rsi = addr a.query)
    (r9 : get s21 .r8 = addr (count m a))
    (r10 : get s21 .r9 = addr (start m a)) :
    ∃ t, Fragment a.preset e s21 t (rows1 m a) (data1 m a) ∧ Outcome e m a t := by
  let s24 := next (put s21 .r10 (get s21 .rdi)) 3
  have p24 : At e s24 24 := (p21.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next _
  have w21 := single (acs := []) (i := copyReg .r10 .rdi) ha p21 rfl (by decide)
    (show step (copyReg .r10 .rdi) s21 = s24 from movStep _ _ _ p21.frame.live) rfl ⟨rfl,rfl⟩
  let s27 := addResult s24 .r10 (get s24 .r9) 3
  have p27 : At e s27 27 := p24.add (by simp [kept,sysvCalleeSaved]) _ _
  have w24 := single (acs := []) (i := binReg .add .r10 .r9) ha p24 rfl (by decide)
    (show step (binReg .add .r10 .r9) s24 = s27 from addStep _ _ _ p24.frame.live) rfl ⟨rfl,rfl⟩
  have loc27 : get s27 .r10 + addr 0 = addr (payload m a) := by
    simp (config := {decide := true}) only [s27,s24,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10]
    <;> simp only [addrPlus,payload,msgPos,bodyPos,directory,listPos,field,base,item,width,Nat.add_zero]
    <;> apply congrArg addr <;> omega
  let s30 := next (put s27 .rax (addr (offset m (payload m a)))) 3
  obtain ⟨p30,w27⟩ := loadOffset ha p27 .rax (by simp [kept,sysvCalleeSaved]) 0 (payload m a) 3 rfl (by decide) loc27 (payloadFit he (by omega))
  have p30 : At e s30 30 := p30
  let s33 := compared s30 (Flags.sub .q (get s30 .r8) (get s30 .rax) s30.flags) 3
  have p33 : At e s33 33 := (p30.flags (f := (Flags.sub .q (get s30 .r8) (get s30 .rax) s30.flags)) rfl).next _
  have w30 := single (acs := []) (i := binReg .cmp .r8 .rax) ha p30 rfl (by decide)
    (show step (binReg .cmp .r8 .rax) s30 = s33 from cmpReg _ _ _ p30.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s33.flags = !decide (message m a ≤ count m a) := by
    change Cc.b.eval (Flags.sub .q (get s30 .r8) (get s30 .rax) s30.flags) = _
    have x : get s30 .r8 = addr (count m a) := by
      simp (config := {decide := true}) only [s30,s27,s24,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
          readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
    have y : (get s30 .rax) = addr (message m a) := by simp (config := {decide := true}) only [s30,s27,s24,getShift,
        readCompared,readAdd,readSub,getTest,getClear,getJump,readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
    rw [x,y]
    exact flagB (countLt ..) (Nat.lt_trans (offsetLt ..) (by decide)) _
  have go := branchLong (c := .b) (target := 281) ha p33 6 242 (by decide) (by decide)
  by_cases h1 : message m a ≤ count m a
  case neg =>
    let s281 := relocate s33 (e.base + addr 281)
    have p281 : At e s281 281 := p33.jump _
    have w33 := single (acs := []) (i := condJump .b 242 6) ha p33 rfl (by decide)
      (show step (condJump .b 242 6) s33 = s281 from by rw [go,flag,decide_eq_false h1];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w21 (Fragment.append w24 (Fragment.append w27 (Fragment.append w30 w33))))
    refine ⟨s281,?_,Or.inr ⟨reject1 h1,p281⟩⟩
    simp only [rows1,data1,ite_eq_right h1]
    exact final
  let s39 := next s33 6
  have p39 : At e s39 39 := p33.next _
  have w33 := single (acs := []) (i := condJump .b 242 6) ha p33 rfl (by decide)
    (show step (condJump .b 242 6) s33 = s39 from by rw [go,flag,decide_eq_true h1];rfl) rfl ⟨rfl,rfl⟩
  have next0 : get s39 .rdi = addr a.view := by
    simp (config := {decide := true}) only [s39,s33,s30,s27,s24,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next1 : get s39 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s39,s33,s30,s27,s24,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next9 : get s39 .r8 = addr (count m a) := by
    simp (config := {decide := true}) only [s39,s33,s30,s27,s24,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next10 : get s39 .r9 = addr (start m a) := by
    simp (config := {decide := true}) only [s39,s33,s30,s27,s24,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  have next11 : get s39 .rax = addr (message m a) := by
    simp (config := {decide := true}) only [s39,s33,s30,s27,s24,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1,r9,r10] <;> rfl
  obtain ⟨t,post,res⟩ := run2 he ha h0 h1 p39 next0 next1 next9 next10 next11
  have final := Fragment.append (Fragment.append w21 (Fragment.append w24 (Fragment.append w27 (Fragment.append w30 w33)))) post
  refine ⟨t,?_,res⟩
  simp only [rows1,data1,ite_eq_left h1]
  exact final

theorem run0 (he : Entry m a) (ha : admitted e m a)

    {s0 : Cpu} (p0 : At e s0 0)
    (r0 : get s0 .rdi = addr a.view)
    (r1 : get s0 .rsi = addr a.query) :
    ∃ t, Fragment a.preset e s0 t (rows0 m a) (data0 m a) ∧ Outcome e m a t := by
  let s4 := next (put s0 .r8 (addr (count m a))) 4
  obtain ⟨p4,w0⟩ := loadField he ha p0 16 .r8 4 rfl (by decide) (by decide) (by simp [kept,sysvCalleeSaved])
  have p4 : At e s4 4 := p4
  let s8 := next (put s4 .r9 (addr (start m a))) 4
  obtain ⟨p8,w4⟩ := loadField he ha p4 8 .r9 4 rfl (by decide) (by decide) (by simp [kept,sysvCalleeSaved])
  have p8 : At e s8 8 := p8
  let s15 := compared s8 (Flags.sub .q (get s8 .r8) 184 s8.flags) 7
  have p15 : At e s15 15 := (p8.flags (f := (Flags.sub .q (get s8 .r8) 184 s8.flags)) rfl).next _
  have w8 := single (acs := []) (i := immediate .cmp .r8 184 7) ha p8 rfl (by decide)
    (show step (immediate .cmp .r8 184 7) s8 = s15 from cmpImm _ _ _ p8.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.b.eval s15.flags = !decide (184 ≤ count m a) := by
    change Cc.b.eval (Flags.sub .q (get s8 .r8) 184 s8.flags) = _
    have x : get s8 .r8 = addr (count m a) := by
      simp (config := {decide := true}) only [s8,s4,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
          readRelocate,readNext,readPutOther,readPutSame,r0,r1] <;> rfl
    rw [x]
    exact flagB (countLt ..) (by decide) _
  have go := branchLong (c := .b) (target := 281) ha p15 6 260 (by decide) (by decide)
  by_cases h0 : 184 ≤ count m a
  case neg =>
    let s281 := relocate s15 (e.base + addr 281)
    have p281 : At e s281 281 := p15.jump _
    have w15 := single (acs := []) (i := condJump .b 260 6) ha p15 rfl (by decide)
      (show step (condJump .b 260 6) s15 = s281 from by rw [go,flag,decide_eq_false h0];rfl) rfl ⟨rfl,rfl⟩
    have final := (Fragment.append w0 (Fragment.append w4 (Fragment.append w8 w15)))
    refine ⟨s281,?_,Or.inr ⟨reject0 h0,p281⟩⟩
    simp only [rows0,data0,ite_eq_right h0]
    exact final
  let s21 := next s15 6
  have p21 : At e s21 21 := p15.next _
  have w15 := single (acs := []) (i := condJump .b 260 6) ha p15 rfl (by decide)
    (show step (condJump .b 260 6) s15 = s21 from by rw [go,flag,decide_eq_true h0];rfl) rfl ⟨rfl,rfl⟩
  have next0 : get s21 .rdi = addr a.view := by
    simp (config := {decide := true}) only [s21,s15,s8,s4,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1] <;> rfl
  have next1 : get s21 .rsi = addr a.query := by
    simp (config := {decide := true}) only [s21,s15,s8,s4,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1] <;> rfl
  have next9 : get s21 .r8 = addr (count m a) := by
    simp (config := {decide := true}) only [s21,s15,s8,s4,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1] <;> rfl
  have next10 : get s21 .r9 = addr (start m a) := by
    simp (config := {decide := true}) only [s21,s15,s8,s4,getShift,readCompared,readAdd,readSub,getTest,getClear,getJump,
        readRelocate,readNext,readPutOther,readPutSame,r0,r1] <;> rfl
  obtain ⟨t,post,res⟩ := run1 he ha h0 p21 next0 next1 next9 next10
  have final := Fragment.append (Fragment.append w0 (Fragment.append w4 (Fragment.append w8 w15))) post
  refine ⟨t,?_,res⟩
  simp only [rows0,data0,ite_eq_left h0]
  exact final

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, Fragment a.preset e e.cpu t (stemRows m a) (stemAccess m a) ∧ Outcome e m a t := by
  have p0 : At e e.cpu 0 := ⟨Frame.initial e.cpu ha.2.live, by simpa only [ha.1.offset] using ha.2.pc⟩
  exact run0 he ha p0 (ha.2.argValues 0 (by simp [argsList])) (ha.2.argValues 1 (by simp [argsList]))

end Lantern.Proofs.X86_64.lantern_node_body_item

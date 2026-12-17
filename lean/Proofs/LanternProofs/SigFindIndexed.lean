import LanternReference.EpochReset
import LanternProofs.SigFind
import LanternReference.SigFindIndexed

namespace Lantern.Proofs.SigFindIndexed

open Lantern.Models Lantern.Contract Lantern.Reference Lantern.Reference.SigFindIndexed

open Lantern.Reference.SigFind (Row payload decode missing lookup lookup_cons)
open Lantern.Proofs.SigFind (payloadLength)

structure Input (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p % 8 = 0
  allow : ∀ q, Within p 8 q → Readable a q

structure Output (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p % 8 = 0
  allow : ∀ q, Within p 8 q → Writable a q
  loc : a.out ≤ p ∧ p + 8 ≤ a.out + 8

variable {m : Memory} {a : Args} {i j : Nat}

theorem Input.permit {p : Nat} (c : Input a p) (j : Nat) (hj : j < 8) :
    Readable a (addr p + addr j) := by
  have hf := c.fit
  unfold Fits at hf
  apply c.allow
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Output.permit {p : Nat} (c : Output a p) (j : Nat) (hj : j < 8) :
    Writable a (addr p + addr j) := by
  have hf := c.fit
  unfold Fits at hf
  apply c.allow
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega




theorem outputCell (h : Entry m a) : Output a a.out :=
  ⟨h.outFits,h.outAligned,fun _ hq => hq,(Nat.le_refl _),(Nat.le_refl _)⟩

theorem tableCell (h : Entry m a) {p : Nat} (lo : a.table ≤ p)
    (hi : p+8 ≤ a.table + extent a) (al : p%8 = 0) : Input a p := by
  have := h.tableFit
  unfold Fits at *
  refine ⟨by unfold Fits;omega, al, ?_⟩
  intro q hq;left;unfold Within at *;omega


theorem queryCell (h : Entry m a) {p : Nat} (lo : a.query ≤ p)
    (hi : p+8 ≤ a.query + 136) (al : p%8 = 0) : Input a p := by
  have := h.queryFit
  unfold Fits at *
  refine ⟨by unfold Fits;omega, al, ?_⟩
  intro q hq;right;left;unfold Within at *;omega

theorem indexCell (h : Entry m a) (hj : j < a.keys.length) :
    Input a (a.indices + 8*j) := by
  have := h.indexFit
  have := h.indexAligned
  unfold Fits indexSize at *
  refine ⟨by unfold Fits;omega, by omega, ?_⟩
  intro q hq;right;right;left;unfold Within indexSize at *;omega

theorem bankCell (h : Entry m a) {d : Nat} (hi : i < a.slots) (hd : d < 6) :
    Input a (a.validators+128*i+8*d) := by
  have := h.bankFit
  have := h.bankAligned
  unfold Fits bankSize at *
  refine ⟨by unfold Fits;omega, by omega, ?_⟩
  intro q hq;right;right;right;unfold Within bankSize at *;omega

theorem usedCell (h : Entry m a) : Input a a.table :=
  tableCell h (Nat.le_refl _) (by unfold extent;omega) h.tableAligned

theorem countCell (h : Entry m a) : Input a a.query :=
  queryCell h (Nat.le_refl _) (by omega) h.queryAligned

theorem complete {g f : Memory} {v : Nat} (e : g = m)
    (ans : v = ref m a) (w : EpochReset.Write g a.out v f) : Post m a 0 f := by
  subst g v
  exact ⟨⟨rfl,w.holds⟩,w.frame⟩


/-- p is the current row, n the remaining bytes, i the fixed-field
offset, j the key number, u the validator index and d the word number. -/
inductive Stage where
  | start
  | test (p n : Nat)
  | count (p n : Nat)
  | valid (p n : Nat)
  | reset (p n : Nat)
  | pair (p n i : Nat)
  | bump (p n i : Nat)
  | beginKeys (p n : Nat)
  | testKey (p n j : Nat)
  | loadKey (p n j : Nat)
  | keyWord (p n j u d : Nat)
  | nextKey (p n j : Nat)
  | skip (p n : Nat)
  | hit (p : Nat)
  | miss

inductive Block where
  | start
  | test
  | count (p : Nat)
  | valid (p : Nat)
  | reset
  | pair (p i : Nat)
  | bump
  | beginKeys
  | testKey
  | loadKey (j : Nat)
  | keyWord (p j u d : Nat)
  | nextKey
  | skip (p : Nat)
  | hit (p : Nat)
  | miss

inductive Legal (m : Memory) (a : Args) : Stage → List Block → Prop where
  | start {l} (rest : Legal m a (.test (a.table+16) (SigFind.bytes a.rows)) l) :
      Legal m a .start (.start::l)
  | test {p n l} (bound : n < 2^64)
      (rest : Legal m a (if n = 0 then .miss else .count p n) l) :
      Legal m a (.test p n) (.test::l)
  | count {p n k l} (cell : Input a (p+8)) (read : u64At m (p+8) = k)
      (rest : Legal m a (if k ≠ a.keys.length then .skip p n else .valid p n) l) :
      Legal m a (.count p n) (.count p::l)
  | valid {p n v l} (cell : Input a p) (read : u64At m p = v)
      (rest : Legal m a (if 1 < v then .skip p n else .reset p n) l) :
      Legal m a (.valid p n) (.valid p::l)
  | reset {p n l} (rest : Legal m a (.pair p n 0) l) :
      Legal m a (.reset p n) (.reset::l)
  | pair {p n i x y l} (left : Input a (p + i + 40)) (right : Input a (a.query + i + 8))
      (rx : u64At m (p + i + 40) = x) (ry : u64At m (a.query + i + 8) = y)
      (rest : Legal m a (if x ≠ y then .skip p n else .bump p n i) l) :
      Legal m a (.pair p n i) (.pair p i::l)
  | bump {p n i l} (le : i+8 ≤ 128)
      (rest : Legal m a (if i+8 < 128 then .pair p n (i+8) else .beginKeys p n) l) :
      Legal m a (.bump p n i) (.bump::l)
  | beginKeys {p n l} (rest : Legal m a (.testKey p n 0) l) :
      Legal m a (.beginKeys p n) (.beginKeys::l)
  | testKey {p n j l} (le : j ≤ a.keys.length)
      (rest : Legal m a (if a.keys.length ≤ j then .hit p else .loadKey p n j) l) :
      Legal m a (.testKey p n j) (.testKey::l)
  | loadKey {p n j u l} (cell : Input a (a.indices+8*j))
      (read : u64At m (a.indices+8*j) = u)
      (rest : Legal m a (.keyWord p n j u 0) l) :
      Legal m a (.loadKey p n j) (.loadKey j::l)
  | keyWord {p n j u d x y l} (small : d < 6)
      (left : Input a (p+48*j+(168+8*d))) (right : Input a (a.validators+128*u+8*d))
      (rx : u64At m (p+48*j+(168+8*d)) = x) (ry : u64At m (a.validators+128*u+8*d) = y)
      (rest : Legal m a (if x ≠ y then .skip p n else if d+1 < 6 then .keyWord p n j u (d+1)
        else .nextKey p n j) l) :
      Legal m a (.keyWord p n j u d) (.keyWord p j u d::l)
  | nextKey {p n j l} (rest : Legal m a (.testKey p n (j+1)) l) :
      Legal m a (.nextKey p n j) (.nextKey::l)
  | skip {p n k l} (cell : Input a (p+8)) (read : u64At m (p+8) = k) (le : 168+48*k ≤ n)
      (rest : Legal m a (.test (p+(168+48*k)) (n-(168+48*k))) l) :
      Legal m a (.skip p n) (.skip p::l)
  | hit {p v} (cell : Input a p) (read : u64At m p = v) (ans : v = ref m a) :
      Legal m a (.hit p) [.hit p]
  | miss (ans : missing = ref m a) : Legal m a .miss [.miss]

def fixedPath (p i : Nat) (no yes : List Block) : List Nat → List Nat → List Block
  | x::xs, y::ys => .pair p i :: if x ≠ y then no else .bump :: fixedPath p (i+8) no yes xs ys
  | _, _ => .beginKeys :: yes

def wordPath (p j u d : Nat) (no yes : List Block) : List Nat → List Nat → List Block
  | x::xs, y::ys => .keyWord p j u d :: if x ≠ y then no else wordPath p j u (d+1) no yes xs ys
  | _, _ => .nextKey :: yes

def keysPath (p j : Nat) (no : List Block) (xs : List Nat) : List Key → List Block
  | [] => [.testKey,.hit p]
  | k::ks => .testKey :: .loadKey j :: wordPath p j k.index 0 no
      (keysPath p (j+1) no (xs.drop 6) ks) (xs.take 6) k.data

def walk (a : Args) (p : Nat) : List Row → List Block
  | [] => [.test,.miss]
  | r::rs =>
    let no := Block.skip p :: walk a (p+(168+48*r.count)) rs
    .test :: .count p :: if r.count ≠ a.keys.length then no else
      .valid p :: if 1 < r.valid then no else
        .reset :: fixedPath p 0 no (keysPath p 0 no (r.data.drop 16) a.keys)
          (r.data.take 16) a.data

def plan (a : Args) : List Block := .start :: walk a (a.table+16) a.rows

theorem parts (m : Memory) (p k n : Nat) :
    payload m p (k+n) = payload m p k ++ payload m (p+8*k) n := by
  induction k generalizing p with
  | zero => simp [payload]
  | succ k ih =>
    rw [Nat.succ_add,payload,payload,ih,List.cons_append]
    rw [show p+8+8*k = p + 8*(k+1) by omega]

theorem splitEqual {xs ys us vs : List Nat} (len : xs.length = ys.length) :
    xs ++ us = ys ++ vs ↔ xs = ys ∧ us = vs := by
  constructor
  · intro h
    have h1 := congrArg (List.take xs.length) h
    have h2 := congrArg (List.drop xs.length) h
    rw [List.take_left, len, List.take_left] at h1
    rw [List.drop_left, len, List.drop_left] at h2
    exact ⟨h1,h2⟩
  · rintro ⟨rfl,rfl⟩;rfl

private theorem fixedLength (p i : Nat) (no yes : List Block) (xs ys : List Nat) :
    (fixedPath p i no yes xs ys).length ≤ 2*xs.length + max no.length yes.length + 1 := by
  induction xs generalizing i ys with
  | nil => simp [fixedPath];omega
  | cons x xs ih =>
    cases ys with
    | nil => simp only [fixedPath,List.length_cons];omega
    | cons y ys =>
      have := ih (i+8) ys
      rw [fixedPath]
      split <;> simp only [List.length_cons] <;> omega

private theorem wordLength (p j u d : Nat) (no yes : List Block) (xs ys : List Nat) :
    (wordPath p j u d no yes xs ys).length ≤ xs.length + max no.length yes.length + 1 := by
  induction xs generalizing d ys with
  | nil => simp [wordPath];omega
  | cons x xs ih =>
    cases ys with
    | nil => simp only [wordPath,List.length_cons];omega
    | cons y ys =>
      have := ih (d+1) ys
      rw [wordPath]
      split <;> simp only [List.length_cons] <;> omega

private theorem keysLength (p j : Nat) (no : List Block) (xs : List Nat) (ks : List Key) :
    (keysPath p j no xs ks).length ≤ 9*ks.length + no.length + 2 := by
  induction ks generalizing j xs with
  | nil => simp [keysPath]
  | cons k ks ih =>
    have := ih (j+1) (xs.drop 6)
    have h := wordLength p j k.index 0 no (keysPath p (j+1) no (xs.drop 6) ks) (xs.take 6) k.data
    simp only [List.length_take] at h
    rw [keysPath]
    simp only [List.length_cons];omega

private theorem walkLength (a : Args) (p : Nat) (rs : List Row) :
    (walk a p rs).length ≤ SigFind.bytes rs + 2 := by
  induction rs generalizing p with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    let no := Block.skip p :: walk a (p+(168+48*r.count)) rs
    have bound : no.length ≤ SigFind.bytes rs+3 := Nat.succ_le_succ (ih _)
    have h := keysLength p 0 no (r.data.drop 16) a.keys
    have l := fixedLength p 0 no (keysPath p 0 no (r.data.drop 16) a.keys) (r.data.take 16) a.data
    simp only [List.length_take] at l
    rw [walk,SigFind.bytes]
    unfold no at *
    simp only [List.length_cons] at *
    split
    · simp only [List.length_cons];omega
    · split <;> simp only [List.length_cons] <;> omega


private theorem wordLegal {p n j u d : Nat} {no yes : List Block} {xs ys : List Nat}
    (he : Entry m a) (lo : a.table ≤ p) (al : p%8 = 0) (hi : p+48*j+216 ≤ a.table+extent a)
    (valid : u < a.slots) (len : d + xs.length = 6)
    (pos : 0 < xs.length)
    (lx : payload m (p+48*j+(168+8*d)) xs.length = xs) (ly : payload m (a.validators+128*u+8*d) xs.length = ys)
    (hit : xs = ys → Legal m a (.nextKey p n j) (.nextKey::yes))
    (skip : xs ≠ ys → Legal m a (.skip p n) no) :
    Legal m a (.keyWord p n j u d) (wordPath p j u d no yes xs ys) := by
  induction xs generalizing ys d with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.length_cons,payload,SeenSize.ethRead_eq,List.cons.injEq] at lx ly len
    have alq := he.queryAligned
    have bx : Input a (p+48*j+(168+8*d)) := tableCell he (by omega) (by omega) (by omega)
    have by' : Input a (a.validators+128*u+8*d) :=
      bankCell he valid (by omega)
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨ry,ly⟩ := List.cons.inj ly
      rw [wordPath]
      refine Legal.keyWord (x := x) (y := y) (by omega) bx by' lx.1 ry ?_
      by_cases h : x ≠ y
      · rw [ite_eq_left h,ite_eq_left h];exact skip (by simp [h])
      rw [ite_eq_right h,ite_eq_right h]
      have eq : x = y := by omega
      by_cases more : d+1 < 6
      · rw [ite_eq_left more]
        refine ih (by omega) (by omega) ?_ ?_ (fun h => hit (by simp [eq,h]))
          (fun h => skip (by simp [eq,h]))
        · rw [show p+48*j+(168+8*(d+1)) = p+48*j+(168+8*d)+8 by omega];exact lx.2
        · rw [show a.validators+128*u+8*(d+1) = a.validators+128*u+8*d+8 by omega];exact ly
      · rw [ite_eq_right more]
        have nil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst xs
        change [] = ys at ly
        subst ys
        exact hit (by rw [eq])

private theorem fixedLegal {p n i : Nat} {no yes : List Block} {xs ys : List Nat}
    (he : Entry m a) (lo : a.table ≤ p) (al : p%8 = 0) (hi : p+168 ≤ a.table+extent a)
    (off : i%8 = 0) (len : i + 8*xs.length = 128)
    (pos : 0 < xs.length)
    (lx : payload m (p + i + 40) xs.length = xs) (ly : payload m (a.query + i + 8) xs.length = ys)
    (hit : xs = ys → Legal m a (.beginKeys p n) (.beginKeys::yes))
    (skip : xs ≠ ys → Legal m a (.skip p n) no) :
    Legal m a (.pair p n i) (fixedPath p i no yes xs ys) := by
  induction xs generalizing ys i with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.length_cons,payload,SeenSize.ethRead_eq,List.cons.injEq] at lx ly len
    have alq := he.queryAligned
    have bx : Input a (p + i + 40) := tableCell he (by omega) (by omega) (by omega)
    have by' : Input a (a.query + i + 8) :=
      queryCell he (by omega) (by omega) (by omega)
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨ry,ly⟩ := List.cons.inj ly
      rw [fixedPath]
      refine Legal.pair (x := x) (y := y) bx by' lx.1 ry ?_
      by_cases h : x ≠ y
      · rw [ite_eq_left h,ite_eq_left h];exact skip (by simp [h])
      rw [ite_eq_right h,ite_eq_right h]
      apply Legal.bump (by omega)
      have eq : x = y := by omega
      by_cases more : i+8 < 128
      · rw [ite_eq_left more]
        refine ih (by omega) (by omega) (by omega) ?_ ?_ (fun h => hit (by simp [eq,h]))
          (fun h => skip (by simp [eq,h]))
        · rw [show p + (i+8) + 40 = p + i + 40+8 by omega];exact lx.2
        · rw [show a.query + (i+8) + 8 = a.query + i + 8+8 by omega];exact ly
      · rw [ite_eq_right more]
        have nil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst xs
        change [] = ys at ly
        subst ys
        exact hit (by rw [eq])

set_option maxHeartbeats 520000
attribute [local irreducible] SeenSize.ethRead

private theorem keysLegal {p n j : Nat} {no : List Block} {ks : List Key}
    (he : Entry m a) (lo : a.table ≤ p) (al : p%8 = 0)
    (hi : p+168+48*a.keys.length ≤ a.table+extent a)
    (len : j + ks.length = a.keys.length) (read : readKeys m a j ks.length = ks)
    (valid : ∀ k ∈ ks, k.index < a.slots)
    (hit : payload m (p+168+48*j) (6*ks.length) = ks.flatMap Key.data → Legal m a (.hit p) [.hit p])
    (skip : payload m (p+168+48*j) (6*ks.length) ≠ ks.flatMap Key.data → Legal m a (.skip p n) no) :
    Legal m a (.testKey p n j) (keysPath p j no (payload m (p+168+48*j) (6*ks.length)) ks) := by
  induction ks generalizing j with
  | nil =>
    simp only [List.length_nil] at len
    apply Legal.testKey (by omega)
    rw [ite_eq_left (by omega : a.keys.length ≤ j)]
    exact hit rfl
  | cons k ks ih =>
    simp only [List.length_cons,readKeys,List.cons.injEq] at read len
    have ix : SeenSize.ethRead m (a.indices+8*j) 8 = k.index := congrArg Key.index read.1
    have data : payload m (a.validators+128*SeenSize.ethRead m (a.indices+8*j) 8) 6 = k.data :=
      congrArg Key.data read.1
    rw [ix] at data
    rw [SeenSize.ethRead_eq] at ix
    let x := payload m (p+168+48*j) 6
    let y := payload m (p+168+48*(j+1)) (6*ks.length)
    have hx : x.length = 6 := payloadLength ..
    have hk : k.data.length = 6 := by rw [← data,payloadLength]
    have eq : payload m (p+168+48*j) (6*(k::ks).length) = x ++ y := by
      rw [List.length_cons, show 6*(ks.length+1) = 6+6*ks.length by omega,parts,
        show p+168+48*j+8*6 = p+168+48*(j+1) by omega]
    rw [eq,keysPath,show 6 = x.length from hx.symm,List.take_left,List.drop_left]
    simp only [eq,List.flatMap_cons,ne_eq,splitEqual (hx.trans hk.symm)] at hit skip
    apply Legal.testKey (by omega)
    rw [ite_eq_right (by omega : ¬a.keys.length ≤ j)]
    apply Legal.loadKey (indexCell he (by omega)) ix
    refine wordLegal he lo al (by omega) (valid k (by simp)) (by omega) (by omega) ?_ ?_ ?_ ?_
    · rw [hx,show p+48*j+(168+8*0) = p+168+48*j by omega]
    · rw [hx,Nat.mul_zero,Nat.add_zero];exact data
    · intro first
      apply Legal.nextKey
      exact ih (by omega) read.2 (fun k h => valid k (by simp [h]))
        (fun h => hit ⟨first,h⟩) (fun h => skip (fun e => h e.2))
    · intro h;exact skip (fun e => h e.1)

private theorem walkLegal {p : Nat} {rs : List Row} (he : Entry m a)
    (lo : a.table + 16 ≤ p) (hi : p + SigFind.bytes rs ≤ a.table + extent a) (al : p%8 = 0)
    (read : decode m p rs = rs)
    (ans : lookup a.keys.length (a.data ++ a.keys.flatMap Key.data) rs = ref m a) :
    Legal m a (.test p (SigFind.bytes rs)) (walk a p rs) := by
  induction rs generalizing p with
  | nil => exact Legal.test (by decide) (Legal.miss ans)
  | cons r rs ih =>
    simp only [decode,List.cons.injEq,SeenSize.ethRead_eq] at read
    have rv : u64At m p = r.valid := congrArg Row.valid read.1
    have rk : u64At m (p+8) = r.count := congrArg Row.count read.1
    have rd : payload m (p+40) (16+6*r.count) = r.data := congrArg Row.data read.1
    have tf := he.tableFit
    unfold Fits at tf
    rw [SigFind.bytes] at hi
    rw [walk,SigFind.bytes]
    rw [lookup_cons] at ans
    have valCell : Input a p := tableCell he (by omega) (by omega) al
    have numCell : Input a (p+8) := tableCell he (by omega) (by omega) (by omega)
    have again (h : ¬(r.count = a.keys.length ∧ r.valid ≤ 1 ∧
        r.data = a.data ++ a.keys.flatMap Key.data)) :
        Legal m a (.skip p (40+(128+48*r.count)+SigFind.bytes rs))
          (.skip p::walk a (p+(168+48*r.count)) rs) := by
      apply Legal.skip numCell rk (by omega)
      rw [show 40+(128+48*r.count)+SigFind.bytes rs-(168+48*r.count) = SigFind.bytes rs by omega]
      rw [ite_eq_right h] at ans
      apply ih (by omega) (by omega) (by omega) _ ans
      rw [show p+(168+48*r.count) = p+(40+(128+48*r.count)) by omega]
      exact read.2
    apply Legal.test (by omega)
    rw [ite_eq_right (by omega : 40+(128+48*r.count)+SigFind.bytes rs ≠ 0)]
    apply Legal.count numCell rk
    by_cases h : r.count ≠ a.keys.length
    · simp only [ite_eq_left h];exact again (by simp [h])
    simp only [ite_eq_right h]
    apply Legal.valid valCell rv
    by_cases hv : 1 < r.valid
    · simp only [ite_eq_left hv];exact again (by omega)
    simp only [ite_eq_right hv]
    apply Legal.reset
    let x := payload m (p+40) 16
    let y := payload m (p+168+48*0) (6*a.keys.length)
    have hx : x.length = 16 := payloadLength ..
    have hq : a.data.length = 16 := by rw [← he.contents,payloadLength]
    have eq : r.data = x ++ y := by
      rw [← rd,parts,show r.count = a.keys.length by omega]
    rw [eq,show 16 = x.length from hx.symm,List.take_left,List.drop_left]
    have matchData : r.data = a.data ++ a.keys.flatMap Key.data ↔
        x = a.data ∧ y = a.keys.flatMap Key.data := by
      rw [eq,splitEqual (hx.trans hq.symm)]
    refine fixedLegal he (by omega) al (by omega) (by decide) (by omega) (by omega) ?_ ?_ ?_ ?_
    · rw [hx,Nat.add_zero]
    · rw [hx,Nat.add_zero];exact he.contents
    · intro first
      apply Legal.beginKeys
      refine keysLegal he (by omega) al (by omega) (by omega) he.selection he.indicesInRange ?_ ?_
      · intro second
        apply Legal.hit valCell rv
        have hh := matchData.mpr ⟨first,second⟩
        rw [ite_eq_left (by exact ⟨by omega, by omega,hh⟩)] at ans
        exact ans
      · intro miss;exact again (fun h => miss (matchData.mp h.2.2).2)
    · intro miss;exact again (fun h => miss (matchData.mp h.2.2).1)

theorem legal (he : Entry m a) : Legal m a .start (plan a) ∧ (plan a).length ≤ SigFind.bytes a.rows+3 := by
  have al := he.tableAligned
  exact ⟨Legal.start (walkLegal he (Nat.le_refl _) (by unfold extent;omega) (by omega) he.entries
    (agrees he).symm),Nat.succ_le_succ (walkLength ..)⟩

end Lantern.Proofs.SigFindIndexed

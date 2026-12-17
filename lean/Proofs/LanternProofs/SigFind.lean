import LanternReference.EpochReset
import LanternReference.SigFind

namespace Lantern.Proofs.SigFind

open Lantern.Models Lantern.Contract Lantern.Reference Lantern.Reference.SigFind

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
    (hi : p+8 ≤ a.query + querySize a) (al : p%8 = 0) : Input a p := by
  have := h.queryFit
  unfold Fits at *
  refine ⟨by unfold Fits;omega, al, ?_⟩
  intro q hq;right;unfold Within at *;omega

theorem usedCell (h : Entry m a) : Input a a.table :=
  tableCell h (Nat.le_refl _) (by unfold extent;omega) h.tableAligned

theorem countCell (h : Entry m a) : Input a a.query :=
  queryCell h (Nat.le_refl _) (by unfold querySize;omega) h.queryAligned

theorem complete {g f : Memory} {v : Nat} (e : g = m)
    (ans : v = ref m a) (w : EpochReset.Write g a.out v f) : Post m a 0 f := by
  subst g v
  exact ⟨⟨rfl,w.holds⟩,w.frame⟩

/-- At each branch the state records just the live values. Here p points
to a row, n bytes remain, z is its payload size and i is a byte offset. -/
inductive Stage where
  | start
  | test (p n : Nat)
  | count (p n : Nat)
  | valid (p n z : Nat)
  | reset (p n z v : Nat)
  | pair (p n z v i : Nat)
  | bump (p n z v i : Nat)
  | skip (p n z : Nat)
  | hit (v : Nat)
  | miss

inductive Block where
  | start
  | test
  | count (p : Nat)
  | valid (p : Nat)
  | reset
  | pair (p i : Nat)
  | bump
  | skip
  | hit
  | miss

inductive Legal (m : Memory) (a : Args) : Stage → List Block → Prop where
  | start {l} (rest : Legal m a (.test (a.table+16) (bytes a.rows)) l) :
      Legal m a .start (.start::l)
  | test {p n l} (bound : n < 2^64)
      (rest : Legal m a (if n = 0 then .miss else .count p n) l) :
      Legal m a (.test p n) (.test::l)
  | count {p n k l} (cell : Input a (p+8)) (read : u64At m (p+8) = k)
      (rest : Legal m a (if k ≠ a.keys then .skip p n (128+48*k)
        else .valid p n (128+48*k)) l) :
      Legal m a (.count p n) (.count p::l)
  | valid {p n z v l} (cell : Input a p) (read : u64At m p = v)
      (rest : Legal m a (if 1 < v then .skip p n z else .reset p n z v) l) :
      Legal m a (.valid p n z) (.valid p::l)
  | reset {p n z v l} (rest : Legal m a (.pair p n z v 0) l) :
      Legal m a (.reset p n z v) (.reset::l)
  | pair {p n z v i x y l} (left : Input a (p+i+40)) (right : Input a (a.query+i+8))
      (rx : u64At m (p+i+40) = x) (ry : u64At m (a.query+i+8) = y)
      (rest : Legal m a (if x ≠ y then .skip p n z else .bump p n z v i) l) :
      Legal m a (.pair p n z v i) (.pair p i::l)
  | bump {p n z v i l} (le : i+8 ≤ z) (bound : z < 2^64)
      (rest : Legal m a (if i+8 < z then .pair p n z v (i+8) else .hit v) l) :
      Legal m a (.bump p n z v i) (.bump::l)
  | skip {p n z l} (le : 40+z ≤ n)
      (rest : Legal m a (.test (p+(40+z)) (n-(40+z))) l) :
      Legal m a (.skip p n z) (.skip::l)
  | hit {v} (bound : v < 2^64) (ans : v = ref m a) : Legal m a (.hit v) [.hit]
  | miss (ans : missing = ref m a) : Legal m a .miss [.miss]

def comparePath (p i : Nat) (no : List Block) : List Nat → List Nat → List Block
  | x::xs, y::ys => .pair p i :: if x ≠ y then no else .bump :: comparePath p (i+8) no xs ys
  | _, _ => [.hit]

def walk (a : Args) (p : Nat) : List Row → List Block
  | [] => [.test,.miss]
  | r::rs =>
    let no := Block.skip :: walk a (p+(40+(128+48*r.count))) rs
    .test :: .count p :: if r.count ≠ a.keys then no else
      .valid p :: if 1 < r.valid then no else
        .reset :: comparePath p 0 no r.data a.data

def plan (a : Args) : List Block := .start :: walk a (a.table+16) a.rows

theorem payloadLength (m : Memory) (p n : Nat) : (payload m p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [payload,ih]

private theorem compareBound (p i : Nat) (no : List Block) (xs ys : List Nat) :
    (comparePath p i no xs ys).length ≤ 2*xs.length + no.length + 1 := by
  induction xs generalizing i ys with
  | nil => simp [comparePath]
  | cons x xs ih =>
    cases ys with
    | nil => simp [comparePath]
    | cons y ys =>
      have := ih (i+8) ys
      rw [comparePath]
      split <;> simp only [List.length_cons] <;> omega

private theorem compareLegal {p n z v i : Nat} {no : List Block} {xs ys : List Nat}
    (he : Entry m a) (lo : a.table ≤ p) (al : p%8 = 0) (hi : p+40+z ≤ a.table+extent a)
    (endQ : z = 128+48*a.keys) (hv : v ≤ 1) (off : i%8 = 0)
    (len : i + 8*xs.length = z) (pos : 0 < xs.length)
    (lx : payload m (p+i+40) xs.length = xs) (ly : payload m (a.query+i+8) xs.length = ys)
    (hit : xs = ys → v = ref m a) (skip : xs ≠ ys → Legal m a (.skip p n z) no) :
    Legal m a (.pair p n z v i) (comparePath p i no xs ys) := by
  induction xs generalizing ys i with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.length_cons,payload,SeenSize.ethRead_eq,List.cons.injEq] at lx ly len
    have alq := he.queryAligned
    have bx : Input a (p+i+40) := tableCell he (by omega) (by omega) (by omega)
    have by' : Input a (a.query+i+8) :=
      queryCell he (by omega) (by unfold querySize;omega) (by omega)
    have bound := he.tableFit
    unfold Fits at bound
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨ry,ly⟩ := List.cons.inj ly
      rw [comparePath]
      refine Legal.pair (x := x) (y := y) bx by' lx.1 ry ?_
      by_cases h : x ≠ y
      · rw [ite_eq_left h,ite_eq_left h];exact skip (by simp [h])
      rw [ite_eq_right h,ite_eq_right h]
      apply Legal.bump (by omega) (by omega)
      have eq : x = y := by omega
      by_cases more : i+8 < z
      · rw [ite_eq_left more]
        refine ih (by omega) (by omega) (by omega) ?_ ?_ (fun h => hit (by simp [eq,h]))
          (fun h => skip (by simp [eq,h]))
        · rw [show p+(i+8)+40 = p+i+40+8 by omega];exact lx.2
        · rw [show a.query+(i+8)+8 = a.query+i+8+8 by omega];exact ly
      · rw [ite_eq_right more]
        have nil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst xs
        change [] = ys at ly
        subst ys
        exact Legal.hit (by omega) (hit (by rw [eq]))


private theorem walkLegal {p : Nat} {rs : List Row} (he : Entry m a)
    (lo : a.table + 16 ≤ p) (hi : p + bytes rs ≤ a.table + extent a) (al : p%8 = 0)
    (read : decode m p rs = rs) (ans : lookup a.keys a.data rs = ref m a) :
    Legal m a (.test p (bytes rs)) (walk a p rs) ∧ (walk a p rs).length ≤ bytes rs + 2 := by
  induction rs generalizing p with
  | nil =>
    refine ⟨Legal.test (by decide) ?_,Nat.le_refl _⟩
    exact Legal.miss ans
  | cons r rs ih =>
    simp only [decode,List.cons.injEq,SeenSize.ethRead_eq] at read
    have rv : u64At m p = r.valid := congrArg Row.valid read.1
    have rk : u64At m (p+8) = r.count := congrArg Row.count read.1
    have rd : payload m (p+40) (16+6*r.count) = r.data := congrArg Row.data read.1
    have rr := read.2
    have len := payloadLength m (p+40) (16+6*r.count)
    rw [rd] at len
    have tf := he.tableFit
    unfold Fits at tf
    rw [SigFind.bytes] at hi
    rw [walk,SigFind.bytes]
    let z := 128+48*r.count
    have next := ih (p := p+(40+z)) (by omega) (by omega) (by unfold z;omega) rr
    rw [lookup_cons] at ans
    have again (h : ¬(r.count = a.keys ∧ r.valid ≤ 1 ∧ r.data = a.data)) :
        Legal m a (.skip p (40+z+bytes rs) z) (.skip::walk a (p+(40+z)) rs) ∧
          (walk a (p+(40+z)) rs).length ≤ bytes rs + 2 := by
      have tail := next (by rw [ite_eq_right h] at ans;exact ans)
      refine ⟨Legal.skip (by omega) ?_,tail.2⟩
      rw [show 40+z+bytes rs-(40+z) = bytes rs by omega];exact tail.1
    constructor
    · apply Legal.test (by omega)
      rw [ite_eq_right (by omega : 40+(128+48*r.count)+bytes rs ≠ 0)]
      apply Legal.count (tableCell he (by omega) (by omega) (by omega)) rk
      by_cases hk : r.count ≠ a.keys
      · simp only [ite_eq_left hk]; exact (again (by simp [hk])).1
      simp only [ite_eq_right hk]
      apply Legal.valid (tableCell he (by omega) (by omega) al) rv
      by_cases hv : 1 < r.valid
      · simp only [ite_eq_left hv]; exact (again (by omega)).1
      simp only [ite_eq_right hv]
      apply Legal.reset
      refine compareLegal he (by omega) al (by omega) (by omega) (by omega) (by decide)
        (by omega) (by omega) ?_ ?_ ?_ ?_
      · rw [len,Nat.add_zero];exact rd
      · rw [len,Nat.add_zero,show r.count = a.keys by omega];exact he.contents
      · intro d
        rw [ite_eq_left (by exact ⟨by omega,by omega,d⟩)] at ans
        exact ans
      · intro d;exact (again (by simp [d])).1
    · by_cases hit : r.count = a.keys ∧ r.valid ≤ 1 ∧ r.data = a.data
      · have early : ∀ (xs : List Nat) (i : Nat) (no : List Block),
            (comparePath p i no xs xs).length ≤ 2*xs.length + 1 := by
          intro xs i no
          induction xs generalizing i with
          | nil => simp [comparePath]
          | cons x xs ih =>
            have := ih (i+8)
            simp [comparePath]
            omega
        have v : ¬1 < r.valid := by omega
        simp only [ite_eq_right (show ¬r.count ≠ a.keys by omega),ite_eq_right v,← hit.2.2,
          List.length_cons]
        exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
          (Nat.succ_le_succ (early _ _ _))))) (by omega)
      · have tail := (again hit).2
        have b := compareBound p 0 (.skip::walk a (p+(40+z)) rs) r.data a.data
        unfold z at *
        simp only [List.length_cons] at b
        split <;> try split
        all_goals simp only [List.length_cons];omega

theorem legal (he : Entry m a) : Legal m a .start (plan a) ∧ (plan a).length ≤ bytes a.rows+3 := by
  have al := he.tableAligned
  have w := walkLegal he (Nat.le_refl _) (by unfold extent;omega) (by omega) he.entries (agrees he).symm
  exact ⟨Legal.start w.1,Nat.succ_le_succ w.2⟩

end Lantern.Proofs.SigFind

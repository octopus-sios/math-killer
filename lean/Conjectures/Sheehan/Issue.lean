import Conjectures.Sheehan.Fast

/-!
# Certifying one batch

Each check gives a covering result for all columns of its input.
The witness includes the orientation and the indices of the covering
columns. The empty witness checks that there are no marks at all.
-/

namespace Sheehan.Sheet
open Cube Finset

abbrev Ledger := ℕ → Block

def entries (L : Ledger) : Book := fun a => ∃ k, L k = a

def chosen (L : Ledger) := library (entries L)

def CheckDeg (B : List X) (d : Deg) (a : Block) (r : Moves) :=
  (List.finRange 6).all fun i =>
    (B.contains i == (a.bag.map (rotation r)).contains i) &&
    (d i == move (rotation r) a.d i)

lemma checkDeg_ok {B : List X} {d : Deg} {a : Block} {r : Moves}
    (h : CheckDeg B d a r) :
    B.toFinset = a.boundary.image (rotation r) ∧ d = move (rotation r) a.d := by
  simp only [CheckDeg,List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true,
    beq_iff_eq] at h
  refine ⟨?_,funext fun i => (h i).2⟩
  ext i
  simp only [Block.boundary,mem_image,List.mem_toFinset,← List.mem_map]
  simpa only [List.contains_iff_mem] using Bool.eq_iff_iff.mp (h i).1

lemma off (a : Block) : ∀ i ∉ a.boundary, a.d i = 0 := by
  intro i hi
  simp [Block.boundary,Block.bag] at hi
  simp [Block.d,digits,not_lt.mpr hi]

/-- Index zero with no indices requested may be used for an empty answer. -/
structure Offer where
  id : ℕ
  way : Moves
  useCols : List ℕ

def noneNeeded : Offer := ⟨0,[],[]⟩

def issue (L : Ledger) (B : List X) (d : Deg) (o : Offer) (out : Batch) : Bool :=
  if o.useCols.isEmpty then fail (align out []) [] == 0 else
    let a := L o.id
    let w := place a o.way
    CheckDeg B d a o.way && o.useCols.all (fun k => k < w.width) &&
      (fail (align out w.rows) o.useCols == 0)

lemma issue_ok {L : Ledger} {B : List X} {d : Deg} {o : Offer} {out : Batch}
    (h : issue L B d o out) (i : ℕ) :
    Covered (chosen L B.toFinset d) (eval out i) := by
  unfold issue at h
  simp only [fail_eq] at h
  split at h
  · exact certified (beq_iff_eq.mp h) (by simp) i
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨hc,hi⟩,ok⟩ := h
  refine certified ok ?_ i
  intro k hk
  obtain ⟨hb,hd⟩ := checkDeg_ok hc
  rw [hb,hd]
  exact place_book (off _) (L := entries L) ⟨o.id,rfl⟩ ⟨k,hi k hk,rfl⟩

def area (B : List X) (d : Deg) (p q : Panel) :=
  rectangle (p.width + 1) q.width B d p.rows q.rows

lemma area_ok {L : Ledger} {B : List X} {d : Deg} {o : Offer} {p q : Panel}
    (lt : q.width ≤ p.width)
    (h : issue L B d o (area B d p q))
    {u v} (hu : In p u) (hv : In q v) :
    Covered (chosen L B.toFinset d) (screen B.toFinset (merge d u v)) := by
  obtain ⟨i,hi,rfl⟩ := hu
  obtain ⟨j,hj,rfl⟩ := hv
  have hn : i < p.width+1 := by omega
  have hm : q.width < p.width+1 := by omega
  refine CapEq.transfer ?_ (issue_ok h ((p.width+1)*j+i))
  rw [area,rectangle,clean_ok]
  have e := mul_ok d (expand (tile (p.width+1) q.width) p.rows)
    (expand (stretch (p.width+1) q.width) q.rows) ((p.width+1)*j+i)
  rw [expand_ok (fun a => tile_bit a hn hj),expand_ok (fun a => stretch_bit a hm hn hj)] at e
  intro f; unfold screen Panel.atCol; exact e _

lemma fuse_comm (a b : Sig X) : fuse a b = fuse b a := by
  unfold fuse
  congr 1
  · exact add_comm ..
  funext f r s
  apply propext
  constructor <;> rintro ⟨m,u,v,w,z,l,k,t,i,j⟩ <;>
    exact ⟨m,w,z,u,v,k,l,fun x h => t x (by rwa [add_comm]),i.trans or_comm,j.trans or_comm⟩

lemma linear (p : Batch) (i n : ℕ) (u v : TestFn) :
    eval p i (fun s => n * u s + v s) = n * eval p i u + eval p i v := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [eval_cons,ih,eval_cons,eval_cons]
    simp only [Nat.mul_add]
    rw [mul_left_comm (a.qty.val i) n]
    omega

lemma merge_comm (d : Deg) (p q : Batch) (i j : ℕ) :
    merge d (eval p i) (eval q j) = merge d (eval q j) (eval p i) := by
  funext f
  classical
  let c (a b : Sig X) := if legal d (a.d+b.d) then f (fuse a b) else 0
  have sym (a b : Sig X) : c a b = c b a := by
    unfold c
    simp only [add_comm a.d b.d,fuse_comm a b]
  change eval p i (fun a => eval q j (c a)) = eval q j (fun b => eval p i (c b))
  induction p with
  | nil =>
    simp only [eval_nil]
    clear sym
    induction q with
    | nil => rfl
    | cons a t ih => rw [eval_cons,← ih,mul_zero,zero_add]
  | cons a p ih =>
    rw [eval_cons,ih]
    simp only [eval_cons]
    rw [← linear]
    apply congrArg (eval q j)
    funext b
    rw [sym a.key.sig b]

def binary (L : Ledger) (B : List X) (d : Deg) (p q : Panel) (o : Offer) :=
  if q.width ≤ p.width then issue L B d o (area B d p q)
  else issue L B d o (area B d q p)

theorem binary_ok {L : Ledger} {B : List X} {d : Deg} {p q : Panel} {o : Offer}
    (h : binary L B d p q o) {u v} (hu : In p u) (hv : In q v) :
    Covered (chosen L B.toFinset d) (screen B.toFinset (merge d u v)) := by
  unfold binary at h
  split at h
  · exact area_ok (by assumption) h hu hv
  have e : merge d u v = merge d v u := by
    obtain ⟨i,_,rfl⟩ := hu
    obtain ⟨j,_,rfl⟩ := hv
    exact merge_comm ..
  rw [e]
  exact area_ok (by omega) h hv hu

end Sheehan.Sheet

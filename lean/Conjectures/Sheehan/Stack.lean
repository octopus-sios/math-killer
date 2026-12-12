import Conjectures.Sheehan.Sheet

/-! # Concatenating blocks with different row orderings

Pop at most one matching row, then recurse on the remainder. Thus
nothing about uniqueness or completeness of the row keys is required.
-/

namespace Sheehan.Sheet
open Cube

def pop (x : Entry) : Batch → Lanes × Batch
  | [] => (.zero,[])
  | r :: rs => if same x r.key then (r.qty,rs) else
      let z := pop x rs
      (z.1,r :: z.2)

lemma pop_eval (x : Entry) (p : Batch) (i : ℕ) (g : TestFn) :
    eval p i g = (pop x p).1.val i * g x.sig + eval (pop x p).2 i g := by
  induction p with
  | nil => simp [pop]
  | cons r rs ih =>
    rw [pop,eval_cons]
    split
    · rename_i h
      rw [same_eq h]
    · simp only [eval_cons]
      omega

def catWord (n a b : ℕ) := (a % 2^n) ||| (b <<< n)
def cat (n : ℕ) (a b : Lanes) :=
  Lanes.mk (catWord n a.lo b.lo) (catWord n a.mid b.mid) (catWord n a.hi b.hi)

lemma cat_low {n i : ℕ} (a b : Lanes) (hi : i < n) :
    (cat n a b).val i = a.val i := by
  simp [cat,Lanes.val,catWord,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow,hi,show ¬i ≥ n by omega]

lemma cat_high (n : ℕ) (a b : Lanes) (i : ℕ) :
    (cat n a b).val (n+i) = b.val i := by
  simp [cat,Lanes.val,catWord,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow]

def paste (n : ℕ) : Batch → Batch → Batch
  | [],q => q.map fun r => ⟨r.key,cat n .zero r.qty⟩
  | a :: p,q =>
      let z := pop a.key q
      ⟨a.key,cat n a.qty z.1⟩ :: paste n p z.2

lemma paste_low {n i : ℕ} (p q : Batch) (hi : i < n) :
    eval (paste n p q) i = eval p i := by
  funext g
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons a q ih =>
      rw [paste,List.map_cons,eval_cons,cat_low _ _ hi,Lanes.zero_val,zero_mul,zero_add]
      exact ih
  | cons a p ih => simp only [paste,eval_cons,cat_low _ _ hi,ih]

lemma paste_high (n i : ℕ) (p q : Batch) :
    eval (paste n p q) (n+i) = eval q i := by
  funext g
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons a q ih =>
      rw [paste,List.map_cons,eval_cons,cat_high,eval_cons]
      exact congrArg (_ + ·) ih
  | cons a p ih =>
    rw [paste,eval_cons,cat_high,ih]
    exact (pop_eval _ _ _ _).symm

/-- Only indices strictly below width designate profiles. -/
structure Panel where
  width : ℕ
  rows : Batch

noncomputable def Panel.atCol (p : Panel) (i : ℕ) := eval p.rows i

def In (p : Panel) (q : Profile X) := ∃ i < p.width, p.atCol i = q

def Panel.catPanels (p q : Panel) : Panel :=
  ⟨p.width + q.width,paste p.width p.rows q.rows⟩

theorem in_cat {p q : Panel} {a : Profile X} :
    In (p.catPanels q) a ↔ In p a ∨ In q a := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    change i < p.width + q.width at hi
    by_cases h : i < p.width
    · exact .inl ⟨i,h,(paste_low p.rows q.rows h).symm⟩
    · refine .inr ⟨i-p.width,by omega,?_⟩
      change eval _ _ = eval (paste _ _ _) _
      exact (by simpa only [Nat.add_sub_of_le (le_of_not_gt h)] using
        (paste_high p.width (i-p.width) p.rows q.rows).symm)
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · exact ⟨i,show i < p.width+q.width by omega,paste_low _ _ hi⟩
    · exact ⟨p.width+i,show p.width+i < p.width+q.width by omega,paste_high _ _ _ _⟩

end Sheehan.Sheet

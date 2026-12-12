import Conjectures.Sheehan.Compare
import Conjectures.Sheehan.Broadcast

/-! # Lifting marked comparison certificates to actual profile transitions -/

namespace Sheehan.Sheet
open Cube
open scoped Classical

def applyBits (f : ℕ → ℕ) (u : Lanes) : Lanes := ⟨f u.lo,f u.mid,f u.hi⟩

def expand (f : ℕ → ℕ) (p : Batch) : Batch :=
  p.map fun r => ⟨r.key,applyBits f r.qty⟩

lemma expand_ok {f : ℕ → ℕ} {u v : ℕ}
    (h : ∀ a, (f a).testBit u = a.testBit v) (p : Batch) :
    eval (expand f p) u = eval p v := by
  funext g
  simp [eval,expand,List.map_map,Function.comp_def,Lanes.val,applyBits,h]

def multiply (d : X → ℕ) (p q : Batch) : Batch :=
  p.flatMap fun a => q.filterMap fun b =>
    let k := combine a.key b.key
    if compatible d k then some ⟨k,a.qty.times b.qty⟩ else none

/-- Agreement after capping all test sums at six. -/
def CapEq (p q : Profile X) := ∀ f, min 6 (p f) = min 6 (q f)

lemma mul_ok (d : X → ℕ) (p q : Batch) (i : ℕ) :
    CapEq (eval (multiply d p q) i) (merge d (eval p i) (eval q i)) := by
  intro f
  unfold merge
  induction p with
  | nil => simp [multiply]
  | cons a p ih =>
    have step : multiply d (a :: p) q = multiply d [a] q ++ multiply d p q := by
      simp [multiply]
    rw [step,eval_append,eval_cons]
    suffices h : min 6 (eval (multiply d [a] q) i f) =
        min 6 (a.qty.val i * eval q i (fun b =>
          if legal d (a.key.sig.d + b.d) then f (fuse a.key.sig b) else 0)) by omega
    clear step ih
    induction q with
    | nil => simp [multiply]
    | cons b q iq =>
      have e : compatible d (combine a.key b.key) ↔ legal d (a.key.sig.d + b.key.sig.d) :=
        compatible_iff d _
      simp only [multiply,List.flatMap_cons,List.flatMap_nil,List.append_nil] at iq ⊢
      rw [List.filterMap_cons,eval_cons,Nat.mul_add]
      by_cases ok : compatible d (combine a.key b.key)
      · rw [ite_eq_left ok,ite_eq_left (e.mp ok)]
        simp only [eval_cons,Lanes.times_val,combine_correct,← Nat.mul_assoc]
        have h := capMul (f (fuse a.key.sig b.key.sig))
          (le_refl (min 6 (a.qty.val i * b.qty.val i)))
        rw [mul_comm (f _),mul_comm (f _)] at h
        have h' := Nat.mul_le_mul_right (f (fuse a.key.sig b.key.sig))
          (min_le_right 6 (a.qty.val i * b.qty.val i))
        omega
      · rw [ite_eq_right ok,ite_eq_right (mt e.mpr ok)]
        simpa using iq

def projectTo (B : List X) (p : Batch) : Batch :=
  p.map fun a => ⟨⟨fun i => if B.contains i then a.key.d i else 0,a.key.flags⟩,a.qty⟩

def clean (B : List X) (p : Batch) : Batch :=
  p.filter fun a => !dead B a.key

theorem project_ok (B : List X) (p : Batch) (i : ℕ) :
    eval (projectTo B p) i = rebag B.toFinset (eval p i) := by
  funext f
  have e (d : X → ℕ) : trim B.toFinset d = fun i => if i ∈ B then d i else 0 := by
    funext j; simp [trim]
  simp [eval,projectTo,rebag,List.map_map,Function.comp_def,Entry.sig,e]

theorem clean_ok (B : List X) (p : Batch) (i : ℕ) :
    eval (clean B p) i = screen B.toFinset (eval p i) := by
  funext f
  unfold clean screen
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.filter_cons,eval_cons]
    by_cases h : dead B a.key
    · simp [h,ih,(dead_correct _ _).mp h]
    · simp [h,ih,mt (dead_correct _ _).mpr h]

lemma CapEq.transfer {p q : Profile X} {S : Profile X → Prop}
    (e : CapEq p q) (h : Covered S p) : Covered S q := by
  intro f hf
  have := e f
  unfold SmallValue at hf
  exact h.trans (by omega) (fun g => (e g).trans_le (min_le_right ..)) hf

def rectangle (n m : ℕ) (B : List X) (d : X → ℕ) (p q : Batch) :=
  clean B (multiply d (expand (tile n m) p) (expand (stretch n m) q))

theorem join_cert {n m i j : ℕ} (hm : m < n) (hi : i < n) (hj : j < m)
    {B : List X} {d : X → ℕ} {p q w : Batch} {js : List ℕ} {S : Profile X → Prop}
    (ok : missing (align (rectangle n m B d p q) w) js = 0)
    (present : ∀ k ∈ js, S (eval w k)) :
    Covered S (screen B.toFinset (merge d (eval p i) (eval q j))) := by
  refine CapEq.transfer ?_ (certified ok present (n*j+i))
  rw [rectangle,clean_ok]
  have e := mul_ok d (expand (tile n m) p) (expand (stretch n m) q) (n*j+i)
  rw [expand_ok (fun a => tile_bit a hi hj),expand_ok (fun a => stretch_bit a hm hi hj)] at e
  exact fun g => e _

def copyRows (n : ℕ) (q : Rows) : Batch :=
  q.map fun a => ⟨a,⟨ones n,0,0⟩⟩

lemma copy_ok {i n : ℕ} (hi : i < n) (q : Rows) : eval (copyRows n q) i = meaning q := by
  funext f
  simp [eval,copyRows,meaning,List.map_map,Function.comp_def,Lanes.val,ones,
    Nat.testBit_two_pow_sub_one,hi]

def unary (n : ℕ) (B : List X) (d : X → ℕ) (p : Batch) (q : Rows) :=
  clean B (projectTo B (multiply d p (copyRows n q)))

theorem star_cert {i n : ℕ} (hi : i < n) {B : List X} {d : X → ℕ}
    {p w : Batch} {q : Rows} {js : List ℕ} {S : Profile X → Prop}
    (ok : missing (align (unary n B d p q) w) js = 0)
    (present : ∀ k ∈ js, S (eval w k)) :
    Covered S (screen B.toFinset (rebag B.toFinset (merge d (eval p i) (meaning q)))) := by
  refine CapEq.transfer ?_ (certified ok present i)
  rw [unary,clean_ok,project_ok]
  have e := mul_ok d p (copyRows n q) i
  rw [copy_ok hi] at e
  intro g
  unfold screen rebag
  exact e _

end Sheehan.Sheet

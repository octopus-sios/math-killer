import Conjectures.BalancedArrays.U24Newton
import Conjectures.BalancedArrays.U24Grid

namespace BalancedArrays.U24.Low
noncomputable section

def value (x : ℝ) : Vec → ℝ
  | [] => 0
  | a::p => a + x*value x p

variable {x : ℝ} {a b k : ℕ} {f : ℕ → ℝ}

theorem plus_value (x : ℝ) (p q : Vec) : value x (plus p q) = value x p + value x q := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,value]
    | cons b q =>
      simp only [plus,value,ih,Int.cast_add]
      ring

theorem scale_value (x : ℝ) (a : ℤ) (p : Vec) : value x (scale a p) = a * value x p := by
  induction p with
  | nil => simp [scale,value]
  | cons b p ih =>
    simp only [scale,List.map_cons,value,Int.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem lin_value (x : ℝ) (a b : ℤ) (p : Vec) :
    value x (lin a b p) = (a+b*x) * value x p := by
  rw [lin,plus_value,scale_value,value,scale_value];push_cast;ring

theorem sub_value (x : ℝ) (p q : Vec) : value x (sub p q) = value x q - value x p := by
  rw [sub,plus_value,scale_value];push_cast;ring

private theorem nonneg (hx : 0 ≤ x) (p : Vec) (hp : (p.all fun a => 0 ≤ a) = true) :
    0 ≤ value x p := by
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    simp at hp
    rw [value]
    exact add_nonneg (by exact_mod_cast hp.1) (mul_nonneg hx (ih (by simpa using hp.2)))

private theorem strict (hx : 0 ≤ x) (p : Vec) (hp : (p.all fun a => 0 ≤ a) = true)
    (ht : 0 < p.headD 0) : 0 < value x p := by
  cases p with
  | nil => simp at ht
  | cons a p =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    change 0 < a at ht
    rw [value]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast ht) (mul_nonneg hx (nonneg hx _ hp.2))

private theorem chart (x : ℝ) (w : List Vec) :
    (differences w).map (value x) =
      List.zipWith (fun a b => b-a) (w.map (value x)) (w.map (value x)).tail := by
  induction w with
  | nil => simp [differences]
  | cons a w ih =>
    cases w with
    | nil => simp [differences]
    | cons b w =>
      rw [differences,List.map_cons,sub_value,ih]
      rfl

def tab (n k : ℕ) (f : ℕ → ℝ) := (List.range (k+1)).map fun i => f (n+i)

private theorem tab_step (n k : ℕ) (f : ℕ → ℝ) :
    List.zipWith (fun a b => b-a) (tab n (k+1) f) (tab n (k+1) f).tail = tab n k (delta f) := by
  apply List.ext_getElem
  · simp [tab]
  intro i hi hi'
  have hu : i < k+1 := by simpa [tab] using hi'
  simp [tab,List.getElem_zipWith,List.getElem_tail,delta,add_assoc]

private theorem tab_head {p : Vec} {ps : List Vec} (h : (p::ps).map (value x) = tab a k f) :
    value x p = f a := by
  simpa [tab,List.range_succ_eq_map] using congrArg (fun l : List ℝ => l.head?) h

private theorem all_pos (hx : 0 ≤ x) (w : List Vec) (hw : w.map (value x) = tab a k f)
    (hc : check k w = true) (hf : Deg k f) : ∀ i, a ≤ i → 0 ≤ f i := by
  induction k generalizing w f with
  | zero =>
    cases w with
    | nil => simp [check] at hc
    | cons p ps =>
      have hp := nonneg hx p (by simpa [check] using hc)
      rw [tab_head hw] at hp
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact hp
      | succ i _ ih => rwa [show f (i+1) = f i from sub_eq_zero.mp (hf i)]
  | succ k ih =>
    cases w with
    | nil => simp [check] at hc
    | cons p ps =>
      rw [check,Bool.and_eq_true] at hc
      have hp := nonneg hx p hc.1
      rw [tab_head hw] at hp
      have H := ih (f:=delta f) (differences (p::ps)) (by rw [chart,hw,tab_step]) hc.2 hf
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact hp
      | succ i hi ih => exact ih.trans (sub_nonneg.mp (H i hi))

theorem cert_pos {c : Cell} {mode : Kind} (h : cert c mode = true)
    (hx : 0 ≤ x) (hf : Deg (4*c.m) (fun n => value x (sample c mode n)))
    (n : ℕ) (hn : 80 ≤ n) : 0 < value x (sample c mode n) := by
  let f := fun n => value x (sample c mode n)
  let w := (List.range (4*c.m+1)).map fun i => sample c mode (80+i)
  have he : w.map (value x) = tab 80 (4*c.m) f := by simp [w,tab,f,Function.comp_def]
  rw [cert,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw : check (4*c.m) w = true := h.2
  obtain ⟨ps,hps⟩ : ∃ ps, w = sample c mode 80 :: ps := by
    unfold w
    rw [List.range_succ_eq_map]
    simp
  rw [hps] at he hw
  change 0 < f n
  by_cases hm : c.m = 0
  · rw [hm,mul_zero] at hw hf
    have H := strict hx _ (show (sample c mode 80).all (fun a => 0 ≤ a) = true from hw) h.1
    induction n, hn using Nat.le_induction with
    | base => exact H
    | succ n _ ih =>
      have h' : f (n+1) = f n := sub_eq_zero.mp (hf n)
      rwa [h']
  obtain ⟨k,hk⟩ : ∃ k, 4*c.m=k+1 := ⟨4*c.m-1,by omega⟩
  rw [hk] at hw he hf
  rw [check,Bool.and_eq_true] at hw
  have H := all_pos (a:=80) (k:=k) (f:=delta f) hx (differences (sample c mode 80::ps))
    (by rw [chart,he,tab_step]) hw.2 hf
  induction n, hn using Nat.le_induction with
  | base => exact strict hx _ hw.1 h.1
  | succ n hn ih => exact ih.trans_le (sub_nonneg.mp (H n hn))

end
end BalancedArrays.U24.Low

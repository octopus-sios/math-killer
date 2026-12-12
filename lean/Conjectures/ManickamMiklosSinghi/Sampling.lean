import Conjectures.ManickamMiklosSinghi.BernoulliOneSeventh
import Conjectures.ManickamMiklosSinghi.SevenKEquality

/-! Uniform approximation for the distribution on a prescribed set of
coordinates of a uniformly random k-set. -/
namespace ManickamMiklosSinghi.Sampling
open Finset Bernoulli SevenK
noncomputable section

variable {α : Type} [DecidableEq α]

theorem av_split (U : Finset α) (a : α) (ha : a ∈ U) (k : ℕ) (hk : k+1 < U.card)
    (f : Finset α → ℝ) :
    let q := ((k:ℝ)+1)/U.card
    av (U.powersetCard (k+1)) f =
      (1-q)*av ((U.erase a).powersetCard (k+1)) f +
        q*av ((U.erase a).powersetCard k) (fun S => f (insert a S)) := by
  let V := U.erase a
  let X := (V.powersetCard (k+1)).card
  let Y := (V.powersetCard k).card
  let W := (U.powersetCard (k+1)).card
  let q := ((k:ℝ)+1)/U.card
  have he : V.card+1=U.card := card_erase_add_one ha
  have hx : (0:ℝ) < X := by exact_mod_cast card_pos.mpr (slice_ne V (show k+1 ≤ V.card by omega))
  have hy : (0:ℝ) < Y := by exact_mod_cast card_pos.mpr (slice_ne V (show k ≤ V.card by omega))
  have hw : (0:ℝ) < W := by exact_mod_cast card_pos.mpr (slice_ne U hk.le)
  have hn : (0:ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
  have hm : U.card * Y = W*(k+1) := by
    unfold Y W
    rw [card_powersetCard,card_powersetCard,← he]
    exact Nat.add_one_mul_choose_eq _ _
  have hs : Y+X=W := by
    unfold Y X W
    rw [card_powersetCard,card_powersetCard,card_powersetCard,← he,Nat.choose_succ_succ]
  have hq : q = (Y:ℝ)/W := by
    apply (div_eq_div_iff hn.ne' hw.ne').mpr
    have hh : (U.card:ℝ) * Y = (W:ℝ)*(k+1) := by exact_mod_cast hm
    linarith
  have hq' : 1-q = (X:ℝ)/W := by
    rw [hq,← div_self hw.ne']
    rw [← sub_div]
    have hh : (Y:ℝ)+X=W := by exact_mod_cast hs
    congr 1
    linarith
  have split : (∑ S ∈ U.powersetCard (k+1), f S) =
      (∑ S ∈ V.powersetCard (k+1), f S) + ∑ S ∈ V.powersetCard k, f (insert a S) := by
    unfold V
    rw [sum_insert_slice U a k ha f,powersetCard_erase_eq]
    simp only [sum_filter,← sum_add_distrib]
    exact sum_congr rfl fun S _ => by by_cases h : a ∈ S <;> simp [h]
  dsimp only
  unfold av
  unfold q at hq hq'
  rw [split,hq',hq]
  change (_+_)/(W:ℝ) = (X:ℝ)/W*(_/X)+(Y:ℝ)/W*(_/Y)
  field_simp
  <;> ring

def pattern {m : ℕ} (e : Fin m ↪ α) (S : Finset α) : Cube m :=
  fun i => decide (e i ∈ S)

private theorem mixture (p q a b c d t η : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : |p-q| ≤ η)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : a ≤ c + t) (hd : b ≤ d + t) :
    (1-p)*a+p*b ≤ (1-q)*c+q*d+(t+η) := by
  have h1 : |b-a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : (p-q)*(b-a) ≤ η := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans he
  nlinarith only [h2,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hq'),
    mul_le_mul_of_nonneg_left hd hq]

/-- At every exposure the conditional probability differs from p by at
most η. The discrepancy budget is stated in counts to make it inductive. -/
theorem compare {m : ℕ} (U : Finset α) (k : ℕ) (e : Fin m ↪ α)
    (he : ∀ i, e i ∈ U) (hk : m ≤ k) (hn : k+m ≤ U.card)
    (p η : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hη : 0 ≤ η)
    (hbudget : |p*U.card-k| + m ≤ η*((U.card:ℝ)-m))
    (f : Cube m → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    E p f ≤ av (U.powersetCard k) (fun S => f (pattern e S)) + m*η := by
  induction m generalizing U k with
  | zero =>
    have hz (S) : pattern e S = Fin.elim0 := funext fun i => i.elim0
    simp only [E_zero_cube,hz,av_const (slice_ne U (show k ≤ U.card by omega)),Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ m ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    let a := e 0
    let V := U.erase a
    let d : Fin m ↪ α := ⟨fun i => e i.succ,fun _ _ h => Fin.succ_injective _ (e.injective h)⟩
    have hne (i : Fin m) : d i ≠ a := e.injective.ne (Fin.succ_ne_zero i)
    have hd (i : Fin m) : d i ∈ V := mem_erase.mpr ⟨hne i,he _⟩
    have ha := he 0
    have hv : V.card + 1 = U.card := card_erase_add_one ha
    have hvc : (V.card:ℝ)+1=U.card := by exact_mod_cast hv
    let q := ((k:ℝ)+1)/U.card
    have hpos : (0:ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
    have hq : 0 ≤ q := by unfold q; positivity
    have hq' : q ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast (show k+1 ≤ U.card by omega))
    have herr : |p-q| ≤ η := by
      rw [show p-q = (p*U.card-((k:ℝ)+1))/U.card by unfold q; field_simp <;> ring,
        abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
      push_cast at hbudget
      nlinarith only [hbudget, Nat.cast_nonneg (α:=ℝ) m, hη,
        mul_nonneg hη (Nat.cast_nonneg m)]
    let g (b : Bool) : Cube m → ℝ := fun v => f (Fin.cons b v)
    have hbound (b : Bool) : 0 ≤ E p (g b) ∧ E p (g b) ≤ 1 :=
      ⟨E_nn hp hp' (fun v => (hf _).1), (E_mono hp hp' (f:=g b) (g:=fun _ => 1)
        (fun v => (hf _).2)).trans_eq (E_const _ _)⟩
    have hbud (j : ℕ) (hj : k ≤ j) (hj' : j ≤ k+1) :
        |p*V.card-j| + m ≤ η*((V.card:ℝ)-m) := by
      rw [← hv] at hbudget
      push_cast at hbudget
      have hh := abs_le.mp (le_sub_iff_add_le.mpr hbudget)
      have hl : (k:ℝ) ≤ j := by exact_mod_cast hj
      have hu : (j:ℝ) ≤ k+1 := by exact_mod_cast hj'
      apply (le_sub_iff_add_le).mp
      apply abs_le.mpr
      constructor <;> nlinarith only [hh.1,hh.2,hp,hp',hl,hu]
    have h0 := ih V (k+1) d hd (by omega) (by omega) (hbud _ (by omega) le_rfl)
      (g false) (fun _ => hf _)
    have h1 := ih V k d hd (by omega) (by omega) (hbud _ le_rfl (by omega))
      (g true) (fun _ => hf _)
    have split0 (S) (hS : S ∈ V.powersetCard (k+1)) :
        f (pattern e S) = g false (pattern d S) := by
      have h : e 0 ∉ S := fun h => (mem_erase.mp ((mem_powersetCard.mp hS).1 h)).1 rfl
      apply congrArg f
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [pattern,h]
      · simp [pattern,d] <;> rfl
    have split1 (S) (_ : S ∈ V.powersetCard k) :
        f (pattern e (insert a S)) = g true (pattern d S) := by
      apply congrArg f
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [pattern,a]
      · simp [pattern,show e i.succ ≠ a from hne i,d] <;> rfl
    rw [av_split U a ha k (by omega),av_congr split0,av_congr split1,E_succ,E_add,E_mul,E_mul,
      Nat.cast_succ,add_mul,one_mul]
    exact mixture p q _ _ _ _ _ η hq hq' herr (hbound false).1 (hbound false).2
      (hbound true).1 (hbound true).2 h0 h1

end
end ManickamMiklosSinghi.Sampling

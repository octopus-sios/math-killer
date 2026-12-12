import Conjectures.ManickamMiklosSinghi.Foundation
import Conjectures.ManickamMiklosSinghi.SevenKExposure

/-! Quadratic backup, independent of all the spectral and moment bounds. -/
namespace ManickamMiklosSinghi.Quadratic
open Finset SevenK
noncomputable section

variable {n : ℕ}

def starLocal (j : Fin n) (a : ℕ) :=
  (univ.powersetCard (a+1)).filter (fun T : Finset (Fin n) => j ∈ T)

theorem extend_sum (f : Finset (Fin n) → ℝ) (a : ℕ) :
    ∑ S ∈ univ.powersetCard a, ∑ i ∈ Sᶜ, f (insert i S) =
      ((a:ℝ)+1)*(∑ S ∈ univ.powersetCard (a+1),f S) := by
  rw [← exposure_sum univ a f]
  simp_rw [powersetCard_erase_eq,sum_filter]
  rw [sum_comm (s:=univ) (t:=univ.powersetCard a)]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter]
  congr 1
  ext i
  simp

/-- Count a bad star member by extending the part away from the center. -/
theorem deficit {a : ℕ} (hn : a+1 < n) (x : Fin n → ℝ) (hx : ∑ i,x i = 0)
    (j : Fin n) (hmax : ∀ i,x i ≤ x j) (hj : 0 < x j) :
    (n-(a+1)) * ((starLocal j a).filter (fun T => ∑ i ∈ T,x i < 0)).card ≤
      (a+1)^2 * (nonnegKSubsets n (a+1) x).card := by
  let V := (univ : Finset (Fin n)).erase j
  let K := (univ : Finset (Fin n)).powersetCard (a+1)
  let Y := fun S : Finset (Fin n) => ∑ i ∈ S,x i
  let A := x j
  let G := nonnegKSubsets n (a+1) x
  let D := (starLocal j a).filter (fun T => Y T < 0)
  let f := fun T => max (-Y T) 0
  have hc : (0:ℝ) ≤ n-((a:ℝ)+1) := sub_nonneg.mpr (by exact_mod_cast hn.le)
  have he (S : Finset (Fin n)) (hS : S ∈ V.powersetCard a) :
      (if Y (insert j S) < 0 then ((n:ℝ)-(a+1))*A else 0) ≤
        ∑ i ∈ Sᶜ,f (insert i S) := by
    obtain ⟨hV,hcard⟩ := mem_powersetCard.mp hS
    split
    next ht =>
      have hnot : j ∉ S := fun h => (mem_erase.mp (hV h)).1 rfl
      have hy : A ≤ -Y S := by
        unfold Y at *
        rw [sum_insert hnot] at ht
        dsimp only [A]
        linarith
      have hcomp := (sum_add_sum_compl S x).trans hx
      calc
        _ ≤ ((n:ℝ)-(a+1))*(-Y S) := mul_le_mul_of_nonneg_left hy hc
        _ = ∑ i ∈ Sᶜ,-(x i+Y S) := by
          rw [sum_neg_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,
            hcard,Nat.cast_sub (show a ≤ n by omega)]
          dsimp only [Y]
          linarith
        _ ≤ _ := sum_le_sum fun i hi => by
          have hh : Y (insert i S) = x i + Y S := sum_insert (mem_compl.mp hi)
          rw [← hh]
          exact le_max_left _ _
    next => exact sum_nonneg fun _ _ => le_max_right _ _
  have hD : (D.card:ℝ)*(((n:ℝ)-(a+1))*A) ≤ ((a:ℝ)+1)*∑ T ∈ K,f T := by
    have H := sum_le_sum he
    rw [← sum_filter,sum_const,nsmul_eq_mul] at H
    have hc' : ((V.powersetCard a).filter (fun S => Y (insert j S) < 0)).card = D.card := by
      have h := sum_insert_slice univ j a (mem_univ _) (fun T => if Y T < 0 then 1 else 0)
      rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at h
      exact_mod_cast h
    rw [hc'] at H
    dsimp only [K]
    rw [← extend_sum f a]
    exact H.trans (sum_le_sum_of_subset_of_nonneg
      (show V.powersetCard a ⊆ univ.powersetCard a from fun T hT => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hT).2⟩) (fun S _ _ => sum_nonneg fun _ _ => le_max_right _ _))
  have htop : ∑ T ∈ K,f T ≤ (G.card:ℝ)*(((a:ℝ)+1)*A) := by
    have hzero : ∑ T ∈ K,Y T = 0 := by
      simp only [K,Y,powersetCard_sum univ (Nat.succ_pos a) x,hx,mul_zero]
    have hle (T) (hT : T ∈ K) :
        f T + Y T ≤ if 0 ≤ Y T then ((a:ℝ)+1)*A else 0 := by
      by_cases h : 0 ≤ Y T
      · rw [ite_eq_left h,show f T = 0 from max_eq_right (neg_nonpos.mpr h),zero_add]
        have h1 := sum_le_sum (s:=T) (fun i _ => hmax i)
        simpa [Y,A,(mem_powersetCard.mp hT).2,nsmul_eq_mul] using h1
      · simp [f,h,max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
    have h := sum_le_sum hle
    rw [sum_add_distrib,hzero,add_zero,← sum_filter,sum_const,nsmul_eq_mul] at h
    exact h
  have hh := hD.trans (mul_le_mul_of_nonneg_left htop (by positivity))
  have hh' : (((n:ℝ)-(a+1))*D.card)*A ≤ (((a:ℝ)+1)^2*G.card)*A := by linarith only [hh]
  have h := le_of_mul_le_mul_right hh' hj
  have h' : (↑(n-(a+1)):ℝ)*D.card ≤ (↑(a+1:ℕ):ℝ)^2*G.card := by
    rw [Nat.cast_sub hn.le]; push_cast; exact h
  exact_mod_cast h'

private theorem pascal_gap (l a d : ℕ) {b : ℕ} (h : l+d ≤ b) :
    (l+d).choose (a+1) ≤ l.choose (a+1)+d*b.choose a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,Nat.choose_succ_succ,Nat.succ_mul]
    rw [add_comm ((l+d).choose a),← add_assoc]
    exact Nat.add_le_add (ih (by omega)) (Nat.choose_le_choose a (by omega))

theorem quota {k : ℕ} (hk : 0 < k) (hn : 3*k^2 ≤ n) :
    k^2*(n-1).choose (k-1) ≤ (n-k)*(n-2*k).choose (k-1) := by
  have hn' : 3*k ≤ n := by nlinarith
  let L := (n-1).choose (k-1)
  let E := (n-2*k).choose (k-1)
  have he : (n-1)*L ≤ (n-1)*E + (2*k-1)*(k-1)*L := by
    rcases Nat.eq_or_lt_of_le (show 1 ≤ k by omega) with h|h
    · subst k
      simp [L,E]
    let a := k-2
    have ha : k-1=a+1 := by unfold a; omega
    have hd' : L ≤ E+(2*k-1)*(n-2).choose a := by
      have hh := pascal_gap (n-2*k) a (2*k-2) (b:=n-2) (by omega)
      rw [show n-2*k+(2*k-2)=n-2 by omega] at hh
      unfold L E
      rw [ha,show n-1=(n-2)+1 by omega,Nat.choose_succ_succ,
        show 2*k-1=2*k-2+1 by omega,Nat.succ_mul (2*k-2) ((n-2).choose a)]
      rw [add_comm ((n-2).choose a),← add_assoc]
      exact Nat.add_le_add_right hh _
    have hid : (n-1)*(n-2).choose a = L*(k-1) := by
      unfold L
      rw [ha,show n-1=(n-2)+1 by omega]
      exact Nat.add_one_mul_choose_eq _ _
    apply (Nat.mul_le_mul_left (n-1) hd').trans
    rw [mul_add,mul_left_comm (n-1) (2*k-1),hid]
    exact le_of_eq (by ring)
  have hsc : k^2+k+(2*k-1)*(k-1) ≤ n-1 := by
    have hi : (2*k-1)*(k-1)+3*k=2*k^2+1 := by
      have h1 : (2*k-1)+1=2*k := by omega
      have h2 : (k-1)+1=k := by omega
      nlinarith only [congrArg (fun z => z*(k-1+1)) h1,congrArg (fun z => 2*k*z) h2,h1,h2]
    omega
  have hbase : (k^2+k)*L ≤ (n-1)*E := by
    have h := Nat.mul_le_mul_right L hsc
    rw [add_mul] at h
    omega
  have hm : (n-1)*k^2 ≤ (n-k)*(k^2+k) := by
    have h : (n-k)+k=n := by omega
    nlinarith only [Nat.mul_le_mul_left k (show k^2+k ≤ n by omega),
      Nat.mul_le_mul_right (k^2) (show n-1 ≤ n by omega),congrArg (fun z => z*(k^2+k)) h]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n-1 by omega)
  calc
    _ = (n-1)*k^2*L := by unfold L; ring
    _ ≤ (n-k)*(k^2+k)*L := Nat.mul_le_mul_right _ hm
    _ = (n-k)*((k^2+k)*L) := mul_assoc _ _ _
    _ ≤ (n-k)*((n-1)*E) := Nat.mul_le_mul_left _ hbase
    _ = _ := by unfold E; ring

theorem off_star {k : ℕ} (hk : 0 < k) (hn : 3*k ≤ n)
    (x : Fin n → ℝ) (hx : ∑ i,x i = 0) (j : Fin n) (T : Finset (Fin n))
    (ht : T.card=k) (hj : j ∈ T) (hneg : ∑ i ∈ T,x i < 0) :
    (n-2*k).choose (k-1) ≤
      ((nonnegKSubsets n k x).filter (fun S => j ∉ S)).card := by
  let m := (n-k)-(n-k)%k
  have hmod := Nat.mod_lt (n-k) hk
  have h1 : n-2*k ≤ m-1 := by unfold m; omega
  have hm : 0 < m := by unfold m; omega
  have hsize : Tᶜ.card=n-k := by simp [card_compl,ht]
  have hc : 0 ≤ ∑ i ∈ Tᶜ,x i := by linarith only [sum_add_sum_compl T x,hx,hneg]
  have hne : (Tᶜ.powersetCard m).Nonempty :=
    card_pos.mp (by rw [card_powersetCard]; apply Nat.choose_pos; unfold m; omega)
  obtain ⟨V,hV,hv⟩ : ∃ V ∈ Tᶜ.powersetCard m, 0 ≤ ∑ i ∈ V,x i := by
    by_contra! h
    have hs := sum_neg h hne
    rw [powersetCard_sum _ hm] at hs
    exact hs.not_ge (mul_nonneg (Nat.cast_nonneg _) hc)
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hV
  have hG := mms_on (mms_of_dvd hk hm (Nat.dvd_sub_mod _)) V hcard x hv
  refine (Nat.choose_le_choose _ h1).trans (hG.trans (card_le_card ?_))
  intro S hS
  obtain ⟨⟨hs,hk'⟩,hp⟩ := mem_good.mp hS
  exact mem_filter.mpr ⟨mem_good.mpr ⟨⟨subset_univ _,hk'⟩,hp⟩,
    fun h => mem_compl.mp (hsub (hs h)) hj⟩

end
end ManickamMiklosSinghi.Quadratic

namespace ManickamMiklosSinghi
open Finset Quadratic

/-- Elementary backup at the quadratic threshold. -/
theorem mms_three_k_squared (n k : ℕ) (hk : 0 < k) (hn : 3*k^2 ≤ n) : MMSHolds n k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hn' : 3*(a+1) ≤ n := by nlinarith
  apply (mms_iff_sorted_zero (by omega)).mpr
  intro x hsort hx
  let j : Fin n := ⟨0,by omega⟩
  let G := nonnegKSubsets n (a+1) x
  let D := (starLocal j a).filter (fun T => ∑ i ∈ T,x i < 0)
  let L := (n-1).choose a
  let O := G.filter (fun S => j ∉ S)
  have he : G.card+D.card = L+O.card := by
    have hL : (starLocal j a).card = L := by
      simpa [starLocal,L] using card_filter_powersetCard_subset ({j} : Finset (Fin n)) univ
        (a+1) (subset_univ _) (by simp)
    have h1 := card_filter_add_card_filter_not (s:=G) (fun S => j ∈ S)
    have h2 := card_filter_add_card_filter_not (s:=starLocal j a) (fun S => 0 ≤ ∑ i ∈ S,x i)
    have hu : G.filter (fun S => j ∈ S) =
        (starLocal j a).filter (fun S => 0 ≤ ∑ i ∈ S,x i) := by
      ext S
      simp only [G,nonnegKSubsets,good,starLocal,mem_filter]
      tauto
    rw [hu] at h1
    rw [hL] at h2
    simp only [not_le] at h2
    change _ + D.card = L at h2
    change _ + O.card = G.card at h1
    omega
  by_contra! h
  change G.card < L at h
  have hd : O.card < D.card := by omega
  obtain ⟨T,hT⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨ht,hneg⟩ := mem_filter.mp hT
  obtain ⟨hK,hj⟩ := mem_filter.mp ht
  have hmax (i) : x i ≤ x j := hsort (show j ≤ i from Nat.zero_le _)
  have hpos : 0 < x j := by
    by_contra! hj'
    have hc := sum_nonpos (s:=Tᶜ) (fun i _ => (hmax i).trans hj')
    linarith only [hc,hneg,sum_add_sum_compl T x,hx]
  have ho : (n-2*(a+1)).choose a ≤ O.card :=
    off_star hk hn' x hx j T (mem_powersetCard.mp hK).2 hj hneg
  have hu : (n-(a+1))*D.card ≤ (a+1)^2*G.card := deficit (by omega) x hx j hmax hpos
  have hl : (a+1)^2*L ≤ (n-(a+1))*O.card :=
    (quota hk hn).trans (Nat.mul_le_mul_left _ ho)
  exact (Nat.mul_lt_mul_of_pos_left hd (show 0 < n-(a+1) by omega)).not_ge
    (hu.trans ((Nat.mul_le_mul_left _ h.le).trans hl))

end ManickamMiklosSinghi

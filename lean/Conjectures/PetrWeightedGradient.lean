import Conjectures.PetrWeightedFace
import Conjectures.PetrWeighted

namespace PetrTemperateIntersecting.Weighted
open Finset
open PetrTemperateIntersecting.Slice

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    {D : Finset (Finset α)} {K : Finset α}

variable {S : Finset (Finset α)}

private theorem swap_rows (S : Finset (Finset α)) (rows : Finset α → Finset α)
    (w : Finset α → α → ℚ) :
    (∑ A ∈ S, ∑ x ∈ rows A, w A x) =
      ∑ x, ∑ A ∈ S with x ∈ rows A, w A x := by
  simp only [sum_filter]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro A _
  rw [sum_ite_mem,univ_inter]

private theorem transfer (S T : Finset (Finset α)) (rows cols : Finset α → Finset α)
    (extn : α → Finset α → Finset α) (w : Finset α → α → ℚ)
    (hw : ∀ A x, 0 ≤ w A x)
    (hm : ∀ A ∈ S, ∀ x ∈ rows A, extn x A ∈ T ∧ x ∈ cols (extn x A))
    (hi : ∀ A ∈ S, ∀ B ∈ S, ∀ x ∈ rows A, x ∈ rows B → extn x A = extn x B → A = B) :
    (∑ A ∈ S, ∑ x ∈ rows A, w (extn x A) x) ≤ ∑ Y ∈ T, ∑ x ∈ cols Y, w Y x := by
  rw [swap_rows,swap_rows]
  apply sum_le_sum
  intro x _
  have hs : (S.filter (fun A => x ∈ rows A)).image (extn x) ⊆ T.filter (fun Y => x ∈ cols Y) := by
    intro Y hy
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr (hm A (mem_filter.mp hA).1 x (mem_filter.mp hA).2)
  have he : Set.InjOn (extn x) ↑(S.filter (fun A => x ∈ rows A)) := by
    intro A hA B hB
    exact hi A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 x
      (mem_filter.mp hA).2 (mem_filter.mp hB).2
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun Y => w Y x) hs (fun Y _ _ => hw Y x)
  rw [sum_image he] at hh
  exact hh

private theorem primary_transfer (hn : Fintype.card α = 2*k) (hd : D ⊆ layer α k)
    (hs : S ⊆ D) (P : Finset α → Prop) [DecidablePred P] :
    (∑ K ∈ S, ∑ a ∈ Kᶜ with P (insert a K),
      ∑ i ∈ absent D (insert a K), edgeCost k D a i) ≤
      ∑ Y ∈ layer α (k+1) with P Y, faceGrad k D Y := by
  refine le_trans (transfer S ((layer α (k+1)).filter P)
    (fun K => Kᶜ.filter fun a => P (insert a K)) (present D) (fun x K => insert x K)
    (fun Y a => ∑ i ∈ absent D Y, edgeCost k D a i)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_ ?_) ?_
  · intro K hK a ha
    obtain ⟨hu,hp⟩ := mem_filter.mp ha
    have h := mem_compl.mp hu
    exact ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_insert_of_notMem h,(mem_powersetCard.mp (hd (hs hK))).2]⟩,hp⟩,
      mem_filter.mpr ⟨mem_insert_self _ _,by rw [erase_insert h]; exact hs hK⟩⟩
  · intro A _ B _ x hx hy he
    have h := congrArg (fun Z : Finset α => Z.erase x) he
    simpa only [erase_insert (mem_compl.mp (mem_filter.mp hx).1),
      erase_insert (mem_compl.mp (mem_filter.mp hy).1)] using h
  · exact sum_le_sum fun Y hy => faceGrad_discord hn D
      (mem_powersetCard.mp (mem_filter.mp hy).1).2

private theorem mirror_transfer (hn : Fintype.card α = 2*k) (hd : D ⊆ layer α k)
    (hi : Intersecting D) (hs : S ⊆ D) (P : Finset α → Prop) [DecidablePred P] :
    (∑ K ∈ S, ∑ i ∈ K with P (insert i Kᶜ),
      ∑ a ∈ present D (insert i Kᶜ), edgeCost k D a i) ≤
      ∑ Y ∈ layer α (k+1) with P Y, faceGrad k D Y := by
  refine le_trans (transfer S ((layer α (k+1)).filter P)
    (fun K => K.filter fun i => P (insert i Kᶜ)) (absent D) (fun i K => insert i Kᶜ)
    (fun Y i => ∑ a ∈ present D Y, edgeCost k D a i)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_ ?_) ?_
  · intro K hK i h
    obtain ⟨hu,hp⟩ := mem_filter.mp h
    have h' : i ∉ Kᶜ := fun hh => mem_compl.mp hh hu
    have hc := (mem_powersetCard.mp (hd (hs hK))).2
    have hx : Kᶜ ∉ D := fun hh => hi K (hs hK) Kᶜ hh disjoint_compl_right
    exact ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_insert_of_notMem h',card_compl,hn]; omega⟩,hp⟩,
      mem_filter.mpr ⟨mem_insert_self _ _,by rw [erase_insert h']; exact hx⟩⟩
  · intro A _ B _ x hx hy he
    have h := congrArg (fun Z : Finset α => (Z.erase x)ᶜ) he
    have ha : x ∉ Aᶜ := fun hh => mem_compl.mp hh (mem_filter.mp hx).1
    have hb : x ∉ Bᶜ := fun hh => mem_compl.mp hh (mem_filter.mp hy).1
    simpa only [erase_insert ha,erase_insert hb,compl_compl] using h
  · apply sum_le_sum
    intro Y hy
    rw [sum_comm]
    exact faceGrad_discord hn D (mem_powersetCard.mp (mem_filter.mp hy).1).2


def small (D : Finset (Finset α)) (K : Finset α) :=
  Kᶜ.filter fun a => shadowCount D (insert a K) ≤ 2

def primary (k : ℕ) (D : Finset (Finset α)) (K : Finset α) (rows : Finset α) :=
  ∑ a ∈ rows, ∑ i ∈ absent D (insert a K), edgeCost k D a i

def mirrors (D : Finset (Finset α)) (K : Finset α) : ℚ :=
  ∑ i ∈ K, ((present D (insert i Kᶜ)).card : ℚ)

def mirrorPay (k : ℕ) (D : Finset (Finset α)) (K : Finset α) :=
  ∑ i ∈ K with ¬ shadowCount D (insert i Kᶜ) ≤ 2,
    ∑ a ∈ present D (insert i Kᶜ), edgeCost k D a i

def A (k : ℕ) (D : Finset (Finset α)) (K : Finset α) :=
  primary k D K (qRows k D K)

def B (k : ℕ) (D : Finset (Finset α)) (K : Finset α) :=
  primary k D K (small D K) + mirrorPay k D K

def spent (k : ℕ) (D : Finset (Finset α)) (K : Finset α) :=
  75/1000*A k D K + 925/1000*B k D K

theorem spent_bound (hn : Fintype.card α = 2*k) (hd : D ⊆ layer α k)
    (hi : Intersecting D) : ∑ K ∈ D, spent k D K ≤ V k D := by
  let P := fun Y => shadowCount D Y ≤ 2
  have hb : ∑ K ∈ D, B k D K ≤ V k D := by
    have he := add_le_add (primary_transfer hn hd (Subset.refl _) P)
      (mirror_transfer hn hd hi (Subset.refl _) (fun Y => ¬ P Y))
    rw [sum_filter_add_sum_filter_not, ← sum_add_distrib] at he
    exact he
  have ha : ∑ K ∈ D, A k D K ≤ V k D := by
    have hh := primary_transfer hn hd (Subset.refl _)
      (fun Y => 2 * shadowCount D Y ≤ (k:ℚ)+1)
    exact hh.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun Y _ _ => faceGrad_nonneg k D Y)
  unfold spent
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [ha,hb]

def penalty (k : ℕ) (D : Finset (Finset α)) (u : ℚ) (a i : α) : ℚ :=
  u * ((Slice.coeff k D a)^2 + (Slice.coeff k D i)^2)

private theorem loss_total (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    (hK : K.card = k) (D : Finset (Finset α)) {u : ℚ} (hu : 0 ≤ u) :
    (∑ a ∈ Kᶜ, ∑ i ∈ K, penalty k D u a i) ≤ u * k := by
  have hc : Kᶜ.card = k := by rw [card_compl,hn,hK]; omega
  have h := coeff_norm hk hn D
  rw [← sum_compl_add_sum K] at h
  simp only [penalty,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hK,hc]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hu (Nat.cast_nonneg (α := ℚ) k))]

private theorem primary_lower (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k) (hK : K ∈ D) {u p z : ℚ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (h : ∀ x y : ℚ, p-u*(x^2+y^2) ≤ (1+x-y)^2)
    {R : Finset α} (hs : R ⊆ Kᶜ)
    (hz : ∀ a ∈ R, z ≤ (k:ℚ)+1-shadowCount D (insert a K)) :
    p*z*R.card - u*k ≤ primary k D K R := by
  have hc := (mem_powersetCard.mp (hd hK)).2
  have hl := (sum_le_sum_of_subset_of_nonneg
      (f := fun a => ∑ i ∈ K, penalty k D u a i) hs
      (fun _ _ _ => sum_nonneg fun _ _ => by unfold penalty; positivity)).trans
        (loss_total hk hn hc D hu)
  have he (a : α) (ha : a ∈ R) :
      p*z - (∑ i ∈ K, penalty k D u a i) ≤
        ∑ i ∈ absent D (insert a K), edgeCost k D a i := by
    have hx := mem_compl.mp (hs ha)
    have hy : (insert a K).card = k+1 := by rw [card_insert_of_notMem hx,hc]
    have hm : absent D (insert a K) ⊆ K := by
      intro i hi
      obtain ⟨he,hg⟩ := mem_filter.mp hi
      rcases mem_insert.mp he with rfl|h'
      · rw [erase_insert hx] at hg
        exact (hg hK).elim
      · exact h'
    have hh := sum_le_sum_of_subset_of_nonneg (f := penalty k D u a) hm
      (fun _ _ _ => by unfold penalty; positivity)
    have he := sum_le_sum (s := absent D (insert a K)) (fun i _ =>
      show p - penalty k D u a i ≤ edgeCost k D a i from h _ _)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,absent_card hd hy] at he
    linarith only [he,hh,mul_le_mul_of_nonneg_left (hz a ha) hp]
  have hi := sum_le_sum he
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hi
  unfold primary
  linarith only [hi,hl]

private theorem mirror_lower (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k) (hi : Intersecting D) (hK : K ∈ D)
    {u p : ℚ} (hu : 0 ≤ u) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : ∀ x y : ℚ, p-u*(x^2+y^2) ≤ (1+x-y)^2) :
    p*mirrors D K - (2+u)*k ≤ mirrorPay k D K := by
  have hc := (mem_powersetCard.mp (hd hK)).2
  have he (i : α) (hi' : i ∈ K) :
      p * ((present D (insert i Kᶜ)).card:ℚ) - 2 - (∑ a ∈ Kᶜ, penalty k D u a i) ≤
        (if ¬ shadowCount D (insert i Kᶜ) ≤ 2 then
          ∑ a ∈ present D (insert i Kᶜ), edgeCost k D a i else 0) := by
    have hx : i ∉ Kᶜ := by simpa using hi'
    split
    · have hm : present D (insert i Kᶜ) ⊆ Kᶜ := by
        intro a ha
        obtain ⟨he,hg⟩ := mem_filter.mp ha
        rcases mem_insert.mp he with rfl|h'
        · rw [erase_insert hx] at hg
          exact (hi K hK Kᶜ hg disjoint_compl_right).elim
        · exact h'
      have hl := sum_le_sum_of_subset_of_nonneg (f := fun a => penalty k D u a i) hm
        (fun _ _ _ => by unfold penalty; positivity)
      have hh := sum_le_sum (s := present D (insert i Kᶜ)) (fun a _ =>
        show p - penalty k D u a i ≤ edgeCost k D a i from h _ _)
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
      linarith only [hh,hl]
    · rename_i hnot
      have hy : (insert i Kᶜ).card = k+1 := by rw [card_insert_of_notMem hx,card_compl,hn,hc]; omega
      have hz : ((present D (insert i Kᶜ)).card:ℚ) ≤ 2 := (present_card hd hy).trans_le
        (not_not.mp hnot)
      have hn' : 0 ≤ ∑ a ∈ Kᶜ, penalty k D u a i :=
        sum_nonneg fun _ _ => by unfold penalty; positivity
      linarith only [mul_le_mul_of_nonneg_left hz hp,hp',hn']
  have hh := sum_le_sum he
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,hc,
    sum_comm (s := K)] at hh
  unfold mirrorPay mirrors
  rw [sum_filter]
  linarith only [hh,loss_total hk hn hc D hu]

theorem local_energy (hk : 65536 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k) (hi : Intersecting D) (hK : K ∈ D)
    {C s : ℚ} (hz : (q k D K : ℚ) < 2 → C ≤ 0) (hc : C ≤ (q k D K : ℚ)^2)
    (hs : s ≤ ((small D K).card : ℚ)^2)
    (hcap : s ≤ 67/100*(k:ℚ)^2) (hsr : s ≤ mirrors D K)
    (hm : 3*C ≤ 2*s+mirrors D K) :
    2*C ≤ 962/1000*spent k D K := by
  have hk' : (65536:ℚ) ≤ k := by exact_mod_cast hk
  have hs' : ((small D K).card:ℚ) ≤ k := by
    have he := card_le_card (show small D K ⊆ Kᶜ from filter_subset _ _)
    rw [card_compl,hn,(mem_powersetCard.mp (hd hK)).2] at he
    exact_mod_cast (show (small D K).card ≤ k by omega)
  have hc' (a) (ha : a ∈ small D K) : (k:ℚ)-1 ≤ (k:ℚ)+1-shadowCount D (insert a K) := by
    linarith only [(mem_filter.mp ha).2]
  have hs1 := primary_lower (by omega) hn hd hK (by norm_num) (by norm_num)
    edge_loss_four (R := small D K) (filter_subset _ _) hc'
  have hs2 := primary_lower (by omega) hn hd hK (by norm_num) (by norm_num)
    edge_loss_fortynine (R := small D K) (filter_subset _ _) hc'
  have hsub : small D K ⊆ qRows k D K := by
    intro a ha
    obtain ⟨hu,hz⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hu, by linarith⟩
  have hal : primary k D K (small D K) ≤ A k D K :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine local_weight hk' (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    hz hc hs hcap hsr hm ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · exact add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  · intro hq
    exact q_cost (by omega) hn hd hK (by exact_mod_cast hq)
  · have hq (a) (ha : a ∈ qRows k D K) : (k:ℚ)/2 ≤ (k:ℚ)+1-shadowCount D (insert a K) := by
      linarith only [(mem_filter.mp ha).2]
    have ha := primary_lower (by omega) hn hd hK (by norm_num) (by norm_num)
      edge_loss_four (R := qRows k D K) (filter_subset _ _) hq
    unfold A q
    linarith only [ha]
  · linarith only [hal,hs2,hs',hk']
  · have hb := mirror_lower (by omega) hn hd hi hK (by norm_num) (by norm_num)
      (by norm_num) edge_loss_four
    unfold B
    unfold mirrors at hb
    linarith only [hb,hs1,hs',hk']
  · have hb := mirror_lower (by omega) hn hd hi hK (by norm_num) (by norm_num)
      (by norm_num) edge_loss_fortynine
    unfold B
    unfold mirrors at hb
    linarith only [hb,hs2,hs',hk']

end PetrTemperateIntersecting.Weighted

import Conjectures.PetrTemperateAsymptotic

/-! Charges to the Johnson gradient of the virtual middle layer.

All sums are unnormalized. We orient each discordant edge from the present
to the absent vertex. At a face Y the orientation is encoded by a pair a,i:
Y−a is present and Y−i is absent. -/

namespace PetrTemperateIntersecting.Slice

open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
  {D F : Finset (Finset α)} {Y K : Finset α}

def edgeCost (k : ℕ) (D : Finset (Finset α)) (a i : α) : ℚ :=
  (1 + coeff k D a - coeff k D i)^2

theorem faceGrad_nonneg (k : ℕ) (D : Finset (Finset α)) (Y : Finset α) :
    0 ≤ faceGrad k D Y :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

theorem present_card (hd : D ⊆ layer α k) (hy : Y.card = k+1) :
    ((present D Y).card:ℚ) = shadowCount D Y := by
  have he : (Y.powersetCard k).filter (· ∈ D) = D.filter (· ⊆ Y) := by
    ext A
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.1⟩, fun h => ⟨⟨h.2,(mem_powersetCard.mp (hd h.1)).2⟩,h.1⟩⟩
  have h := erase_sum hy (ind D)
  unfold ind at h
  rw [sum_boole, sum_boole, he] at h
  exact h.symm

theorem absent_card (hd : D ⊆ layer α k) (hy : Y.card = k+1) :
    ((absent D Y).card:ℚ) = (k:ℚ)+1 - shadowCount D Y := by
  rw [← present_card hd hy]
  have h : (present D Y).card + (absent D Y).card = k+1 :=
    (card_filter_add_card_filter_not (s := Y) (fun x => Y.erase x ∈ D)).trans hy
  rw [eq_sub_iff_add_eq,add_comm]
  exact_mod_cast h

private theorem coeff_le (hk : 1 ≤ k) (hn : Fintype.card α = 2*k) (D : Finset (Finset α))
    (S : Finset α) : ∑ x ∈ S, coeff k D x ^ 2 ≤ 1 :=
  (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (coeff_norm hk hn D)

/-! ### Faces with two or more lows -/

private theorem pair_margin {z m : ℚ} (hz : 3 ≤ z) (hm : 2 ≤ m) (x y : ℚ) :
    100 ≤ 1000*(1+x-y)^2 + 93*(z*x^2 + m*y^2) := by
  nlinarith only [sq_nonneg (10*(x-y)+9), sq_nonneg (3*x+2*y), sq_nonneg x, sq_nonneg y,
    mul_le_mul_of_nonneg_right hz (sq_nonneg x), mul_le_mul_of_nonneg_right hm (sq_nonneg y)]

theorem discord_cost (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    (hy : Y.card = k+1) (hz : (3:ℚ) ≤ (present D Y).card)
    (hm : (2:ℚ) ≤ (absent D Y).card) :
    7 * (present D Y).card * (absent D Y).card ≤ 1000 * faceGrad k D Y := by
  let P := present D Y
  let M := absent D Y
  let b := coeff k D
  have hc : (∑ x ∈ P, b x^2) + (∑ x ∈ M, b x^2) ≤ 1 := by
    rw [show (∑ x ∈ P, b x^2) + (∑ x ∈ M, b x^2) = ∑ x ∈ Y, b x^2 from
      sum_filter_add_sum_filter_not Y (fun x => Y.erase x ∈ D) _]
    exact coeff_le hk hn D Y
  have h : (∑ _x ∈ P, ∑ _y ∈ M, (100:ℚ)) ≤
      ∑ x ∈ P, ∑ y ∈ M, (1000*(1+b x-b y)^2 +
        93*((P.card:ℚ)*b x^2 + M.card*b y^2)) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => pair_margin hz hm (b x) (b y)
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at h
  have hc' := mul_le_mul_of_nonneg_left hc (show (0:ℚ) ≤ P.card*M.card by positivity)
  unfold P M b at *
  linarith only [h, hc', faceGrad_discord hn D hy]

private theorem many_pairs {n z m l : ℚ} (hn : 10^18 ≤ n) (h : z+m=n+1)
    (hz : 3 ≤ z) (hm : 0 ≤ m) (hl : l ≤ m) (hc : 2*l ≤ z^2) :
    1000000*l ≤ z*m := by
  by_cases h' : (1000000:ℚ) ≤ z
  · linarith only [hl, mul_le_mul_of_nonneg_right h' hm]
  · have hm : 1000000*z ≤ m := by linarith
    linarith only [hc, mul_le_mul_of_nonneg_left hm (show 0 ≤ z by linarith), sq_nonneg z]

theorem many_low_face (hk : 10^18 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k) (hy : Y.card = k+1) {l : ℚ} (hl : 2 ≤ l)
    (hz : 3 ≤ shadowCount D Y) (hu : shadowCount D Y + l ≤ (k:ℚ)+1)
    (hc : 2*l ≤ (shadowCount D Y)^2) :
    1000*l ≤ faceGrad k D Y := by
  have hm := absent_card hd hy
  have hp := present_card hd hy
  have h := discord_cost (by omega) hn hy (D := D) (by linarith) (by linarith)
  rw [hp,hm] at h
  have hk' : (10:ℚ)^18 ≤ k := by exact_mod_cast hk
  have he := many_pairs (z := shadowCount D Y) (m := (k:ℚ)+1 - shadowCount D Y)
    hk' (by ring) hz (by linarith) (by linarith) hc
  linarith

def manyLow (F : Finset (Finset α)) (k : ℕ) :=
  (level F (k+1)).filter (fun Y => 2 ≤ shadowCount (level F (k-1)) Y)

def L₂ (F : Finset (Finset α)) (k : ℕ) : ℚ :=
  ∑ Y ∈ manyLow F k, shadowCount (level F (k-1)) Y

theorem many_low_bound (hk : 10^18 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k)
    (h : ∀ Y ∈ manyLow F k, 3 ≤ shadowCount D Y ∧
      shadowCount D Y + shadowCount (level F (k-1)) Y ≤ (k:ℚ)+1 ∧
      2*shadowCount (level F (k-1)) Y ≤ (shadowCount D Y)^2) :
    1000 * L₂ F k ≤ V k D := by
  have he : manyLow F k ⊆ layer α (k+1) :=
    (filter_subset _ _).trans (level_sub (fun A _ => subset_univ A) _)
  rw [L₂, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := faceGrad k D) he
    (fun Y _ _ => faceGrad_nonneg k D Y))
  apply sum_le_sum
  intro Y hy
  obtain ⟨hz,hu,hc⟩ := h Y hy
  exact many_low_face hk hn hd (mem_powersetCard.mp (he hy)).2 (mem_filter.mp hy).2 hz hu hc


/-! ### Charging rows to faces

The two transfers below charge opposite ends of the same oriented edge.
For the simultaneous bound we partition the *faces* before applying them. -/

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

/-! ### Rows whose face is at most half occupied -/

def qRows (k : ℕ) (D : Finset (Finset α)) (K : Finset α) :=
  Kᶜ.filter fun a => 2 * shadowCount D (insert a K) ≤ (k:ℚ)+1

def q (k : ℕ) (D : Finset (Finset α)) (K : Finset α) := (qRows k D K).card

private theorem sum_div {β : Type*} (s : Finset β) (f : β → ℚ) (d : ℚ) :
    (∑ x ∈ s, f x) / d = ∑ x ∈ s, f x / d := by
  simp only [div_eq_mul_inv, sum_mul]

private theorem row_margin (x y : ℚ) :
    1/8 - x^2/6 - y^2 ≤ (1+x-y)^2 := by
  nlinarith only [sq_nonneg (1+x-2*y),sq_nonneg (4*x+3)]

private theorem row_cost (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k) (hK : K ∈ D) {a : α} (ha : a ∈ qRows k D K) :
    (k:ℚ)/2 * (1/8 - (coeff k D a)^2/6) - 1 ≤
      ∑ i ∈ absent D (insert a K), edgeCost k D a i := by
  let M := absent D (insert a K)
  obtain ⟨hu,hz⟩ := mem_filter.mp ha
  have hy : (insert a K).card = k+1 := by
    rw [card_insert_of_notMem (mem_compl.mp hu), (mem_powersetCard.mp (hd hK)).2]
  have hm : (k:ℚ)/2 ≤ M.card := by
    unfold M; rw [absent_card hd hy]; linarith
  by_cases h : 0 ≤ 1/8 - (coeff k D a)^2/6
  · have hh : (∑ i ∈ M, (1/8 - (coeff k D a)^2/6 - (coeff k D i)^2)) ≤
        ∑ i ∈ M, edgeCost k D a i := sum_le_sum fun _ _ => row_margin _ _
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
    change _ ≤ ∑ i ∈ M, edgeCost k D a i
    linarith only [hh, coeff_le hk hn D M, mul_le_mul_of_nonneg_right hm h]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ k/2 by positivity) (not_le.mp h).le
    exact le_trans (by linarith only [hh]) (sum_nonneg fun _ _ => sq_nonneg _)

theorem q_cost (hk : 1200 ≤ k) (hn : Fintype.card α = 2*k) (hd : D ⊆ layer α k)
    (hK : K ∈ D) (hq : 2 ≤ q k D K) :
    (k:ℚ)*q k D K ≤ 50 * ∑ a ∈ qRows k D K,
      ∑ i ∈ absent D (insert a K), edgeCost k D a i := by
  have h := sum_le_sum (s := qRows k D K) fun a ha => row_cost (by omega) hn hd hK ha
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← sum_div] at h
  have hq' : (2:ℚ) ≤ (qRows k D K).card := by exact_mod_cast hq
  have hk' : (1200:ℚ) ≤ k := by exact_mod_cast hk
  unfold q
  linarith only [h, mul_le_mul_of_nonneg_left (coeff_le (by omega) hn D (qRows k D K))
    (Nat.cast_nonneg (α := ℚ) k), mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α := ℚ) k),
    mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℚ) (qRows k D K).card)]

theorem q_bound (hk : 1200 ≤ k) (hn : Fintype.card α = 2*k) (hd : D ⊆ layer α k) :
    (∑ K ∈ D with 2 ≤ q k D K, (k:ℚ)*q k D K) ≤ 50 * V k D := by
  let S := D.filter (fun K => 2 ≤ q k D K)
  let P := fun Y => 2 * shadowCount D Y ≤ (k:ℚ)+1
  have h := primary_transfer hn hd (show S ⊆ D from filter_subset _ _) P
  have h' : (∑ Y ∈ layer α (k+1) with P Y, faceGrad k D Y) ≤ V k D :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => faceGrad_nonneg _ _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans h') (by norm_num : (0:ℚ) ≤ 50))
  rw [mul_sum]
  exact sum_le_sum fun K hK => q_cost hk hn hd (mem_filter.mp hK).1 (mem_filter.mp hK).2


/-! ### Primary and mirror estimates

We may sum the estimates over an arbitrary subfamily S ⊆ D. For each
K ∈ S, primary edges use the sparse faces K+a. Mirror edges use only the
nonsparse faces Kᶜ+i and are charged at the absent end Kᶜ. -/

def tinyRows (D : Finset (Finset α)) (K : Finset α) :=
  Kᶜ.filter fun a => shadowCount D (insert a K) ≤ (10:ℚ)^9

def mirrorCount (D : Finset (Finset α)) (K : Finset α) : ℕ :=
  (((tinyRows D K) ×ˢ K).filter (fun p => (insert p.1 (K.erase p.2))ᶜ ∈ D)).card

def marks (k : ℕ) (D : Finset (Finset α)) (K : Finset α) : ℚ :=
  (k:ℚ)*(tinyRows D K).card + mirrorCount D K

def mirrorRow (D : Finset (Finset α)) (K : Finset α) (i : α) : Finset α :=
  (tinyRows D K).filter (fun a => (insert a (K.erase i))ᶜ ∈ D)

theorem mirrorCount_eq (D : Finset (Finset α)) (K : Finset α) :
    (mirrorCount D K : ℚ) = ∑ i ∈ K, ((mirrorRow D K i).card : ℚ) := by
  unfold mirrorCount mirrorRow
  simp only [← sum_boole, sum_product]
  rw [sum_comm]

theorem mirrorRow_sub (D : Finset (Finset α)) (K : Finset α) (i : α) :
    mirrorRow D K i ⊆ present D (insert i Kᶜ) := by
  intro a ha
  obtain ⟨hu,he⟩ := mem_filter.mp ha
  rw [compl_insert,compl_erase] at he
  exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hu).1, he⟩

private def loss (k : ℕ) (D : Finset (Finset α)) (a i : α) : ℚ :=
  2000 * ((coeff k D a)^2 + (coeff k D i)^2)

private theorem loss_nonneg (k : ℕ) (D : Finset (Finset α)) (a i : α) : 0 ≤ loss k D a i := by
  unfold loss; positivity

private theorem edge_margin (k : ℕ) (D : Finset (Finset α)) (a i : α) :
    999/1000 - loss k D a i ≤ edgeCost k D a i := by
  unfold loss edgeCost
  nlinarith only [sq_nonneg (1000*(coeff k D a - coeff k D i)+1),
    sq_nonneg (coeff k D a + coeff k D i)]

private theorem loss_total (hk : 1 ≤ k) (hn : Fintype.card α = 2*k) (hK : K.card = k)
    (D : Finset (Finset α)) :
    (∑ a ∈ Kᶜ, ∑ i ∈ K, loss k D a i) ≤ 2000 * (k:ℚ) := by
  have hc : Kᶜ.card = k := by rw [card_compl,hn,hK]; omega
  have h := coeff_norm hk hn D
  rw [← sum_compl_add_sum K] at h
  simp only [loss,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hK,hc]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℚ) k)]

private theorem primary_row (hd : D ⊆ layer α k) (hK : K ∈ D) {a : α}
    (ha : a ∈ tinyRows D K) :
    999/1000 * (k:ℚ) - 10^9 - (∑ i ∈ K, loss k D a i) ≤
      ∑ i ∈ absent D (insert a K), edgeCost k D a i := by
  obtain ⟨hu,hs⟩ := mem_filter.mp ha
  have hx := mem_compl.mp hu
  have hy : (insert a K).card = k+1 := by
    rw [card_insert_of_notMem hx, (mem_powersetCard.mp (hd hK)).2]
  have hm : absent D (insert a K) ⊆ K := by
    intro i hi
    obtain ⟨he,hg⟩ := mem_filter.mp hi
    rcases mem_insert.mp he with rfl|h
    · rw [erase_insert hx] at hg
      exact (hg hK).elim
    · exact h
  have hl := sum_le_sum_of_subset_of_nonneg (f := loss k D a) hm
    (fun i _ _ => loss_nonneg _ _ _ _)
  have he := sum_le_sum (s := absent D (insert a K)) (fun i _ => edge_margin k D a i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,absent_card hd hy] at he
  linarith only [he,hl,hs]

private theorem primary_cost (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k) (hK : K ∈ D) :
    999/1000 * ((k:ℚ)*(tinyRows D K).card) - (10^9+2000)*k ≤
      ∑ a ∈ tinyRows D K, ∑ i ∈ absent D (insert a K), edgeCost k D a i := by
  have hc := (mem_powersetCard.mp (hd hK)).2
  have hs : tinyRows D K ⊆ Kᶜ := filter_subset _ _
  have ht := card_le_card hs
  rw [card_compl,hn,hc,show 2*k-k=k by omega] at ht
  have ht' : ((tinyRows D K).card:ℚ) ≤ k := by exact_mod_cast ht
  have hl := (sum_le_sum_of_subset_of_nonneg (f := fun a => ∑ i ∈ K, loss k D a i) hs
    (fun _ _ _ => sum_nonneg fun _ _ => loss_nonneg _ _ _ _)).trans (loss_total hk hn hc D)
  have he := sum_le_sum (s := tinyRows D K) (fun _ ha => primary_row hd hK ha)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  linarith only [he,hl,ht']

private theorem mirror_row (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k) (hK : K ∈ D) {i : α} (hi : i ∈ K) :
    999/1000 * ((mirrorRow D K i).card:ℚ) - 10^9 - (∑ a ∈ Kᶜ, loss k D a i) ≤
      (if ¬ shadowCount D (insert i Kᶜ) ≤ 10^9 then
        ∑ a ∈ present D (insert i Kᶜ), edgeCost k D a i else 0) := by
  have hs := mirrorRow_sub D K i
  split
  · have hl := sum_le_sum_of_subset_of_nonneg (f := fun a => loss k D a i)
      (show mirrorRow D K i ⊆ Kᶜ from (filter_subset _ _).trans (filter_subset _ _))
      (fun a _ _ => loss_nonneg _ _ _ _)
    have he := sum_le_sum (s := mirrorRow D K i) (fun a _ => edge_margin k D a i)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at he
    have hu := sum_le_sum_of_subset_of_nonneg (f := fun a => edgeCost k D a i)
      hs (fun a _ _ => sq_nonneg _)
    linarith only [he,hl,hu]
  · rename_i h
    have hc := (mem_powersetCard.mp (hd hK)).2
    have hy : (insert i Kᶜ).card = k+1 := by
      rw [card_insert_of_notMem (show i ∉ Kᶜ from fun h' => mem_compl.mp h' hi),
        card_compl,hn,hc]; omega
    have hu : ((mirrorRow D K i).card:ℚ) ≤ (present D (insert i Kᶜ)).card := by
      exact_mod_cast card_le_card hs
    rw [present_card hd hy] at hu
    linarith only [hu, not_not.mp h, show 0 ≤ ∑ a ∈ Kᶜ, loss k D a i from
      sum_nonneg fun a _ => loss_nonneg _ _ _ _]

private theorem mirror_cost (hk : 1 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k) (hK : K ∈ D) :
    999/1000 * (mirrorCount D K : ℚ) - (10^9+2000)*k ≤
      ∑ i ∈ K with ¬ shadowCount D (insert i Kᶜ) ≤ 10^9,
        ∑ a ∈ present D (insert i Kᶜ), edgeCost k D a i := by
  have hc := (mem_powersetCard.mp (hd hK)).2
  have he := sum_le_sum (s := K) (fun _ hi => mirror_row hn hd hK hi)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum, ← mirrorCount_eq,sum_const,nsmul_eq_mul,hc,
    sum_comm (s := K)] at he
  rw [sum_filter]
  linarith only [he,loss_total hk hn hc D]

/-- Simultaneous primary/mirror estimate, with an arbitrary domain of summation. -/
theorem marks_bound (hk : 1 ≤ k) (hn : Fintype.card α = 2*k) (hd : D ⊆ layer α k)
    (hi : Intersecting D) (hs : S ⊆ D) :
    (∑ K ∈ S, (999/1000 * marks k D K - (2*10^9+4000)*k)) ≤ V k D := by
  let P := fun Y => shadowCount D Y ≤ 10^9
  have hp := primary_transfer hn hd hs P
  have hm := mirror_transfer hn hd hi hs (fun Y => ¬ P Y)
  have he := add_le_add hp hm
  rw [sum_filter_add_sum_filter_not, ← sum_add_distrib] at he
  refine le_trans (sum_le_sum ?_) he
  intro K hK
  unfold marks
  have h₁ := primary_cost hk hn hd (hs hK)
  have h₂ := mirror_cost hk hn hd (hs hK)
  unfold tinyRows at h₁
  unfold P tinyRows
  linarith only [h₁,h₂]

theorem marks_large_q (hk : 1 ≤ k) (hn : Fintype.card α = 2*k) (hd : D ⊆ layer α k)
    (hi : Intersecting D) :
    (∑ K ∈ D with k ≤ 10000*q k D K, (999/1000 * marks k D K - (2*10^9+4000)*k)) ≤
      V k D :=
  marks_bound hk hn hd hi (filter_subset _ _)


/-! ### Discharging the numerical hypotheses for the low-face estimate -/

/-- Each low under Y is determined by the two elements it omits, and both
are present deletion labels by upward closure. -/
theorem low_pairs (hk : 1 ≤ k)
    (hup : ∀ R ∈ level F (k-1), ∀ A ∈ layer α k, R ⊆ A → A ∈ D)
    (hy : Y.card = k+1) :
    ((level F (k-1)).filter (· ⊆ Y)).card ≤ (present D Y).card.choose 2 := by
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (fun R => Y \ R) ?_ ?_
  · intro R hr
    obtain ⟨hl,hs⟩ := mem_filter.mp hr
    have hc : R.card = k-1 := (mem_filter.mp hl).2
    refine mem_powersetCard.mpr ⟨?_,by rw [card_sdiff_of_subset hs,hy,hc]; omega⟩
    intro x hx
    obtain ⟨hu,hh⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨hu,hup R hl (Y.erase x) (mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_erase_of_mem hu,hy]; omega⟩) (subset_erase.mpr ⟨hs,hh⟩)⟩
  · intro A hA B hB he
    have ha : A ⊆ Y := (mem_filter.mp hA).2
    have hb : B ⊆ Y := (mem_filter.mp hB).2
    change Y \ A = Y \ B at he
    rw [← Finset.sdiff_sdiff_eq_self ha,← Finset.sdiff_sdiff_eq_self hb,he]

theorem face_budget (hk : 1 ≤ k) (hd : D ⊆ layer α k) (ht : Temperate F)
    (hy : Y ∈ level F (k+1)) (hdown : ∀ A ∈ D, A ⊆ Y → A ∈ F) :
    shadowCount D Y + shadowCount (level F (k-1)) Y ≤ (k:ℚ)+1 := by
  obtain ⟨hf,hy'⟩ := mem_filter.mp hy
  change Y.card = k+1 at hy'
  let X := D.filter (· ⊆ Y)
  let Z := (level F (k-1)).filter (· ⊆ Y)
  have hx (A : Finset α) (hA : A ∈ X) : A.card = k :=
    (mem_powersetCard.mp (hd (mem_filter.mp hA).1)).2
  have hz (A : Finset α) (hA : A ∈ Z) : A.card = k-1 :=
    (mem_filter.mp (mem_filter.mp hA).1).2
  have hdis : Disjoint X Z := disjoint_left.mpr fun A h₁ h₂ =>
    (by have := hx A h₁; have := hz A h₂; omega)
  have he : Y ∉ X ∪ Z := by
    intro h
    rcases mem_union.mp h with h | h
    · have := hx Y h; omega
    · have := hz Y h; omega
  have hs : insert Y (X ∪ Z) ⊆ F.filter (· ⊆ Y) := by
    intro A hA
    rcases mem_insert.mp hA with rfl | ha
    · exact mem_filter.mpr ⟨hf, Subset.refl _⟩
    rcases mem_union.mp ha with hx' | hz'
    · obtain ⟨hh,hu⟩ := mem_filter.mp hx'
      exact mem_filter.mpr ⟨hdown A hh hu,hu⟩
    · obtain ⟨hh,hu⟩ := mem_filter.mp hz'
      exact mem_filter.mpr ⟨(mem_filter.mp hh).1,hu⟩
  have h := (card_le_card hs).trans (ht Y hf)
  rw [card_insert_of_notMem he,card_union_of_disjoint hdis] at h
  change (X.card:ℚ) + Z.card ≤ (k:ℚ)+1
  exact_mod_cast (show X.card + Z.card ≤ k+1 by omega)

/-- (B), using only the two closure properties of the virtual middle layer. -/
theorem many_low_of_closure (hk : 10^18 ≤ k) (hn : Fintype.card α = 2*k)
    (hd : D ⊆ layer α k) (ht : Temperate F)
    (hup : ∀ R ∈ level F (k-1), ∀ A ∈ layer α k, R ⊆ A → A ∈ D)
    (hdown : ∀ Y ∈ level F (k+1), ∀ A ∈ D, A ⊆ Y → A ∈ F) :
    1000 * L₂ F k ≤ V k D := by
  apply many_low_bound hk hn hd
  intro Y hy
  obtain ⟨hf,hl⟩ := mem_filter.mp hy
  have hc : Y.card = k+1 := (mem_filter.mp hf).2
  have hp := low_pairs (by omega) hup hc
  have h₁ : 2 ≤ ((level F (k-1)).filter (· ⊆ Y)).card := by
    unfold shadowCount at hl
    exact_mod_cast hl
  refine ⟨?_,face_budget (by omega) hd ht hf (hdown Y hf),?_⟩
  · rw [← present_card hd hc]
    have h : 3 ≤ (present D Y).card := by
      by_contra! h
      have hh := Nat.choose_le_choose 2 (show (present D Y).card ≤ 2 by omega)
      have := h₁.trans (hp.trans hh)
      exact (by decide : ¬2 ≤ (2:ℕ).choose 2) this
    exact_mod_cast h
  · rw [← present_card hd hc]
    unfold shadowCount
    rw [Nat.choose_two_right] at hp
    have h : 2 * ((level F (k-1)).filter (· ⊆ Y)).card ≤ (present D Y).card ^ 2 := by
      rw [sq]
      exact le_trans (by omega) (Nat.mul_le_mul_left _ (Nat.sub_le (present D Y).card 1))
    exact_mod_cast h

end PetrTemperateIntersecting.Slice

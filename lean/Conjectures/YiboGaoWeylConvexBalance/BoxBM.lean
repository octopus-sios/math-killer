import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Compact Brunn–Minkowski by finite separation

Replace each compact source by the points of its bounding box that
cannot be strictly separated from some source point by a finite list
of coordinate cuts. Such outer approximations fit into arbitrary open
neighbourhoods by compactness.

Induct on the two lists. A cut on the first list is paired with an
equal-fraction cut of the other source (not necessarily on its list).
The bounding boxes tighten on both sides, so the two interpolations
land on opposite sides of the combined cut; their common boundary is
null. When both lists are empty the estimate is just weighted AM-GM
for boxes. Outer regularity and the tube lemma finish the proof.
-/

namespace YiboGaoWeylConvexBalance.Caps

open MeasureTheory Set

namespace BoxBM

variable {ι : Type}

/-- A coordinate hyperplane strictly separates two points. -/
def separates (c : ι × ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {z | (z.1 c.1 < c.2 ∧ c.2 < z.2 c.1) ∨ (z.2 c.1 < c.2 ∧ c.2 < z.1 c.1)}

lemma open_separates (c : ι × ℝ) : IsOpen (separates c) := by
  have f : Continuous (fun z : (ι → ℝ) × (ι → ℝ) => z.1 c.1) :=
    (continuous_apply _).comp continuous_fst
  have g : Continuous (fun z : (ι → ℝ) × (ι → ℝ) => z.2 c.1) :=
    (continuous_apply _).comp continuous_snd
  exact ((isOpen_lt f continuous_const).inter (isOpen_lt continuous_const g)).union
    ((isOpen_lt g continuous_const).inter (isOpen_lt continuous_const f))

/-- The tight axis-aligned box, described by validity of all coordinate bounds. -/
def hull (A : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {p | ∀ i t, ((∀ x ∈ A, x i ≤ t) → p i ≤ t) ∧ ((∀ x ∈ A, t ≤ x i) → t ≤ p i)}

lemma subset_hull (A : Set (ι → ℝ)) : A ⊆ hull A :=
  fun x hx _ _ => ⟨fun h => h x hx, fun h => h x hx⟩

lemma hull_mono {A A' : Set (ι → ℝ)} (h : A' ⊆ A) : hull A' ⊆ hull A :=
  fun _ hp i t => ⟨fun g => (hp i t).1 (fun x hx => g x (h hx)),
    fun g => (hp i t).2 (fun x hx => g x (h hx))⟩

lemma hull_eq {A : Set (ι → ℝ)} (ha : IsCompact A) (ne : A.Nonempty) :
    ∃ l r, l ≤ r ∧ hull A = Icc l r := by
  choose x hx hmin using fun i : ι =>
    ha.exists_isMinOn ne (continuous_apply i).continuousOn
  choose y hy hmax using fun i : ι =>
    ha.exists_isMaxOn ne (continuous_apply i).continuousOn
  refine ⟨fun i => x i i, fun i => y i i, fun i => hmin i (hy i), ?_⟩
  ext p
  constructor
  · intro hp
    exact ⟨fun i => (hp i _).2 (fun z hz => hmin i hz),
           fun i => (hp i _).1 (fun z hz => hmax i hz)⟩
  · intro hp i t
    exact ⟨fun h => le_trans (hp.2 i) (h _ (hy i)),
      fun h => le_trans (h _ (hx i)) (hp.1 i)⟩

/-- Within the tight box, retain points which some witness in the set cannot
be separated from by any test on the list. -/
def cloud (L : List (ι × ℝ)) (A : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {p | p ∈ hull A ∧ ∃ x ∈ A, ∀ c ∈ L, (x,p) ∉ separates c}

lemma cloud_mono {A A' : Set (ι → ℝ)} {L : List (ι × ℝ)} (h : A' ⊆ A) :
    cloud L A' ⊆ cloud L A := by
  rintro p ⟨hp,x,hx,g⟩
  exact ⟨hull_mono h hp,x,h hx,g⟩

lemma cloud_nil {A : Set (ι → ℝ)} (ne : A.Nonempty) : cloud [] A = hull A := by
  obtain ⟨x,hx⟩ := ne
  exact Subset.antisymm (fun _ hp => hp.1) (fun _ hp => ⟨hp,x,hx,by simp⟩)

/-- Finitely many tests suffice to fit inside any prescribed open neighbourhood. -/
lemma fit {A U : Set (ι → ℝ)} (ha : IsCompact A) (ne : A.Nonempty)
    (ho : IsOpen U) (hu : A ⊆ U) : ∃ L, cloud L A ⊆ U := by
  classical
  obtain ⟨l,r,_,e⟩ := hull_eq ha ne
  have hc : IsCompact (A ×ˢ (hull A ∩ Uᶜ)) := by
    rw [e]
    exact ha.prod (isCompact_Icc.inter_right ho.isClosed_compl)
  have cov : A ×ˢ (hull A ∩ Uᶜ) ⊆ ⋃ c : ι × ℝ, separates c := by
    rintro ⟨x,p⟩ ⟨hx,_,hp⟩
    have hne : ¬ ∀ i, x i = p i := fun h => hp (funext h ▸ hu hx)
    push Not at hne
    obtain ⟨i,hi⟩ := hne
    rcases lt_or_gt_of_ne hi with hi|hi
    · obtain ⟨t,h1,h2⟩ := exists_between hi
      exact mem_iUnion.mpr ⟨(i,t), Or.inl ⟨h1,h2⟩⟩
    · obtain ⟨t,h1,h2⟩ := exists_between hi
      exact mem_iUnion.mpr ⟨(i,t), Or.inr ⟨h1,h2⟩⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover separates open_separates cov
  refine ⟨s.toList, ?_⟩
  rintro p ⟨hp,x,hx,h⟩
  by_contra hn
  obtain ⟨c,hc',g⟩ := mem_iUnion₂.mp (hs (show (x,p) ∈ _ from ⟨hx,hp,hn⟩))
  exact h c (Finset.mem_toList.mpr hc') g

/-- The two closed half-spaces of a coordinate cut overlap on a null set. -/
def lower (i : ι) (t : ℝ) (A : Set (ι → ℝ)) := A ∩ {x | x i ≤ t}
def upper (i : ι) (t : ℝ) (A : Set (ι → ℝ)) := A ∩ {x | t ≤ x i}

lemma lower_compact {A : Set (ι → ℝ)} (ha : IsCompact A) (i : ι) (t : ℝ) :
    IsCompact (lower i t A) :=
  ha.inter_right (isClosed_le (continuous_apply i) continuous_const)

lemma upper_compact {A : Set (ι → ℝ)} (ha : IsCompact A) (i : ι) (t : ℝ) :
    IsCompact (upper i t A) :=
  ha.inter_right (isClosed_le continuous_const (continuous_apply i))

lemma cloud_lower {i : ι} {t : ℝ} {A : Set (ι → ℝ)} {L : List (ι × ℝ)} {p : ι → ℝ}
    (hp : p ∈ cloud L (lower i t A)) : p ∈ cloud ((i,t)::L) A ∧ p i ≤ t := by
  have ple : p i ≤ t := (hp.1 i t).1 fun _ hx => hx.2
  obtain ⟨hb,x,hx,h⟩ := hp
  refine ⟨⟨hull_mono inter_subset_left hb,x,hx.1,?_⟩,ple⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact fun g => Or.elim g (fun z => ple.not_gt z.2)
      (fun z => (show x i ≤ t from hx.2).not_gt z.2)
  · exact h c hc

lemma cloud_upper {i : ι} {t : ℝ} {A : Set (ι → ℝ)} {L : List (ι × ℝ)} {p : ι → ℝ}
    (hp : p ∈ cloud L (upper i t A)) : p ∈ cloud ((i,t)::L) A ∧ t ≤ p i := by
  have ple : t ≤ p i := (hp.1 i t).2 fun _ hx => hx.2
  obtain ⟨hb,x,hx,h⟩ := hp
  refine ⟨⟨hull_mono inter_subset_left hb,x,hx.1,?_⟩,ple⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact fun g => Or.elim g (fun z => (show t ≤ x i from hx.2).not_gt z.1)
      (fun z => ple.not_gt z.1)
  · exact h c hc

open Filter Topology

variable [Fintype ι]

lemma cut_add {A : Set (ι → ℝ)} (ha : MeasurableSet A) (hf : volume A ≠ ⊤)
    (i : ι) (t : ℝ) :
    volume.real (lower i t A) + volume.real (upper i t A) = volume.real A := by
  have eq : lower i t A ∪ upper i t A = A := by
    ext x
    exact ⟨fun h => h.elim And.left And.left,
      fun hx => (le_total (x i) t).imp (fun l => ⟨hx,l⟩) (fun l => ⟨hx,l⟩)⟩
  have dis : AEDisjoint volume (lower i t A) (upper i t A) := by
    refine measure_mono_null ?_ (Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i t)
    exact fun _ hx => le_antisymm hx.1.2 hx.2.2
  have hm : MeasurableSet (upper i t A) :=
    ha.inter (isClosed_le continuous_const (continuous_apply i)).measurableSet
  rw [← measureReal_union₀ hm.nullMeasurableSet dis
    (measure_ne_top_of_subset inter_subset_left hf) (measure_ne_top_of_subset inter_subset_left hf), eq]

lemma cont_cut {A : Set (ι → ℝ)} (ha : IsCompact A) (i : ι) :
    Continuous (fun t => volume.real (lower i t A)) := by
  let f (t : ℝ) := (lower i t A).indicator (fun _ => (1:ℝ))
  have hm (t : ℝ) : MeasurableSet (lower i t A) := (lower_compact ha i t).measurableSet
  have e (t : ℝ) : volume.real (lower i t A) = ∫ x, f t x := by
    exact (integral_indicator_one (μ := volume) (hm t)).symm
  simp_rw [e]
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun s => ∫ x, f s x) (𝓝 t) (𝓝 (∫ x, f t x))
  apply tendsto_integral_filter_of_dominated_convergence (A.indicator (fun _ => (1:ℝ)))
  · exact Eventually.of_forall fun s => (measurable_const.indicator (hm s)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
    by_cases h : x ∈ lower i s A
    · rw [show f s x = 1 from indicator_of_mem h (fun _ => (1:ℝ)),indicator_of_mem (show x ∈ A from h.1)]
      simp
    · simp only [f,indicator_of_notMem h,norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) x
  · exact (integrable_indicator_iff ha.measurableSet).mpr
      (integrableOn_const (C := (1:ℝ)) ha.measure_lt_top.ne)
  · filter_upwards [Measure.ae_eval_ne (fun _ : ι => (volume : Measure ℝ)) i t] with x hx
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hx with h|h
    · filter_upwards [Ioi_mem_nhds h] with s hs
      by_cases ha' : x ∈ A
      · exact (indicator_of_mem (show x ∈ lower i t A from ⟨ha',h.le⟩) (fun _ => (1:ℝ))).trans
          (indicator_of_mem (show x ∈ lower i s A from ⟨ha',(show x i < s from hs).le⟩)
            (fun _ => (1:ℝ))).symm
      · simp [f,lower,ha']
    · filter_upwards [Iio_mem_nhds h] with s hs
      simp [f,lower, h.not_ge, (show s < x i from hs).not_ge]

lemma match_cut {A : Set (ι → ℝ)} (ha : IsCompact A) (i : ι) {x : ℝ} (hn : 0 ≤ x)
    (hx : x ≤ volume.real A) : ∃ t, volume.real (lower i t A) = x := by
  obtain ⟨l,hl⟩ := (ha.image (continuous_apply i)).bddBelow
  obtain ⟨r,hr⟩ := (ha.image (continuous_apply i)).bddAbove
  have h1 : lower i (l-1) A = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    have low : l ≤ y i := hl (mem_image_of_mem _ hy.1)
    exact (not_le_of_gt (lt_of_lt_of_le (sub_lt_self l zero_lt_one) low)) hy.2
  have h2 : lower i r A = A := inter_eq_self_of_subset_left fun y hy =>
    hr (mem_image_of_mem _ hy)
  refine intermediate_value_univ (l-1) r (cont_cut ha i) (show x ∈ _ from ?_)
  simpa [h1,h2] using And.intro hn hx

/- All of the interval between mixed endpoints consists of mixtures. -/
omit [Fintype ι] in
lemma mix_Icc {a b : ℝ} {l r m n : ι → ℝ} (hl : l ≤ r) (hm : m ≤ n)
    {C : Set (ι → ℝ)} (h : ∀ x ∈ Icc l r, ∀ y ∈ Icc m n, a • x + b • y ∈ C) :
    Icc (a • l + b • m) (a • r + b • n) ⊆ C := by
  intro z hz
  let f (i : ι) (t : ℝ) :=
    a * (l i + t * (r i - l i)) + b * (m i + t * (n i - m i))
  have g (i : ι) : ∃ t ∈ Icc (0:ℝ) 1, f i t = z i := by
    have hc : Continuous (f i) := by unfold f; fun_prop
    refine intermediate_value_Icc zero_le_one hc.continuousOn (show z i ∈ _ from ?_)
    simpa [f,add_sub_cancel] using (show z i ∈ Icc (a * l i + b * m i) (a * r i + b * n i)
      from ⟨hz.1 i,hz.2 i⟩)
  choose t ht he using g
  have inside {p q : ι → ℝ} (hp : p ≤ q) :
      (fun i => p i + t i * (q i - p i)) ∈ Icc p q := by
    constructor
    · exact fun i => le_add_of_nonneg_right (mul_nonneg (ht i).1 (sub_nonneg.mpr (hp i)))
    · intro i
      have := mul_le_mul_of_nonneg_right (ht i).2 (sub_nonneg.mpr (hp i))
      change p i + t i * (q i - p i) ≤ q i
      linarith
  have hh := h _ (inside hl) _ (inside hm)
  exact (show (fun i => f i (t i)) = z from funext he) ▸
    (show (fun i => f i (t i)) ∈ C from hh)

/-- AM-GM with weights proportional to the contributions to the
mixed side length, multiplied over all coordinates. -/
lemma prod_bound {a b u v w : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b) (hu : 0 < u)
    (hv : 0 < v) (hs : 0 < a*u + b*v) (hw : 0 < w)
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (px : w * u ^ Fintype.card ι ≤ ∏ i, x i)
    (py : w * v ^ Fintype.card ι ≤ ∏ i, y i) :
    w * (a*u + b*v) ^ Fintype.card ι ≤ ∏ i, (a*x i + b*y i) := by
  let s := a*u + b*v
  let α := a*u / s
  let β := b*v / s
  have sp : 0 < s := hs
  have ap : 0 ≤ α := div_nonneg (mul_nonneg an hu.le) sp.le
  have bp : 0 ≤ β := div_nonneg (mul_nonneg bn hv.le) sp.le
  have e : α + β = 1 := by unfold α β s; rw [← add_div, div_self hs.ne']
  have ax : w ≤ ∏ i, (x i / u) := by
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ]
    exact (le_div_iff₀ (pow_pos hu _)).mpr px
  have ay : w ≤ ∏ i, (y i / v) := by
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ]
    exact (le_div_iff₀ (pow_pos hv _)).mpr py
  have xn (i) := div_nonneg (hx i) hu.le
  have yn (i) := div_nonneg (hy i) hv.le
  have point (i) : (x i / u) ^ α * (y i / v) ^ β ≤ (a*x i + b*y i) / s := by
    apply (Real.geom_mean_le_arith_mean2_weighted ap bp (xn i) (yn i) e).trans
    unfold α β
    apply le_of_eq
    field_simp
  have out : w ≤ ∏ i, ((a*x i + b*y i) / s) := by
    calc
      w = w ^ α * w ^ β := by rw [← Real.rpow_add hw, e, Real.rpow_one]
      _ ≤ (∏ i, x i / u) ^ α * (∏ i, y i / v) ^ β :=
        mul_le_mul (Real.rpow_le_rpow hw.le ax ap) (Real.rpow_le_rpow hw.le ay bp)
          (Real.rpow_nonneg hw.le _) (Real.rpow_nonneg (hw.le.trans ax) _)
      _ = ∏ i, ((x i / u) ^ α * (y i / v) ^ β) := by
        rw [Finset.prod_mul_distrib,Real.finsetProd_rpow _ _ (fun i _ => xn i),
          Real.finsetProd_rpow _ _ (fun i _ => yn i)]
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ =>
        mul_nonneg (Real.rpow_nonneg (xn i) α) (Real.rpow_nonneg (yn i) β))
        (fun i _ => point i)
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ] at out
  exact (le_div_iff₀ (pow_pos sp _)).mp out

/-- An interpolation estimate at all common volume scales. Holding `u` and
`v` fixed makes the desired lower bound linear in `w`. Thus the estimates
for both halves add up, including when one piece is null. -/
def Bound (a b u v : ℝ) (L R : List (ι × ℝ)) : Prop :=
  ∀ {A B C : Set (ι → ℝ)} {w : ℝ},
    IsCompact A → IsCompact B → MeasurableSet C → volume C ≠ ⊤ →
    volume.real A = w * u ^ Fintype.card ι →
    volume.real B = w * v ^ Fintype.card ι →
    (∀ x ∈ cloud L A, ∀ y ∈ cloud R B, a • x + b • y ∈ C) →
    w * (a*u + b*v) ^ Fintype.card ι ≤ volume.real C

lemma flip {a b u v : ℝ} {L R : List (ι × ℝ)} (h : Bound a b u v L R) :
    Bound b a v u R L := by
  intro A B C w ha hb hc hf ea eb g
  rw [add_comm (b*v)]
  exact h hb ha hc hf eb ea (fun y hy x hx => add_comm (b • x) (a • y) ▸ g x hx y hy)

lemma initial {a b u v : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b) (hu : 0 < u)
    (hv : 0 < v) (hs : 0 < a*u + b*v) : Bound (ι := ι) a b u v [] [] := by
  intro A B C w ha hb hc hf ea eb g
  by_cases hw : 0 < w
  swap
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hw)
      (pow_nonneg hs.le _)).trans measureReal_nonneg
  have pa : 0 < volume.real A := ea.symm ▸ mul_pos hw (pow_pos hu _)
  have pb : 0 < volume.real B := eb.symm ▸ mul_pos hw (pow_pos hv _)
  have nA : A.Nonempty := nonempty_of_measure_ne_zero (μ := volume)
    (fun z => pa.ne' (by simp [measureReal_def,z]))
  have nB : B.Nonempty := nonempty_of_measure_ne_zero (μ := volume)
    (fun z => pb.ne' (by simp [measureReal_def,z]))
  obtain ⟨l,r,hl,el⟩ := hull_eq ha nA
  obtain ⟨m,n,hm,em⟩ := hull_eq hb nB
  have sl : A ⊆ Icc l r := el ▸ subset_hull A
  have sm : B ⊆ Icc m n := em ▸ subset_hull B
  rw [cloud_nil nA,cloud_nil nB,el,em] at g
  apply le_trans _ (measureReal_mono (mix_Icc hl hm g) hf)
  have le : a • l + b • m ≤ a • r + b • n := fun i =>
    add_le_add (mul_le_mul_of_nonneg_left (hl i) an) (mul_le_mul_of_nonneg_left (hm i) bn)
  have px := measureReal_mono (μ := volume) sl isCompact_Icc.measure_lt_top.ne
  have py := measureReal_mono (μ := volume) sm isCompact_Icc.measure_lt_top.ne
  rw [ea, measureReal_def, Real.volume_Icc_pi_toReal hl] at px
  rw [eb, measureReal_def, Real.volume_Icc_pi_toReal hm] at py
  rw [measureReal_def, Real.volume_Icc_pi_toReal le]
  apply (prod_bound an bn hu hv hs hw (fun i => r i - l i) (fun i => n i - m i)
    (fun i => sub_nonneg.mpr (hl i)) (fun i => sub_nonneg.mpr (hm i)) px py).trans
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Match a cut on A by a parallel cut on B with the same volume fraction.
Below the combined threshold the two shortened test lists suffice, and
likewise above it. -/
lemma step {a b u v : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b) (hu : 0 < u)
    (hv : 0 < v) {L R : List (ι × ℝ)} (h : Bound a b u v L R) (i : ι) (t : ℝ) :
    Bound a b u v ((i,t)::L) R := by
  intro A B C w ha hb hc hf ea eb g
  let d := Fintype.card ι
  let p := volume.real (lower i t A) / u^d
  let q := volume.real (upper i t A) / u^d
  have up : 0 < u^d := pow_pos hu _
  have ep : volume.real (lower i t A) = p * u^d := (div_mul_cancel₀ _ up.ne').symm
  have eq : volume.real (upper i t A) = q * u^d := (div_mul_cancel₀ _ up.ne').symm
  have pq : p + q = w := by
    apply mul_right_cancel₀ up.ne'
    rw [add_mul,← ep,← eq,cut_add ha.measurableSet ha.measure_lt_top.ne]
    exact ea
  have vp : 0 ≤ v^d := pow_nonneg hv.le _
  have pp : 0 ≤ p := div_nonneg measureReal_nonneg up.le
  have qp : 0 ≤ q := div_nonneg measureReal_nonneg up.le
  have l : p*v^d ≤ volume.real B := by
    rw [eb,← pq,add_mul]
    exact le_add_of_nonneg_right (mul_nonneg qp vp)
  obtain ⟨s,es⟩ := match_cut hb i (mul_nonneg pp vp) l
  have es' : volume.real (upper i s B) = q * v^d := by
    have e := cut_add hb.measurableSet hb.measure_lt_top.ne i s
    rw [eb,← pq,add_mul,es] at e
    exact add_left_cancel e
  let z := a*t + b*s
  have bot : p * (a*u + b*v)^d ≤ volume.real (lower i z C) := by
    refine h (lower_compact ha i t) (lower_compact hb i s)
      (hc.inter (isClosed_le (continuous_apply i) continuous_const).measurableSet)
      (measure_ne_top_of_subset inter_subset_left hf) ep es ?_
    intro x hx y hy
    have xx := cloud_lower hx
    have yy : y i ≤ s := (hy.1 i s).1 fun _ h' => h'.2
    exact ⟨g x xx.1 y (cloud_mono inter_subset_left hy),
      add_le_add (mul_le_mul_of_nonneg_left xx.2 an) (mul_le_mul_of_nonneg_left yy bn)⟩
  have top : q * (a*u + b*v)^d ≤ volume.real (upper i z C) := by
    refine h (upper_compact ha i t) (upper_compact hb i s)
      (hc.inter (isClosed_le continuous_const (continuous_apply i)).measurableSet)
      (measure_ne_top_of_subset inter_subset_left hf) eq es' ?_
    intro x hx y hy
    have xx := cloud_upper hx
    have yy : s ≤ y i := (hy.1 i s).2 fun _ h' => h'.2
    exact ⟨g x xx.1 y (cloud_mono inter_subset_left hy),
      add_le_add (mul_le_mul_of_nonneg_left xx.2 an) (mul_le_mul_of_nonneg_left yy bn)⟩
  rw [← pq,add_mul,← cut_add hc hf i z]
  exact add_le_add bot top

lemma all_tests {a b u v : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b) (hu : 0 < u)
    (hv : 0 < v) (hs : 0 < a*u + b*v) (L R : List (ι × ℝ)) :
    Bound a b u v L R := by
  induction L with
  | cons c L ih => exact step an bn hu hv ih c.1 c.2
  | nil =>
    apply flip
    induction R with
    | nil => exact flip (initial an bn hu hv hs)
    | cons c R ih => exact step bn an hv hu ih c.1 c.2

end BoxBM

/-- Brunn–Minkowski for the compact sets used in the cap law. The proof
in fact works without the convexity assumptions. -/
theorem boxBM {ι : Type} [Fintype ι] [Nonempty ι]
    {A B C : Set (ι → ℝ)} (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C)
    (pa : 0 < volume.real A) (pb : 0 < volume.real B)
    {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ua : u ^ Fintype.card ι = volume.real A)
    (vb : v ^ Fintype.card ι = volume.real B)
    (an : 0 ≤ a) (bn : 0 ≤ b) (ab : a + b = 1)
    (h : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    (a * u + b * v) ^ Fintype.card ι ≤ volume.real C := by
  have up : 0 < u := hu.lt_of_ne (by
    rintro rfl
    rw [zero_pow Fintype.card_pos.ne'] at ua
    exact pa.ne ua)
  have vp : 0 < v := hv.lt_of_ne (by
    rintro rfl
    rw [zero_pow Fintype.card_pos.ne'] at vb
    exact pb.ne vb)
  have sp : 0 < a*u + b*v := by
    rcases an.eq_or_lt with rfl|ap
    · simp at ab
      simpa [ab] using vp
    · exact add_pos_of_pos_of_nonneg (mul_pos ap up) (mul_nonneg bn hv)
  let d := (a*u + b*v) ^ Fintype.card ι
  by_contra! hlt
  have small : volume C < ENNReal.ofReal d :=
    (ENNReal.lt_ofReal_iff_toReal_lt hc.measure_lt_top.ne).mpr hlt
  obtain ⟨O,ho,op,small'⟩ := C.exists_isOpen_lt_of_lt _ small
  have fin : volume O ≠ ⊤ := (small'.trans_le le_top).ne
  have low : volume.real O < d := ENNReal.toReal_lt_of_lt_ofReal small'
  let f := fun z : (ι → ℝ) × (ι → ℝ) => a • z.1 + b • z.2
  have cont : Continuous f := by unfold f; fun_prop
  have incl : A ×ˢ B ⊆ f ⁻¹' O := fun z hz => ho (h _ hz.1 _ hz.2)
  obtain ⟨U,V,ou,ov,au,bv,sub⟩ := generalized_tube_lemma ha hb (op.preimage cont) incl
  have na : A.Nonempty := nonempty_of_measure_ne_zero (μ := volume)
    (fun z => pa.ne' (by simp [measureReal_def,z]))
  have nb : B.Nonempty := nonempty_of_measure_ne_zero (μ := volume)
    (fun z => pb.ne' (by simp [measureReal_def,z]))
  obtain ⟨L,hl⟩ := BoxBM.fit ha na ou au
  obtain ⟨R,hr⟩ := BoxBM.fit hb nb ov bv
  have high := BoxBM.all_tests an bn up vp sp L R (w := 1) ha hb op.measurableSet fin
    (by rw [one_mul,ua]) (by rw [one_mul,vb])
    (fun x hx y hy => sub (show (x,y) ∈ _ from ⟨hl hx,hr hy⟩))
  exact low.not_ge (by rwa [one_mul] at high)

end YiboGaoWeylConvexBalance.Caps

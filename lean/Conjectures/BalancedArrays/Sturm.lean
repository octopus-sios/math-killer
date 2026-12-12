import Conjectures.BalancedArrays.Locate

/-! Interlacing induction from a signed recurrence. -/
namespace BalancedArrays
noncomputable section
open Finset Polynomial
variable {p q : ℝ[X]} {u v : ℕ → ℝ} {i : ℕ} {t : ℝ}

def GapAt (u : ℕ → ℝ) (s i : ℕ) (t : ℝ) : Prop :=
  (∀ j < i, u j < t) ∧ (∀ j, i ≤ j → j < s → t < u j)

structure Ends (p : ℝ[X]) : Prop where
  start : 0 < p.coeff 0
  top : 0 < p.coeff p.natDegree

theorem Regular.ends (hp : Regular p) : Ends p := ⟨hp.pos 0 (Nat.zero_le _),hp.pos _ le_rfl⟩

theorem Ends.nz (hp : Ends p) : p ≠ 0 := by
  intro he
  have := hp.start
  simp [he] at this

theorem Ends.full (hp : Ends p) (hu : ∀ i < p.natDegree, 0 < u i)
    (hi : ∀ i j, i < j → j < p.natDegree → u i < u j)
    (hr : ∀ i < p.natDegree, p.eval (-u i) = 0) : Initial p p.natDegree u := by
  have H : Disk.Tail p p.natDegree 0 := by
    refine ⟨hp.top, ?_, ?_, le_rfl, fun _ => rfl⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl|hi'
      · exact hp.top.le
      rw [coeff_eq_zero_of_natDegree_lt hi']
    intro i hi
    rw [coeff_eq_zero_of_natDegree_lt (p:=p) (n:=i+1) (by omega),zero_mul]
  apply Disk.initial H hu hi hr
  norm_num

theorem Ends.far (hp : Ends p) (a : ℝ) :
    ∃ b, a < b ∧ 0 < (-1:ℝ)^p.natDegree * p.eval (-b) := by
  let s := p.natDegree
  let S := ∑ i ∈ range s, |p.coeff i|
  let b := max 1 (max a (S / p.coeff s)) + 1
  have hb : 1 < b := by unfold b; linarith [le_max_left (1:ℝ) (max a (S / p.coeff s))]
  have hh : max a (S / p.coeff s) < b := by
    unfold b; linarith [le_max_right (1:ℝ) (max a (S / p.coeff s))]
  have hb' : 0 < b := by linarith
  refine ⟨b, (le_max_left _ _).trans_lt hh, ?_⟩
  have hs : S < b * p.coeff s := (div_lt_iff₀ hp.top).mp ((le_max_right _ _).trans_lt hh)
  have he : |alt (w p b) s| * b ≤ S * b^s := by
    apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hb'.le)
    unfold S
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro i hi
    simp [w, abs_mul, abs_pow, abs_of_pos hb',mul_assoc, ←pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le (mem_range.mp hi)) (abs_nonneg _)
  rw [eval_alt]
  change 0 < (-1:ℝ)^s * alt (w p b) (s+1)
  have hu : -|alt (w p b) s| ≤ (-1:ℝ)^s * alt (w p b) s := by
    apply neg_le_of_abs_le
    simp [abs_mul,abs_pow]
  have hl : |alt (w p b) s| < w p b s := by
    apply lt_of_mul_lt_mul_right _ hb'.le
    unfold w at he ⊢
    linarith [mul_lt_mul_of_pos_right hs (show 0 < b^s by positivity)]
  have he' := alt_succ (w p b) s
  rw [pow_succ] at he'
  linarith

theorem Ends.sign (hp : Ends p) (hu : Initial p p.natDegree u) (hi : i ≤ p.natDegree)
    (ht : GapAt u p.natDegree i t) : 0 < (-1:ℝ)^i * p.eval (-t) := by
  have aux (k : ℕ) (hk : k ≤ p.natDegree) :
      ∃ (q : ℝ[X]) (c : ℝ), 0 < c ∧ q.natDegree+k = p.natDegree ∧
        q.leadingCoeff = p.leadingCoeff ∧
        (∀ j, k ≤ j → j < p.natDegree → q.eval (-u j) = 0) ∧
        (-1:ℝ)^(min k i) * p.eval (-t) = c * q.eval (-t) := by
    induction k with
    | zero => exact ⟨p,1,one_pos,rfl,rfl,fun _ _ => hu.root _,by simp⟩
    | succ k ih =>
      obtain ⟨q,c,hc,hdeg,hlc,hr,he⟩ := ih (by omega)
      obtain ⟨z,hz⟩ := dvd_iff_isRoot.mpr (show q.IsRoot (-u k) from hr k le_rfl hk)
      have hd : z.natDegree+(k+1) = p.natDegree := by
        have hne : q ≠ 0 := by intro h; rw [h,natDegree_zero] at hdeg; omega
        have hne' : z ≠ 0 := by intro h; simp [h] at hz; contradiction
        rw [hz,natDegree_mul (X_sub_C_ne_zero _) hne',natDegree_X_sub_C] at hdeg
        omega
      have hl : z.leadingCoeff = p.leadingCoeff := by
        simpa [hz,leadingCoeff_mul] using hlc
      have hroot (j) (hj : k+1 ≤ j) (hj' : j < p.natDegree) : z.eval (-u j) = 0 := by
        have hh := hr j (by omega) hj'
        rw [hz,eval_mul,eval_sub,eval_X,eval_C] at hh
        exact (mul_eq_zero.mp hh).resolve_left (by linarith [hu.inc k j hj hj'])
      rw [hz,eval_mul,eval_sub,eval_X,eval_C] at he
      by_cases hki : k < i
      · refine ⟨z,c*(t-u k),mul_pos hc (sub_pos.mpr (ht.1 k hki)),hd,hl,hroot,?_⟩
        rw [min_eq_left hki.le] at he
        rw [min_eq_left hki,pow_succ]
        linarith
      refine ⟨z,c*(u k-t),mul_pos hc (sub_pos.mpr (ht.2 k (by omega) hk)),hd,hl,hroot,?_⟩
      rw [min_eq_right (by omega : i ≤ k)] at he
      rw [min_eq_right (by omega : i ≤ k+1)]
      linarith
  obtain ⟨q,c,hc,hdeg,hl,_,he⟩ := aux p.natDegree le_rfl
  obtain ⟨a,ha⟩ := natDegree_eq_zero.mp (show q.natDegree = 0 by omega)
  subst q
  rw [leadingCoeff_C] at hl
  rw [min_eq_right hi,eval_C] at he
  rw [he,hl,← coeff_natDegree]
  exact mul_pos hc hp.top

def Faces (p q : ℝ[X]) (u : ℕ → ℝ) : Prop :=
  ∀ i < p.natDegree, 0 < (-1:ℝ)^(i+1) * q.eval (-u i)

theorem bracket (hu : Initial p p.natDegree u) (hq : Ends q)
    (hf : Faces p q u) (hd : q.natDegree ≤ p.natDegree+1) (hi : i ≤ p.natDegree) (hi' : i < q.natDegree) :
    ∃ t, 0 < t ∧ q.eval (-t) = 0 ∧ GapAt u p.natDegree i t := by
  obtain ⟨a,h₀,ha,h₁,h₂⟩ : ∃ a : ℝ, 0 ≤ a ∧ 0 < (-1:ℝ)^i * q.eval (-a) ∧
      (∀ j < i, u j ≤ a) ∧ (∀ j, i ≤ j → j < p.natDegree → a < u j) := by
    cases i with
    | zero =>
      exact ⟨0,le_rfl,by simpa [eval_zero, coeff_zero_eq_eval_zero] using hq.start,fun _ h => by omega,
        fun j _ hj => hu.pos j hj⟩
    | succ i =>
      refine ⟨u i,(hu.pos _ hi).le,hf _ hi,?_,fun j hj hj' => hu.inc i j hj hj'⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hj'
      · exact le_rfl
      exact (hu.inc _ _ hj' hi).le
  by_cases hip : i < p.natDegree
  · obtain ⟨t,hat,ht,he⟩ := root_between (h₂ i le_rfl hip).le ha (hf i hip)
    refine ⟨t,h₀.trans_lt hat,he,fun j hj => (h₁ j hj).trans_lt hat,?_⟩
    intro j hij hj
    rcases Nat.eq_or_lt_of_le hij with rfl|hij'
    · exact ht
    exact ht.trans (hu.inc _ _ hij' hj)
  -- An increasing degree uses the sign at infinity only in the final gap.
  by_cases hdeg : q.natDegree = i+1
  · obtain ⟨b,hab,hb⟩ := hq.far a
    rw [hdeg] at hb
    obtain ⟨t,hat,_,ht⟩ := root_between hab.le ha hb
    exact ⟨t,h₀.trans_lt hat,ht,fun j hj => (h₁ j hj).trans_lt hat,fun j hj hj' => by omega⟩
  omega

theorem next_roots (hp : Ends p) (hq : Ends q) (hu : Initial p p.natDegree u)
    (hdeg : q.natDegree ≤ p.natDegree+1) (hf : Faces p q u) :
    ∃ v, Initial q q.natDegree v ∧
      (∀ i < q.natDegree, 0 < (-1:ℝ)^i * p.eval (-v i)) ∧
      (∀ i < q.natDegree, GapAt u p.natDegree i (v i)) := by
  have he (i) (hi : i < q.natDegree) := bracket hu hq hf hdeg (show i ≤ p.natDegree by omega) hi
  choose! v hv using he
  have hgap (i) (hi : i < q.natDegree) := (hv i hi).2.2
  refine ⟨v,hq.full (fun i hi => (hv i hi).1) ?_ (fun i hi => (hv i hi).2.1),
    fun i hi => hp.sign hu (by omega) (hgap i hi), hgap⟩
  intro i j hij hj
  exact ((hgap i (by omega)).2 i le_rfl (by omega)).trans ((hgap j hj).1 i hij)

end
end BalancedArrays

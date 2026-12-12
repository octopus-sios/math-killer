import Conjectures.Schrijver.Double
import Conjectures.Schrijver.Regular
import Conjectures.Schrijver.Six

/-! The matching-cut reduction. The endpoint maps f and g index exactly
the crossing edges and are separately injective. -/
namespace SchrijverEulerianOrientations.Cut
open Finset
noncomputable section
open scoped Classical
attribute [local instance] copyOrder
variable {V I : Type*} [LinearOrder V] [Fintype I] {G : Graph V}
  {s t : Finset V} {f g : I → V}

theorem rhs_copy (h : Bridge G s t f g) : (double G f).rhs (two s) =
    (∏ i ∈ s, c (G.deg (s ∪ t) i)) ^ 2 := by
  have he (b) : (∏ i ∈ layer s b, c ((double G f).deg (two s) i)) =
      ∏ i ∈ s, c (G.deg (s ∪ t) i) := by
    rw [layer,prod_map]
    exact prod_congr rfl fun i hi => congrArg c (degree h hi b)
  rw [Graph.rhs,two,prod_union (layers s),← show two s = layer s false ∪ layer s true from rfl,he,he,sq]

theorem orig_cluster (h : Bridge G s t f g) (hc : (double G f).Clusters (two s)) :
    G.Clusters s := by
  intro i hi j hj k hk hij hjk hn
  have he := hc (false,i) (in_two.mpr hi) (false,j) (in_two.mpr hj) (false,k)
    (in_two.mpr hk) (.inl ⟨rfl,hij⟩) (.inl ⟨rfl,hjk⟩) (by simp [hn])
  simpa [double] using he

theorem uncross (h : Bridge G s t f g) (hd : ∀ i ∈ s, G.deg (s ∪ t) i = 10)
    (hc : (double G f).Clusters (two s)) : G.Separate s t := by
  refine ⟨h.dis,?_⟩
  intro i hi j hj ha
  obtain ⟨k,he,hj'⟩ := (h.cross i hi j hj).mp ha
  let J := double G f
  have hdeg := (degree h hi false).trans (hd i hi)
  have he' : J.N (two s) (false,i) ⊆ {(true,i)} := by
    rintro ⟨a,x⟩ hx
    obtain ⟨hx',hg⟩ := J.mem_N.mp hx
    have hh : J.adj (true,i) (false,i) := .inr ⟨by simp,k,he,he⟩
    cases a
    · have hne : (true,i) ≠ (false,x) := by simp
      have hh' := hc _ (in_two.mpr hi) _ (in_two.mpr hi) _ hx' hh hg hne
      simp [J,double] at hh' hg
      obtain ⟨u,hu,hu'⟩ := hh'
      exact (G.irr _ (show G.adj i i by rwa [← hu',hu] at hg)).elim
    · simp [J,double] at hg
      obtain ⟨u,hu,hu'⟩ := hg
      simp [← hu',hu]
  have hb : (J.N (two s) (false,i)).card ≤ 1 := (card_le_card he').trans (by simp)
  exact (by omega : ¬ (10:ℕ) ≤ 1) (hdeg ▸ hb)

variable [Fintype V]

theorem cluster_count (h : ∀ i ∈ s, EvenTo 10 (G.deg s i)) (hc : G.Clusters s) :
    (G.count s:ℝ) = G.rhs s := by
  have hs : G.Sharp s := by
    apply Graph.sharp_restricted (le_refl 10) h G.Clusters hc
    · intro b u _ hu x hx y hy z hz
      exact hu x (mem_union_right _ hx) y (mem_union_right _ hy) z (mem_union_right _ hz)
    intro u hu _ hn hb
    obtain ⟨i,hi,hm⟩ := u.exists_max_image (G.deg u) hn
    exact (hb i hi hm (Graph.cluster_block hu hi)).elim
  exact hs.2.mpr hc

theorem cauchy (h : Bridge G s t f g) (hd : ∀ v ∈ s ∪ t, EvenTo 10 (G.deg (s ∪ t) v)) :
    (G.count (s ∪ t):ℝ)^2 ≤ ((double G f).count (two s):ℝ) * (double G g).count (two t) := by
  have hv : ∀ i ∈ t, EvenTo 10 (G.deg (t ∪ s) i) := by
    rw [union_comm]; exact fun i hi => hd _ (mem_union_right _ hi)
  rw [glue h hd,square h (fun i hi => hd i (mem_union_left _ hi)),square h.rev hv,
    union_comm t s]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- Only the sharp bound on the lower-degree double remains to be supplied. -/
theorem reduction (h : Bridge G s t f g) (hi : ∀ i ∈ s, G.deg (s ∪ t) i = 10)
    (ht : ∀ i ∈ t, EvenTo 8 (G.deg (s ∪ t) i))
    (low : (double G g).Sharp (two t)) : G.Sharp (s ∪ t) := by
  have hd : ∀ v ∈ s ∪ t, EvenTo 10 (G.deg (s ∪ t) v) := by
    intro i hv
    rcases mem_union.mp hv with hs|hs
    · rw [hi _ hs]; decide
    exact ⟨(ht _ hs).1,(ht _ hs).2.trans (by decide)⟩
  have up : (double G f).Sharp (two s) := by
    apply regular (d := 10) (.inr rfl)
    rintro ⟨b,i⟩ hv
    exact (degree h (in_two.mp hv) b).trans (hi _ (in_two.mp hv))
  have hr : G.rhs (s ∪ t)^2 = (double G f).rhs (two s) * (double G g).rhs (two t) := by
    rw [rhs_copy h,rhs_copy h.rev,union_comm t s,Graph.rhs,prod_union h.dis,mul_pow]
  have hp : 0 < G.rhs (s ∪ t) := prod_pos fun i hv => c_pos (hd i hv)
  have hm := mul_le_mul up.1 low.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans up.1)
  have hx := cauchy h hd
  refine ⟨le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hp.le (by rw [hr]; exact hx.trans hm),
    ?_,cluster_count hd⟩
  intro he
  rw [he,hr] at hx
  have hq := sq_pos_of_pos hp
  rw [hr] at hq
  have hu : 0 < (double G f).rhs (two s) :=
    pos_of_mul_pos_left hq ((Nat.cast_nonneg _).trans low.1)
  have hl : 0 < (double G g).rhs (two t) :=
    pos_of_mul_pos_right hq hu.le
  have hc := up.2.mp (le_antisymm up.1 (le_of_mul_le_mul_right
    (hx.trans (mul_le_mul_of_nonneg_left low.1 (Nat.cast_nonneg _))) hl))
  have hc' := low.2.mp (le_antisymm low.1 (le_of_mul_le_mul_left
    (hx.trans (mul_le_mul_of_nonneg_right up.1 (Nat.cast_nonneg _))) hu))
  have hh := uncross h hi hc
  intro x hx y hy z hz hxy hyz hn
  rcases mem_union.mp hy with hy|hy
  · exact orig_cluster h hc x ((mem_union.mp hx).resolve_right (fun k => hh.2 y hy x k (G.sym hxy)))
      y hy z ((mem_union.mp hz).resolve_right (fun k => hh.2 y hy z k hyz)) hxy hyz hn
  · exact orig_cluster h.rev hc' x ((mem_union.mp hx).resolve_left (fun k => hh.2 x k y hy hxy))
      y hy z ((mem_union.mp hz).resolve_left (fun k => hh.2 z k y hy (G.sym hyz))) hxy hyz hn

theorem matching_six (h : Bridge G s t f g) (hi : ∀ i ∈ s, G.deg (s ∪ t) i = 10)
    (ht : ∀ i ∈ t, EvenTo 6 (G.deg (s ∪ t) i)) : G.Sharp (s ∪ t) := by
  apply reduction h hi (fun i he => ⟨(ht _ he).1,(ht _ he).2.trans (by decide)⟩)
  apply degree_six
  rintro ⟨a,i⟩ he
  rw [degree h.rev (in_two.mp he),union_comm t s]
  exact ht _ (in_two.mp he)

theorem matching_eight_regular (h : Bridge G s t f g) (hi : ∀ i ∈ s, G.deg (s ∪ t) i = 10)
    (ht : ∀ i ∈ t, G.deg (s ∪ t) i = 8) : G.Sharp (s ∪ t) := by
  apply reduction h hi (by intro i he; rw [ht i he]; decide)
  apply regular (d := 8) (.inl rfl)
  rintro ⟨a,i⟩ he
  rw [degree h.rev (in_two.mp he),union_comm t s]
  exact ht _ (in_two.mp he)

end
end SchrijverEulerianOrientations.Cut

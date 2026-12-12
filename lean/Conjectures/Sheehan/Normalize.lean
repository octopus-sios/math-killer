import Conjectures.Sheehan.Angles

/-! # Sufficiency of the finite sweeps -/

namespace Sheehan.Sheet
open Cube Finset

abbrev Chairs := entries catalogue

variable {a b : Block} {e : Rot} {p q : Prof}

lemma directed (ha : Chairs a) (hb : b ∈ active)
    (eq : b.boundary.image e = a.boundary)
    (hp : In a.main p) (hq : In b.main q)
    (lim : ∀ i, a.d i + move e b.d i ≤ 4)
    (padR : Padded b) (top : Padded a → b.tag ≤ a.tag)
    (sweep : Swept a) :
    Covered (chosen catalogue a.boundary (a.d + move e b.d))
      (screen a.boundary (merge (a.d + move e b.d) p (push e q))) := by
  obtain ⟨g,f,o⟩ := order_exists (paint a.boundary a.d) (move e b.d)
  obtain ⟨gb,gd⟩ := fixes_props (off _) f
  have eq' : b.boundary.image (g*e) = a.boundary := by rwa [← image_mul,eq]
  have z (i) (hi : i ∉ a.boundary) : move (g*e) b.d i = 0 := by
    obtain ⟨j,rfl⟩ := (g*e).surjective i
    rw [move_at]
    exact off _ j (fun hj => hi (eq' ▸ mem_image_of_mem _ hj))
  have pl := (pad_move b.boundary b.d (g*e)).mpr padR
  rw [eq'] at pl
  have ub (i) : a.d i + move (g*e) b.d i ≤ 4 := by
    obtain ⟨j,rfl⟩ := g.surjective i
    rw [move_mul,move_at,← gd,move_at]
    exact lim j
  obtain ⟨w,hw⟩ := sweep _ (mem_angles ha hb ub z pl o (tag_image eq') top)
  have hc := meet_ok hw (from_active hb) eq'
    (cloud_spec.mpr ⟨g,f,p,hp,rfl⟩) hq
  have t := rotate_cover hc g⁻¹
  have bg : a.boundary.image (g⁻¹ : Rot) = a.boundary := by
    conv_lhs => rw [← gb, image_mul, inv_mul_cancel]
    simp
  have dg : move g⁻¹ a.d = a.d := by
    conv_lhs => rw [← gd,← move_mul,inv_mul_cancel,move_id]
  rw [push_screen,push_merge,move_add,dg,bg,← move_mul,inv_mul_cancel_left,
    ← push_mul,inv_mul_cancel,push_id,← push_mul,inv_mul_cancel_left] at t
  exact t

theorem sufficient (sweep : ∀ a ∈ active, Swept a) (ha : Chairs a) (hb : Chairs b)
    (eq : b.boundary.image e = a.boundary) (hp : In a.main p) (hq : In b.main q) :
    Pair Chairs a.boundary a.d (move e b.d) p (push e q) := by
  intro lim padR
  have pd : Padded b := (pad_move _ _ e).mp (by rwa [eq])
  have back : b.boundary = a.boundary.image (e⁻¹ : Rot) := by
    rw [← eq,image_mul,inv_mul_cancel]; simp
  have rev (revGoal : Covered (chosen catalogue b.boundary (b.d + move e⁻¹ a.d))
      (screen b.boundary (merge (b.d + move e⁻¹ a.d) q (push e⁻¹ p)))) :
      Covered (chosen catalogue a.boundary (a.d + move e b.d))
        (screen a.boundary (merge (a.d + move e b.d) p (push e q))) := by
    have t := rotate_cover revGoal e
    rw [push_screen,push_merge,eq,move_add,← move_mul,mul_inv_cancel,move_id,
      ← push_mul,mul_inv_cancel,push_id,add_comm (move e b.d),← rep_comm hp hq] at t
    exact t
  rcases inactive hb with b' | ⟨n,rfl⟩
  · rcases inactive ha with a' | ⟨m,rfl⟩
    · by_cases order : Padded a → b.tag ≤ a.tag
      · exact directed ha b' eq hp hq lim pd order (sweep a a')
      push Not at order
      refine rev (directed hb a' back.symm hq hp ?_ order.1 (fun _ => order.2.le) (sweep b b'))
      intro i
      have h := lim (e i)
      rw [move_at, add_comm] at h
      simpa only [move, Equiv.Perm.inv_def, Equiv.symm_symm] using h
    · apply rev
      rw [blank_unique hp,push_blank,← back,vac_deg,show move e⁻¹ 0 = 0 from rfl,add_zero,
        right_blank hb hq]
      exact self_cover hb hq
  · rw [blank_unique hq,push_blank,eq,vac_deg,show move e 0 = 0 from rfl,add_zero,
      right_blank ha hp]
    exact self_cover ha hp

theorem orbit_checks
    (stars : ∀ a ∈ classes, ∀ q, In a.main q → Spoke Chairs a.boundary a.d q)
    (sweep : ∀ a ∈ active, Swept a) : OrbitClosed Chairs :=
  ⟨fun _ h => fits h, starting, fun a ha => stars a ((listed a).mp ha),
    fun _ _ ha hb _ eq _ _ hp hq => sufficient sweep ha hb eq hp hq,
    fun _ h => no_root h⟩

end Sheehan.Sheet

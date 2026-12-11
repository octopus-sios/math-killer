import Conjectures.FouliSylvesterMatroids.Quadrics
import Conjectures.FouliSylvesterMatroids.Geometry
import Conjectures.FouliSylvesterMatroids.Poly
import Mathlib.Tactic.LinearCombination

namespace FouliSylvesterMatroids
noncomputable section

private def phi (a b i j : Point) := separator.coeff (through a b) i j

/-- The cochain on cubics with a distinguished fourth point. Sum over
the three factor occurrences, deleting each once (also for repetitions). -/
private def weight (i : Point) (m : Multiset Point) : ℚ :=
  (m.map fun v => onPair (fun a b => phi a b i v) (m.erase v)).sum

private def psi (i : Point) : S →ₗ[ℚ] ℚ := onMon (weight i)

private theorem var_pair_mon (a b : Point) : var a * var b = mon ({a} + {b}) := by
  simp only [mon_add,mon_point,var]

private theorem psi_three (i j a b : Point) :
    psi i (var j * (var a * var b)) =
      phi a b i j + phi j b i a + phi j a i b := by
  have es (t : Point) (s : Multiset Point) : ({t} + s).erase t = s := by
    rw [Multiset.singleton_add, Multiset.erase_cons_head]
  let m : Multiset Point := {j} + ({a} + {b})
  have ea : m.erase a = {j} + {b} := by rw [show m = {a} + ({j} + {b}) by unfold m; ac_rfl, es]
  have eb : m.erase b = {j} + {a} := by rw [show m = {b} + ({j} + {a}) by unfold m; ac_rfl, es]
  have ej : m.erase j = {a} + {b} := es _ _
  have hs (v x y : Point) : phi x y i v = phi y x i v := by rw [phi,through_comm x y]; rfl
  change onMon (weight i) _ = _
  have hh : var j * (var a * var b) = mon m := by
    unfold m; rw [mon_add,mon_point,var_pair_mon]
  rw [hh,onMon_mon]
  change (({j} + ({a} + {b}) : Multiset Point).map
    (fun v => onPair (fun a b => phi a b i v) (m.erase v))).sum = _
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton,
    ea,eb,ej,onPair_two _ (hs _)]
  ring

private def skew (i j : Point) (p : S) := psi i (var j * p) - psi j (var i * p)

private theorem skew_pair (i j a b : Point) :
    skew i j (var a * var b) = 4 * phi a b i j := by
  have h := separator_kills_column b i j a
  have g := separator_kills_column a i j b
  change phi b i j a - phi b j i a + phi b a i j = 0 at h
  change phi a i j b - phi a j i b + phi a b i j = 0 at g
  have sym (x y k l : Point) : phi x y k l = phi y x k l := by unfold phi; rw [through_comm]
  rw [sym b i,sym b j,sym b a] at h
  rw [sym a i,sym a j] at g
  rw [skew,psi_three,psi_three, show phi a b j i = -phi a b i j from separator.swap _ _ _]
  linear_combination -h - g

private theorem skew_sub (i j : Point) (p q : S) :
    skew i j (p-q) = skew i j p - skew i j q := by simp [skew,mul_sub]; ring

private theorem skew_gen (i j : Point) (g : Generator) : skew i j g.val = 0 := by
  obtain ⟨a,b,h⟩ := g.property.2
  rw [h,relation,skew_sub,skew_pair]
  by_cases hab : a = b
  · subst b
    simp [pairRep,through,phi,skew,separator.zeroRow]
  · obtain ⟨hn,_,hr⟩ := ends_spec a b hab
    simp only [pairRep,if_neg hn,skew_pair,phi,hr,sub_self]

/-- A rational functional on the actual free module on quadratic generators.
On a degree-four symbol X_i X_j e_g its value is psi_i(X_j g), symmetric
in the two coefficient variables by the cocycle equation. -/
private def detect : F →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ (fun g : Generator => onMon (onPair (fun i j => psi i (var j * g.val))))

private theorem detect_single (g : Generator) (i j : Point) :
    detect (Finsupp.single g (var i * var j)) = psi i (var j * g.val) := by
  have hs (a b : Point) : psi a (var b * g.val) = psi b (var a * g.val) := sub_eq_zero.mp (skew_gen a b g)
  rw [detect,Finsupp.lsum_single,var_pair_mon,onMon_mon,onPair_two _ hs]

private theorem detect_linear (i : Point) {s : F} (hs : s ∈ linearTerms) :
    detect (var i • s) = psi i (differential s) := by
  apply Submodule.span_induction (p := fun s _ => detect (var i • s) = psi i (differential s)) _ _ _ _ hs
  · rintro _ ⟨j,g,rfl⟩
    rw [Finsupp.smul_single, differential_single]
    exact detect_single g i j
  · simp
  · intro x y _ _ hx hy; simp [smul_add,hx,hy]
  · intro q s _ h
    have hd : differential (q • s) = q • differential s := (differential.restrictScalars ℚ).map_smul q s
    rw [smul_comm (var i) q,detect.map_smul,hd,(psi i).map_smul,h]

private theorem homogeneous_mul (i : Point) {s : F} (hs : s ∈ linearTerms) :
    var i • s ∈ quadraticTerms := by
  apply Submodule.span_induction (p := fun s _ => var i • s ∈ quadraticTerms) _ _ _ _ hs
  · rintro _ ⟨j,g,rfl⟩
    rw [Finsupp.smul_single]; exact Submodule.subset_span ⟨i,j,g,rfl⟩
  · simp
  · intro x y _ _ hx hy; rw [smul_add]; exact quadraticTerms.add_mem hx hy
  · intro q s _ h; rw [smul_comm (var i) q]; exact quadraticTerms.smul_mem q h

private theorem detect_other {m : Multiset Point} (hm : m.card ≠ 1)
    {s : F} (hs : s ∈ linearTerms) : detect (mon m • s) = 0 := by
  apply Submodule.span_induction (p := fun s _ => detect (mon m • s) = 0) _ _ _ _ hs
  · rintro _ ⟨i,g,rfl⟩
    rw [Finsupp.smul_single]
    change detect (Finsupp.single g (mon m * var i)) = 0
    rw [← (show mon {i} = var i from mon_point i), ← mon_add,detect,Finsupp.lsum_single,onMon_mon]
    exact onPair_other _ _ (by simp; omega)
  · simp
  · intro x y _ _ hx hy; simp [smul_add,hx,hy]
  · intro q s _ h; rw [smul_comm (mon m) q,map_smul,h,smul_zero]

def linearSyzygies : Submodule S F :=
  Submodule.span S {s | s ∈ linearTerms ∧ differential s = 0}

private theorem detect_vanishes {s : F} (hs : s ∈ linearSyzygies) : detect s = 0 := by
  suffices h : ∀ p : S, detect (p • s) = 0 by simpa using h 1
  apply Submodule.span_induction (p := fun s _ => ∀ p : S, detect (p • s) = 0) _ _ _ _ hs
  · rintro s ⟨hs,hd⟩ p
    apply poly_induction (P := fun p => detect (p • s) = 0) _ _ p
    · intro q m
      rw [smul_assoc,map_smul]
      suffices detect (mon m • s) = 0 by rw [this,smul_zero]
      by_cases hc : m.card = 1
      · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp hc
        simp [mon_point, detect_linear i hs,hd]
      · exact detect_other hc hs
    · intro x y hx hy; simp [add_smul,hx,hy]
  · simp
  · intro x y _ _ hx hy p; simp [smul_add,hx,hy]
  · intro q s _ h p; rw [smul_smul]; exact h _

private def delta : S := var 0 * var 1 - var 4 * var 5

private theorem lift_delta (i : Point) (hi : i = 2 ∨ i = 9) :
    ∃ s ∈ linearTerms, differential s = var i * delta := by
  have ha : outside (through 0 1) i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have hb : outside (through 4 5) i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have h := cubicRels.sub_mem (straighten 0 1 i) (straighten 4 5 i)
  simp only [if_neg ha,if_neg hb,sub_sub_sub_cancel_right] at h
  rw [show var 0 * var 1 * var i - var 4 * var 5 * var i = var i * delta by unfold delta; ring] at h
  exact h

/-- A genuine quartic first syzygy, not in the polynomial submodule
generated by *all* homogeneous linear-coefficient first syzygies. -/
theorem nonlinear_syzygy : ∃ z ∈ quadraticTerms, differential z = 0 ∧ z ∉ linearSyzygies := by
  obtain ⟨s,hs,ds⟩ := lift_delta 2 (Or.inl rfl)
  obtain ⟨t,ht,dt⟩ := lift_delta 9 (Or.inr rfl)
  refine ⟨var 9 • s - var 2 • t, quadraticTerms.sub_mem (homogeneous_mul _ hs) (homogeneous_mul _ ht), ?_, ?_⟩
  · simp [ds,dt,smul_eq_mul]; ring
  · intro h
    have e := detect_vanishes h
    rw [map_sub,detect_linear _ hs,detect_linear _ ht,ds,dt] at e
    change skew 9 2 delta = 0 at e
    rw [delta,skew_sub,skew_pair,skew_pair,← mul_sub] at e
    change 4 * cycle separator = 0 at e
    rw [unit_pairing] at e
    norm_num at e

end
end FouliSylvesterMatroids

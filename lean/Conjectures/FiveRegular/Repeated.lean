import Conjectures.FiveRegular.FivePairs

/-!
For the repeated matching at five only three split spokes are
needed. The possible bad pairs in the common spoke direction
contain no complete rectangle in directions 11 and 12.
-/

namespace FiveRegular.Voltage.Quinary

open Cyclic (Vert Edge)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def flip (a b c : Edge) : Edge → Edge :=
  Equiv.swap 10 a ∘ Equiv.swap 11 b ∘ Equiv.swap 12 c

set_option maxHeartbeats 2000000 in
private theorem flips : ∀ a ∈ ([10,15,20] : List Edge),
    ∀ b ∈ ([11,16,21] : List Edge), ∀ c ∈ ([12,17,22] : List Edge),
    let f := flip a b c
    (∀ e, (base true).src (f e) = (base true).src e) ∧
    (∀ v, ((row true v).map f).Perm (row true v)) ∧
    (∀ e, f (f e) = e) ∧ f 10 = a ∧ f 11 = b ∧ f 12 = c ∧
    ∀ e : Edge, e.val < 15 → e ≠ 10 → e ≠ 11 → e ≠ 12 → f e = e := by
  decide +kernel

private theorem updates (s : Edge → F) {a b c : Edge} (ha : a ∈ [10,15,20])
    (hb : b ∈ [11,16,21]) (hc : c ∈ [12,17,22]) :
    signature (s ∘ flip a b c) =
      inc (eleven (twelve (signature s) (s c - s 12)) (s b - s 11)) (s a - s 10) := by
  obtain ⟨_,_,_,x,y,z,fix⟩ := flips _ ha _ hb _ hc
  let t := s ∘ flip a b c
  have E (i : Edge) (h : i.val < 15) (u : i ≠ (10 : Edge)) (v : i ≠ 11) (w : i ≠ 12) :
      t i = s i := congrArg s (fix i h u v w)
  have ex : t 10 = s a := congrArg s x
  have ey : t 11 = s b := congrArg s y
  have ez : t 12 = s c := congrArg s z
  change signature t = _
  have coords (r : Edge → F) : signature r = Six.mk
      (0 + r 11 - (r 1 + r 12 + r 7 - r 14 - r 3 + r 13 - r 6))
      (r 1 + r 2 - (r 1 + r 12 + r 7 - r 14 - r 3))
      (r 1 + r 12 + r 7 + r 9 - (r 1 + r 12 + r 7 - r 14 - r 3 + r 13 - r 6))
      (r 1 + r 12 + r 7 - r 14 + r 4 - -r 0)
      (r 1 + r 12 + r 7 - r 14 - r 3 + r 13 + r 8 - (r 1 + r 12 - r 5))
      (-r 0 + r 10 - (r 1 + r 12 - r 5)) := rfl
  rw [coords t, coords s, ex, ey, ez, E 0 (by decide) (by decide) (by decide) (by decide),
    E 1 (by decide) (by decide) (by decide) (by decide),
    E 2 (by decide) (by decide) (by decide) (by decide),
    E 3 (by decide) (by decide) (by decide) (by decide),
    E 4 (by decide) (by decide) (by decide) (by decide),
    E 5 (by decide) (by decide) (by decide) (by decide),
    E 6 (by decide) (by decide) (by decide) (by decide),
    E 7 (by decide) (by decide) (by decide) (by decide),
    E 8 (by decide) (by decide) (by decide) (by decide),
    E 9 (by decide) (by decide) (by decide) (by decide),
    E 13 (by decide) (by decide) (by decide) (by decide),
    E 14 (by decide) (by decide) (by decide) (by decide)]
  simp only [inc,eleven,twelve]
  congr 1 <;> abel

private theorem exists_change (s : Edge → F) (v : Fin 5) (k l m : Edge)
    (hs : ¬ Flat (base true) s (spoke v))
    (h : ∀ e, spoke v e → (e = k ∨ e = l ∨ e = m) ∧
      (base true).src e = (base true).src k ∧ (base true).dst e = (base true).dst k) :
    ∃ i ∈ [k,l,m], s i - s k ≠ 0 := by
  by_contra! hh
  apply hs
  refine ⟨fun u => if u = (base true).dst k then s k else 0, ?_⟩
  intro e he
  obtain ⟨hi,h₁,h₂⟩ := h e he
  have hm : e ∈ [k,l,m] := by simpa using hi
  simp only [h₁,h₂,(base true).loopless k,↓reduceIte,zero_add]
  exact sub_eq_zero.mp (hh e hm)

theorem repeated (s : Edge → F) (hs : ∀ v, ¬Flat (base true) s (spoke v)) :
    Full true s := by
  by_contra h
  obtain ⟨a,ha,da⟩ := exists_change s 0 10 15 20 (hs 0) (by decide +kernel)
  obtain ⟨b,hb,db⟩ := exists_change s 1 11 16 21 (hs 1) (by decide +kernel)
  obtain ⟨c,hc,dc⟩ := exists_change s 2 12 17 22 (hs 2) (by decide +kernel)
  let r := (s a - s 10)⁻¹
  let x := scale r (signature s)
  let u := r * (s b - s 11)
  let v := r * (s c - s 12)
  have hr : r ≠ 0 := inv_ne_zero da
  have hu : u ≠ 0 := mul_ne_zero hr db
  have hv : v ≠ 0 := mul_ne_zero hr dc
  have step {i j k : Edge} (hi : i ∈ [10,15,20]) (hj : j ∈ [11,16,21])
      (hk : k ∈ [12,17,22]) :
      ¬Good (inc (eleven (twelve x (r * (s k - s 12))) (r * (s j - s 11))) (r * (s i - s 10))) := by
    obtain ⟨src,ord,twice,_⟩ := flips _ hi _ hj _ hk
    have H : ¬Good (scale r (signature (s ∘ flip i j k))) := by
      intro g
      apply h
      have hf := enough true _ (restore _ (unscale _ _ g))
      have ht := reindex true _ (flip i j k) src ord hf
      have hh : (s ∘ flip i j k) ∘ flip i j k = s := by funext e; simp only [Function.comp_apply,twice]
      rwa [hh] at ht
    rw [updates s hi hj hk] at H
    simpa only [x,scale,inc,eleven,twelve,mul_add,mul_sub] using H
  have pair {j k : Edge} (hj : j ∈ [11,16,21]) (hk : k ∈ [12,17,22]) :
      Bad (eleven (twelve x (r * (s k - s 12))) (r * (s j - s 11))) := by
    constructor
    · simpa [inc] using step (i := 10) (by simp) hj hk
    · have h1 : r * (s a - s 10) = 1 := inv_mul_cancel₀ da
      simpa only [h1] using step ha hj hk
  have hb' : (11 : Edge) ∈ [11,16,21] := by simp
  have hc' : (12 : Edge) ∈ [12,17,22] := by simp
  have h0 : Bad x := by simpa [eleven,twelve] using pair hb' hc'
  have h1 : Bad (eleven x u) := by simpa [eleven,twelve,u] using pair hb hc'
  have h2 : Bad (twelve x v) := by simpa [eleven,twelve,v] using pair hb' hc
  exact rectangle x (bad_mem h0) u hu (allows h1) v hv (allows h2) (allows (pair hb hc))

theorem cover (d : ℕ) (s : Edge → Fin d → F)
    (h : (lift (base true) s).Connected 5) : (lift (base true) s).Colorable := by
  refine FiveRegular.Voltage.reduce (I := Fin d) (K := F) true ?_ s h
  intro t ht
  apply color
  apply repeated
  have card : Fintype.card F = 5 := ZMod.card _
  simpa only [scalar,card,↓reduceIte] using ht

end FiveRegular.Voltage.Quinary

import Conjectures.StanleyJackMickler

/-! Explicit realization of every quadruple, in addition to the
identity on all diagrams with the prescribed three corners. -/

namespace StanleyJackNearPieri.Exchange
open Finset Power
open scoped Classical
noncomputable section

private def profile {N : ℕ} (u v : Fin N) (d e : ℕ) (i : Fin N) : ℕ :=
  if i ≤ u then 0 else if i ≤ v then e+1 else e+1+(d+1)

private theorem profile_rooks {N : ℕ} (u v w : Fin N) (hu : u < v) (hv : v < w)
    (hw : w.val+1=N) (d e : ℕ) :
    Rooks (profile u v d e) {u,v,w} := by
  constructor
  · intro i j hij
    unfold profile
    split_ifs <;> omega
  · intro i j hij
    have him : i ≤ w := by omega
    have hjm : j ≤ w := by omega
    simp only [addBoxes, profile,mem_insert,mem_singleton]
    split_ifs <;> omega
  · intro i hi j hj h
    simp only [mem_coe,mem_insert,mem_singleton] at hi hj
    unfold profile at h
    split_ifs at h <;> omega

private theorem profile_bound {N : ℕ} (u v : Fin N) (d e : ℕ) :
    boxes (profile u v d e) ≤ (N-u.val)*(e+1+(d+1)) := by
  let T := univ \ below u
  have hc : T.card=N-u.val := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,below_card]
  calc
    _ = ∑ i ∈ T, profile u v d e i := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro i _ h
      have hh : i ≤ u := by
        apply le_of_lt
        by_contra ht
        exact h (mem_sdiff.mpr ⟨mem_univ _,fun hi => ht (mem_filter.mp hi).2⟩)
      simp [profile,hh]
    _ ≤ ∑ _ ∈ T, (e+1+(d+1)) := by
      refine sum_le_sum fun i _ => ?_
      unfold profile
      split_ifs <;> omega
    _ = _ := by simp [hc]

theorem all_spacings (d r e s : ℕ) :
    ∃ (N : ℕ) (p : Rows N) (u v w : Fin N),
      let n := boxes p
      let S : Finset (Fin N) := {u,v,w}
      let J := scaled (1+2+n) (addBoxes p S)
      u < v ∧ v < w ∧ Rooks p S ∧ 1+2+n+(1+2+n) ≤ N ∧
      p w-p v=d+1 ∧ w.val-v.val=r+1 ∧ p v-p u=e+1 ∧ v.val-u.val=s+1 ∧
      scalar α (Power.mul (near α 1) (scaled n p)) J /
        (scalar α J J * outsideHooks p S) =
        windowTable (Window.fraction α (lin (d+1) (r+1)) (lin (e+1) (s+1))) ∧
      windowTable Window.weight = 0 := by
  let b := ((s+1)+(r+1)+1)*(e+1+(d+1))
  let t := 2*(3+b)
  let N := t+(s+1)+(r+1)+1
  let u : Fin N := ⟨t,by unfold N; omega⟩
  let v : Fin N := ⟨t+(s+1),by unfold N; omega⟩
  let w : Fin N := ⟨t+(s+1)+(r+1),by unfold N; omega⟩
  let p := profile u v d e
  have hu : u < v := by change t < t+(s+1); omega
  have hv : v < w := by change t+(s+1) < t+(s+1)+(r+1); omega
  have h := profile_rooks u v w hu hv rfl d e
  have hb : boxes p ≤ b := by
    have hh := profile_bound u v d e
    rw [show N-u.val = (s+1)+(r+1)+1 by change N-t = _; unfold N; omega] at hh
    exact hh
  have hn : 1+2+boxes p+(1+2+boxes p) ≤ N := by unfold N t; omega
  have hp : p w-p v=d+1 := by
    simp [p,profile,not_le_of_gt hu, not_le_of_gt hv,not_le_of_gt (hu.trans hv)]
  have hq : p v-p u=e+1 := by simp [p,profile,not_le_of_gt hu]
  have hw : w.val-v.val=r+1 := by change t+(s+1)+(r+1)-(t+(s+1)) = _; omega
  have ht : v.val-u.val=s+1 := by change t+(s+1)-t = _; omega
  refine ⟨N,p,u,v,w,hu,hv,h,hn,hp,hw,hq,ht,?_⟩
  have he := mickler (boxes p) (p := p) (mem_shapes.mpr ⟨h.old,rfl⟩) u v w hu hv h hn
  rw [pos_diff p h.old v w hv.le, pos_diff p h.old u v hu.le,hp,hw,hq,ht] at he
  exact he

end
end StanleyJackNearPieri.Exchange

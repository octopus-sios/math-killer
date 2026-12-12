import Conjectures.YiboGaoWeylConvexBalance.Beam

/-! # The single terminal letter of a B peak

If a further copy of the tip exists, the nearest such copy exposes
a four-braid. The adjacent regular column cannot intervene since it
would then itself need another copy of the tip.
-/

namespace YiboGaoWeylConvexBalance.Peaks

open Cuts Ideals CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {n : ℕ} {d : Bool} {l : B → ℕ} {a : List B}


namespace Beam

variable (h : Beam M l n d) (r : cs.IsReduced a) (fc : FullyCommutative cs (cs.wordProd a))
variable {x y : Fin a.length}

local notation "L" => label l a

include h r fc

lemma singleton {k : ℕ} (kn : k+1 = n) (hd : d = false) (bad : Miss L k x y)
    (con : ∀ z, x < z → z < y → L z ≠ k)
    {c : Fin a.length} (xc : x < c) (cy : c < y) (hc : L c = n) :
    ∀ z, L z = n → z = c := by
  obtain ⟨xy,lx,ly,prev⟩ := bad
  have eq : a.get x = a.get y := h.eq _ _ (lx.trans ly.symm) (.inr hd)
  have bond : M (a.get x) (a.get c) = 4 := by
    rw [h.bond _ _ (show L x+1 = L c by omega)]
    exact ite_eq_left ⟨hc,hd⟩
  have isTip (z) (hz : L z = n) : a.get z = a.get c :=
    h.eq _ _ (hz.trans hc.symm) (.inr hd)
  have inner (z) (xz : x < z) (zy : z < y) (hz : L z = n) : z = c := by
    have e := isTip _ hz
    rcases lt_trichotomy z c with lt|rfl|gt
    · obtain ⟨u,zu,uc,hu⟩ := (h.tip_repeat cs r fc lt hz e).1
      exact False.elim (con u (xz.trans zu) (uc.trans cy) (by omega))
    · rfl
    · obtain ⟨u,cu,uz,hu⟩ := (h.tip_repeat cs r fc gt hc e.symm).1
      exact False.elim (con u (xc.trans cu) (uz.trans zy) (by omega))
  have avoids (z) (nz : L z ≠ n) (lk : L z ≠ k) : M (a.get c) (a.get z) = 2 := by
    by_contra dep
    have e := (h.dep _ _).mp dep
    rcases e with e|e|e
    · exact nz ((congrArg l e.symm).trans hc)
    · have : L z ≤ n := (h.lim _).2
      change L c + 1 = L z at e; omega
    · change L z + 1 = L c at e; omega
  have clear (z) (xz : x < z) (zy : z < y) (ne : z ≠ c) :
      M (a.get x) (a.get z) = 2 ∧ M (a.get c) (a.get z) = 2 := by
    have lk := con z xz zy
    have nz : L z ≠ n := fun hz => ne (inner _ xz zy hz)
    refine ⟨?_,avoids z nz lk⟩
    by_contra dep
    rcases (h.dep _ _).mp dep with e|e|e
    · exact lk ((congrArg l e.symm).trans lx)
    · change L x + 1 = L z at e; omega
    · exact prev z xz zy (e.trans lx)
  intro z hz
  have nx : z ≠ x := fun e => by rw [e] at hz; omega
  have ny : z ≠ y := fun e => by rw [e] at hz; omega
  by_cases lt : z < x
  · let A := Finset.univ.filter (fun t => L t = n ∧ t < x)
    have ne : A.Nonempty := ⟨z,by simp [A,hz,lt]⟩
    let t := A.max' ne
    have ⟨ht,tx⟩ := (Finset.mem_filter.mp (A.max'_mem ne)).2
    have et := isTip _ ht
    have no (u) (tu : t < u) (ux : u < x) (hu : L u = n) : False :=
      tu.not_ge (A.le_max' u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,ux⟩))
    exfalso
    apply no_four cs r fc tx xc cy et eq
    · rw [et,M.symmetric]; exact bond
    · intro u tu ux
      rw [et]
      apply avoids u (no u tu ux)
      intro hu
      obtain ⟨v,uv,vx,hv⟩ := h.right cs r fc ux (hu.trans lx.symm) (by omega)
      exact no v (tu.trans uv) vx (by omega)
    · intro u xu uc
      rw [et]
      exact (clear u xu (uc.trans cy) uc.ne).symm
    · intro u cu uy
      exact (clear u (xc.trans cu) uy cu.ne').1
  by_cases gt : y < z
  · let A := Finset.univ.filter (fun t => L t = n ∧ y < t)
    have ne : A.Nonempty := ⟨z,by simp [A,hz,gt]⟩
    let t := A.min' ne
    have ⟨ht,yt⟩ := (Finset.mem_filter.mp (A.min'_mem ne)).2
    have et := isTip _ ht
    have no (u) (yu : y < u) (ut : u < t) (hu : L u = n) : False :=
      ut.not_ge (A.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,yu⟩))
    exfalso
    apply no_four cs r fc xc cy yt eq et.symm bond
    · intro u xu uc
      exact (clear u xu (uc.trans cy) uc.ne).1
    · intro u cu uy
      exact clear u (xc.trans cu) uy cu.ne'
    · intro u yu ut
      apply avoids u (no u yu ut)
      intro hu
      obtain ⟨v,yv,vu,hv⟩ := h.right cs r fc yu (ly.trans hu.symm) (by omega)
      exact no v yv (vu.trans ut) (by omega)
  exact inner z (by omega) (by omega) hz

lemma fall {k : ℕ} (kn : k < n) (bad : Miss L k x y)
    (con : ∀ z, x < z → z < y → L z ≠ k) :
    (k+1 = n ∧ d = false ∧ ∃ c, x < c ∧ c < y ∧ L c = n ∧ ∀ t, L t = n → t = c) ∨
    (∃ u v, x < u ∧ v < y ∧ Miss L (k+1) u v) := by
  obtain ⟨xy,lx,ly,prev⟩ := bad
  by_cases tip : k+1 = n ∧ d = false
  · obtain ⟨z,xz,zy,hz⟩ := h.right cs r fc xy (lx.trans ly.symm) (by omega)
    have ez := hz.trans ((congrArg Nat.succ lx).trans tip.1)
    exact .inl ⟨tip.1,tip.2,z,xz,zy,ez,h.singleton cs r fc tip.1 tip.2
      ⟨xy,lx,ly,prev⟩ con xz zy ez⟩
  have up (z) (xz : x < z) (zy : z < y) (dep : M (a.get x) (a.get z) ≠ 2) :
      L z = k+1 := by
    rcases (h.dep _ _).mp dep with e|e|e
    · exact False.elim (con z xz zy ((congrArg l e.symm).trans lx))
    · change L x+1 = L z at e; omega
    · exact False.elim (prev z xz zy (e.trans lx))
  have eq : a.get x = a.get y := h.eq _ _ (lx.trans ly.symm) (.inl (show L x < n by omega))
  obtain ⟨u,v,xu,uv,vy,eu,ev⟩ := blockers cs r fc xy eq (by
    intro z xz zy dep
    have hz := up z xz zy dep
    rw [h.bond _ _ (show L x+1 = L z by omega)]
    exact ite_eq_right (fun e => tip ⟨hz.symm.trans e.1,e.2⟩))
  exact .inr ⟨u,v,xu,vy,uv,up u xu (uv.trans vy) eu,up v (xu.trans uv) vy ev,
    fun z uz zv e => con z (xu.trans uz) (zv.trans vy) (Nat.add_right_cancel e)⟩

theorem laws : Laws (dual (heap M a)) (label l a) n d where
  lim x := h.lim _
  right _ _ xy eq inn := h.right cs r fc xy eq inn
  tip _ _ bad := h.tip cs r fc bad
  fall _ kn _ _ bad con := h.fall cs r fc kn bad con
  edge x y := by
    unfold dual heap
    rw [decide_eq_true_eq,h.dep]
    rintro ⟨lt,e|e|e⟩
    · have p : label l a x = label l a y := congrArg l e
      exact ⟨lt,by omega,by omega⟩
    · change label l a x + 1 = label l a y at e
      exact ⟨lt,by omega,by omega⟩
    · change label l a y + 1 = label l a x at e
      exact ⟨lt,by omega,by omega⟩
  dep x y lt reg xy yx := by
    unfold dual heap
    rw [decide_eq_true_eq,h.dep]
    refine ⟨lt,?_⟩
    rcases lt_trichotomy (label l a x) (label l a y) with l'|eq|g
    · exact .inr (.inl (show label l a x + 1 = label l a y by omega))
    · exact .inl (h.eq _ _ eq (.inl (show L x < n by omega)))
    · exact .inr (.inr (show label l a y + 1 = label l a x by omega))

end Beam

end YiboGaoWeylConvexBalance.Peaks

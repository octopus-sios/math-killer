import Conjectures.BinderVecchiRefinedHodgeRoots.Rows

namespace BinderVecchiRefinedHodgeRoots.Example
noncomputable section
open Classical Function Set
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] (f : K →+* K)

abbrev Wedge (K : Type) [Field K] := K × {y : K // y ≠ 0}
def wedge (g : K → K) (w : Wedge K) : Pt K := ord w.1 (g w.1 + w.2.val)
theorem wedge_inj (g : K → K) : Injective (wedge g) := by
  rintro ⟨x,y⟩ ⟨z,t⟩ h
  simp [wedge,ord] at h
  obtain ⟨rfl,e⟩ := h
  rw [Subtype.ext (add_left_cancel e : y.val = t.val)]

def Duo (s : Set K) := ∃ c d : K, c ≠ d ∧ s = {c,d}
abbrev Short (K : Type) := (K × K) × {s : Set K // Duo s}

def cap (i : Short K) : Set (Pt K) :=
  {u | u = ord i.1.1 i.1.2 ∨ ∃ c ∈ i.2.val, u = tip c}

@[simp] theorem ord_cap {x y : K} {i : Short K} : ord x y ∈ cap i ↔ (x,y) = i.1 := by
  simp [cap,ord,tip]
@[simp] theorem tip_cap {c : K} {i : Short K} : tip c ∈ cap i ↔ c ∈ i.2.val := by
  simp [cap,ord,tip]

theorem cap_inj : Injective (cap (K := K)) := by
  intro i j e
  apply Prod.ext
  · have h : ord i.1.1 i.1.2 ∈ cap j := by rw [← e]; simp
    exact ord_cap.mp h
  apply Subtype.ext
  ext c
  rw [← tip_cap (i := i),← tip_cap (i := j),e]

def small : Tops (geo f) (Short K) (Wedge K) where
  c := cap
  top := by
    rintro ⟨⟨x,y⟩,s,d⟩
    obtain ⟨a,b,h,rfl⟩ := d
    apply Layer.pl
    convert Plane.two (f := f) x y a b h using 1
    ext u; simp [cap]
  w i := wedge (fun _ => i.1.2)
  inj i := wedge_inj _
  out i x := by
    intro h
    have e : (x.1,i.1.2+x.2.val) = i.1 := ord_cap.mp h
    have k : i.1.2+x.2.val = i.1.2 := congrArg Prod.snd e
    exact x.2.property (add_left_cancel (k.trans (add_zero _).symm))

abbrev Mark (f : K →+* K) := {v : K × Set K // Beam f v.2 ∧ v.1 ∈ v.2}
abbrev Tall (f : K →+* K) := (K × K × K) × Mark f

def ordinate (v : K × K × K) (x : K) := v.1+v.2.1*x+v.2.2*f x
def roof (v : K × K × K) := graph f v.1 v.2.1 v.2.2

theorem roof_inj : Injective (roof f) := by
  rintro ⟨a,b,c⟩ ⟨d,e,g⟩ h
  change graph f a b c = graph f d e g at h
  have t : c = g := by
    have m : tip c ∈ graph f d e g := by rw [← h]; simp
    simpa using m
  subst g
  have q (x : K) : a+b*x+c*f x = d+e*x+c*f x := by
    apply (ord_graph ..).mp; rw [← h]; simp
  have u : a = d := by simpa using q 0
  subst d
  have v : b = e := by simpa using q 1
  subst e; rfl

theorem projection {B C : Set K} {v u : K × K × K}
    (h : wall B ∩ roof f v = wall C ∩ roof f u) : B = C := by
  have k {B C : Set K} {v u : K × K × K}
      (e : wall B ∩ roof f v = wall C ∩ roof f u) : B ⊆ C := by
    intro x m
    have t : ord x (ordinate f v x) ∈ wall C ∩ roof f u := by
      rw [← e]; simp [m,roof,ordinate]
    exact (ord_wall ..).mp t.1
  exact Subset.antisymm (k h) (k h.symm)

def tall : Long (geo f) (Tall f) (Wedge K) where
  c i := roof f i.1
  top i := Layer.pl (.graphP ..)
  w i := wedge (ordinate f i.1)
  inj i := wedge_inj _
  out i w := by simp [wedge,ordinate,roof,w.2.property]
  a i := {ord i.2.val.1 (ordinate f i.1 i.2.val.1)}
  b i := wall i.2.val.2 ∩ roof f i.1
  pt i := Layer.pt _
  ln := by
    rintro ⟨⟨a,b,c⟩,⟨x,B⟩,d,hx⟩
    change Beam f B at d
    obtain ⟨u,v,k,rfl⟩ := d
    change Layer (Plane f) (wall (through f u v) ∩ graph f a b c) 2
    rw [← graph_line f k]
    exact Layer.ln _ _ (by simp [ord,k])
  ab i := singleton_subset_iff.mpr (by simp [roof,ordinate,i.2.property.2])
  bc i := inter_subset_right
  sep := by
    intro i j a b c
    apply Prod.ext (roof_inj f c)
    apply Subtype.ext
    apply Prod.ext _ (projection f b)
    have e := Set.singleton_injective a
    simp only [ord,Sum.inl.injEq,Prod.mk.injEq] at e
    exact e.1

variable [Fintype K] {p : ℕ}

theorem wedge_size (hp : 1 < p) (hk : Fintype.card K = p^2) :
    p^4 ≤ 2*Fintype.card (Wedge K) := by
  have cover : Cost (fun _ : K × K => True) (Fintype.card K + Fintype.card (Wedge K)) := by
    apply (((allCost K).map (fun x => (x,(0 : K)))).both
      ((allCost (Wedge K)).map (fun v => (v.1,v.2.val)))).weaken le_rfl
    rintro ⟨x,y⟩ _
    by_cases h : y = 0
    · subst y; exact .inl ⟨x,trivial,rfl⟩
    exact .inr ⟨(x,⟨y,h⟩),trivial,rfl⟩
  obtain ⟨S,h,m⟩ := cover
  have e : S = Finset.univ := Finset.eq_univ_of_forall (fun x => m x trivial)
  rw [e,Finset.card_univ,Fintype.card_prod,hk,← pow_add] at h
  have u : 2*p^2 ≤ p^4 := by
    rw [show p^4 = p^2*p^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  change p^4 ≤ p^2 + Fintype.card (Wedge K) at h
  omega

theorem short_size (hp : 1 < p) (hk : Fintype.card K = p^2) :
    p^8 ≤ 4*Fintype.card (Short K) := by
  have aux (s : {s : Set K // Duo s}) :
      Cost (fun w : K × K => w.1 ≠ w.2 ∧ (s.val = {w.1,w.2})) 2 := by
    rcases s with ⟨S,a,b,h,rfl⟩
    apply ((oneCost (a,b)).both (oneCost (b,a))).weaken le_rfl
    rintro ⟨x,y⟩ ⟨n,e⟩
    change ({a,b} : Set K) = {x,y} at e
    have u : x ∈ ({a,b} : Set K) := by rw [e]; simp
    have v : y ∈ ({a,b} : Set K) := by rw [e]; simp
    simp at u v n ⊢
    grind
  have cover : Cost (fun _ : K × K => True)
      (Fintype.card K + Fintype.card {s : Set K // Duo s}*2) := by
    apply (((allCost K).map (fun x => (x,x))).both
      ((allCost {s : Set K // Duo s}).bind
        (R := fun s w => w.1 ≠ w.2 ∧ s.val = {w.1,w.2}) (fun s _ => aux s))).weaken le_rfl
    rintro ⟨a,b⟩ _
    by_cases h : a = b
    · subst b; exact .inl ⟨a,trivial,rfl⟩
    exact .inr ⟨⟨{a,b},a,b,h,rfl⟩,trivial,h,rfl⟩
  obtain ⟨S,h,m⟩ := cover
  have e : S = Finset.univ := Finset.eq_univ_of_forall (fun x => m x trivial)
  rw [e,Finset.card_univ,Fintype.card_prod,hk,← pow_add] at h
  have u : 2*p^2 ≤ p^4 := by
    rw [show p^4 = p^2*p^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  rw [Fintype.card_prod,Fintype.card_prod,hk]
  calc
    p^8 = p^2*p^2*p^4 := by ring
    _ ≤ p^2*p^2*(4*Fintype.card {s : Set K // Duo s}) :=
      Nat.mul_le_mul_left _ (by norm_num at h; omega)
    _ = _ := by ring

theorem tall_size (hp : 1 < p) (hk : Fintype.card K = p^2)
    (pow : ∀ x, f x = x^p) : p^9 ≤ 2*Fintype.card (Tall f) := by
  have aux (v : Mark f) : Cost (fun w : K × K => w.1 = v.val.1 ∧ w.2 ∈ v.val.2) p := by
    obtain ⟨x,z,h,e⟩ := v.property.1
    apply ((rootCost hp (slope f x z) (f x - slope f x z*x)).map
      (fun y => (v.val.1,y))).weaken le_rfl
    rintro ⟨u,y⟩ ⟨l,r⟩
    rw [e] at r
    exact ⟨y,by simpa [through,base,pow] using r,Prod.ext l rfl⟩
  have cover : Cost (fun _ : K × K => True)
      (Fintype.card K + Fintype.card (Mark f)*p) := by
    apply (((allCost K).map (fun x => (x,x))).both
      ((allCost (Mark f)).bind
        (R := fun s w => w.1 = s.val.1 ∧ w.2 ∈ s.val.2) (fun s _ => aux s))).weaken le_rfl
    rintro ⟨a,b⟩ _
    by_cases h : a = b
    · subst b; exact .inl ⟨a,trivial,rfl⟩
    obtain ⟨l,r⟩ := on_through f h
    exact .inr ⟨⟨(a,through f a b),⟨a,b,h,rfl⟩,l⟩,trivial,rfl,r⟩
  obtain ⟨S,h,m⟩ := cover
  have e : S = Finset.univ := Finset.eq_univ_of_forall (fun x => m x trivial)
  rw [e,Finset.card_univ,Fintype.card_prod,hk,← pow_add] at h
  have u : 2*p^2 ≤ p^4 := by
    rw [show p^4 = p^2*p^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have k : p^4 ≤ 2*(Fintype.card (Mark f)*p) := by norm_num at h; omega
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,hk]
  calc
    p^9 = p^5*p^4 := by ring
    _ ≤ p^5*(2*(Fintype.card (Mark f)*p)) := Nat.mul_le_mul_left _ k
    _ = _ := by ring

end
end BinderVecchiRefinedHodgeRoots.Example

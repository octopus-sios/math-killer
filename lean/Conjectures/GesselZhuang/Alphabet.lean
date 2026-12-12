import Conjectures.GesselZhuang.Joint

/-!
# Indexing the signed alphabet

The optional initial +0 is present precisely when b=false. We transfer
the ordered letters to heights and signs, including both endpoint bounds.
-/

namespace GesselZhuang.Joint
open Labels Finset
noncomputable section

def size (b : Bool) (k : ℕ) := 2*k + (!b).toNat
abbrev Letter (b : Bool) (k : ℕ) := Fin (size b k)
def sign (b : Bool) (k : ℕ) : Word (size b k) :=
  fun i => decide ((i.val + b.toNat) % 2 = 1)
def height {b : Bool} {k : ℕ} (i : Letter b k) := (i.val + b.toNat + 1)/2

variable {b : Bool} {k m : ℕ}

theorem decode (i : Letter b k) :
    i.val + b.toNat + (sign b k i).toNat = 2*height i := by
  unfold height sign
  by_cases e : (i.val + b.toNat) % 2 = 1 <;> simp [e] <;> omega

theorem bounds (i : Letter b k) :
    start b (sign b k i) ≤ height i ∧ height i ≤ k := by
  have hi := i.isLt
  have e := decode i
  cases b <;> simp [size, start] at hi e ⊢
  · cases t : sign false k i <;> simp [t] at e ⊢ <;> omega
  · have hh : i.val < 2*k := i.isLt
    cases t : sign true k i <;> simp [t] at e ⊢ <;> omega

private theorem encode (s : Bool) (h : ℕ) (hl : start b s ≤ h) (hu : h ≤ k) :
    ∃ i : Letter b k, sign b k i = s ∧ height i = h := by
  have hv : 2*h - b.toNat - s.toNat < size b k := by
    cases b <;> cases s <;> simp [size,start] at * <;> omega
  refine ⟨⟨_,hv⟩, ?_⟩
  cases b <;> cases s <;> simp [height,sign,start] at * <;> omega

private theorem adjacent (i j : Letter b k) (p : Perm m) (t : Fin m) :
    height i + inc (desc p t) (sign b k i) (sign b k j) ≤ height j ↔
      toLex (i, dir (sign b k i) (p t.castSucc)) < toLex (j, dir (sign b k j) (p t.succ)) := by
  rw [Prod.Lex.lt_iff]
  change _ ↔ i < j ∨ i = j ∧ dir (sign b k i) (p t.castSucc) <
      dir (sign b k j) (p t.succ)
  by_cases e : i = j
  · subst j
    rw [dir_lt]
    cases h : sign b k i <;> cases d : desc p t <;>
      simp [inc] <;> first | exact (desc_true _ _).mp d | exact (desc_false _ _).mp d |
        exact ((desc_true _ _).mp d).le | exact ((desc_false _ _).mp d).le
  · simp only [e, false_and, or_false]
    have hi := decode i
    have hj := decode j
    have hne : i.val ≠ j.val := fun h => e (Fin.ext h)
    change _ ↔ i.val < j.val
    cases si : sign b k i <;> cases sj : sign b k j <;> cases d : desc p t <;>
      simp [inc, si, sj] at hi hj ⊢ <;> omega

private theorem legal_iff (p : Perm m) (w : Fin (m+1) → Letter b k) :
    Legal b (desc p) (sign b k ∘ w) k (height ∘ w) ↔ Valid (sign b k) p w := by
  unfold Legal Valid
  rw [Fin.strictMono_iff_lt_succ]
  simp only [Function.comp_apply, (bounds (w 0)).1, (bounds (w (Fin.last m))).2,
    true_and, and_true, adjacent]

private theorem range_of_legal {s : Word (m+1)} {a : Word m} {x : Fin (m+1) → ℕ}
    (h : Legal b a s k x) (i : Fin (m+1)) :
    start b (s i) ≤ x i ∧ x i ≤ k := by
  have hm : Monotone x := Fin.monotone_iff_le_succ.mpr (fun j => by
    have := h.2.1 j
    omega)
  refine ⟨?_, le_trans (hm (Fin.le_last i)) h.2.2⟩
  induction i using Fin.induction with
  | zero => exact h.1
  | succ j ih =>
    have := h.2.1 j
    cases b <;> cases e : s j.castSucc <;> cases d : s j.succ <;> cases z : a j <;>
      simp [start, inc, e, d, z] at * <;> omega

/-- The gap parametrization of the finite signed labels. -/
def alphabet (p : Perm m) (b : Bool) (k : ℕ) :
    Lab (sign b k) p ≃
      Σ s : Word (m+1), {x // Legal b (desc p) s k x} := by
  let F : Lab (sign b k) p → Σ s : Word (m+1), {x // Legal b (desc p) s k x} :=
    fun w => ⟨sign b k ∘ w.val, height ∘ w.val, (legal_iff p w.val).mpr w.property⟩
  apply Equiv.ofBijective F
  constructor
  · intro w z e
    have hs := congrArg (fun u => u.1) e
    have hh := congrArg (fun u => u.2.val) e
    apply Subtype.ext
    funext i
    have hs' : sign b k (w.val i) = sign b k (z.val i) := congrFun hs i
    have hh' : height (w.val i) = height (z.val i) := congrFun hh i
    have hx := decode (w.val i)
    rw [hs',hh'] at hx
    apply Fin.ext
    have := decode (z.val i)
    omega
  · rintro ⟨s,x,h⟩
    choose w hs hh using (fun i => encode (s i) (x i)
      (range_of_legal h i).1 (range_of_legal h i).2)
    have h1 : sign b k ∘ w = s := funext hs
    have h2 : height ∘ w = x := funext hh
    subst s x
    exact ⟨⟨w,(legal_iff _ _).mp h⟩,rfl⟩

def parameters (p : Perm m) (b : Bool) (k : ℕ) :
    Lab (sign b k) p ≃ Σ s : Word (m+1),
      {g : Fin (m+1) → ℕ // cost b (desc p) s + ∑ i, g i ≤ k} :=
  (alphabet p b k).trans (Equiv.sigmaCongrRight fun s => gapEquiv b (desc p) s k)

end
end GesselZhuang.Joint

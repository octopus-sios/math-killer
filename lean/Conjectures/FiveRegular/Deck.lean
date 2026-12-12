import Conjectures.FiveRegular.Sparse

/-!
Switch the primary edge copies to their six chord coordinates.
The remaining ten labels are determined by the profile. A row
can now be accepted only by exhibiting a coloring or by proving
that a required restriction is already zero.
-/
namespace FiveRegular.Voltage.Quinary

open Cyclic (Vert Edge)

def slot (e : Edge) : Dbl :=
  if h : e.val < 20 then ⟨e.val - 16,by omega⟩ else ⟨e.val - 17,by omega⟩

def deck (p : Profile) (e : Edge) : F :=
  if e.val < 15 then expand p.x e
  else if e = 15 then p.x.f + 1
  else if e = 20 then p.x.f + p.g
  else expand p.x (main (slot e)) + offset p (slot e)

private theorem secondary (p : Profile) (i : Dbl) :
    deck p (aux i) = expand p.x (main i) + offset p i := by
  obtain ⟨ha,hb,hc,hd⟩ :=
    (show ∀ j, ¬(aux j).val < 15 ∧ aux j ≠ 15 ∧ aux j ≠ 20 ∧ slot (aux j) = j by decide) i
  simp [deck,ha,hb,hc,hd]

private theorem transport {A : Type} [AddCommGroup A] (a b c d : A) :
    a + d - b = a + c - b + (d-c) := by abel

theorem reduceDeck (s : Edge → F) (h : Lost s) :
    ∃ x ∈ holes, ∃ p ∈ profiles x, Lost (deck p) := by
  obtain ⟨s,h,hn⟩ := normal _ h
  obtain ⟨p,hp,hx,hg,hoff⟩ := chooseProfile s h hn
  have ht : Test (s 20 - s 10) s := ⟨h.2,hn.2.1,rfl,hn.2.2.1⟩
  refine ⟨_,bad_mem ht.bad.1,p,hp,?_⟩
  let t (e : Edge) := potential s (B.src e) + s e - potential s (B.dst e)
  have he (i j : Edge) (hs : sameEnds false i j) :
      t j = t i + (s j - s i) := by
    change potential s (B.src j) + s j - potential s (B.dst j) =
      potential s (B.src i) + s i - potential s (B.dst i) + (s j - s i)
    rw [hs.1,hs.2]
    exact transport _ _ _ _
  have early (e : Edge) (he : e.val < 15) : t e = expand p.x e := by
    rw [hx]
    exact tree s e he
  suffices deck p = t by
    rw [this]
    exact changeOrigin s h (potential s)
  funext e
  by_cases a : e.val < 15
  · rw [deck,ite_eq_left a,early e a]
  have hu : t 10 = p.x.f := early 10 (by decide)
  have H := (show ∀ j : Edge, ¬j.val < 15 → j = 15 ∨ j = 20 ∨ ∃ i, j = aux i by decide) e a
  rcases H with rfl|rfl|⟨i,rfl⟩
  · change p.x.f + 1 = t 15
    rw [he 10 15 (by decide),hu,hn.2.1]
  · change p.x.f + p.g = t 20
    rw [he 10 20 (by decide),hu,hg]
  · have hs := (show ∀ i, sameEnds false (main i) (aux i) ∧ (main i).val < 15 by decide) i
    rw [secondary,he _ _ hs.1, early _ hs.2,← hoff]
    rfl

def clearRow (p : Profile) :=
  (∀ e, core e → deck p e = 0) ∨ ∃ i ∈ ([2,9,11,16] : List Edge),
    ∀ e, e ≠ 15 → e ≠ i → deck p e = 0

def ink (w : ℕ) (e : Edge) (i : F) := w / (5 ^ (5 * e.val + i.val)) % 5

def correct (p : Profile) (w : ℕ) :=
  ∀ v i, ((row false v).map (read false (deck p) (ink w) v i)).Perm palette

instance (p : Profile) : Decidable (clearRow p) := by unfold clearRow; infer_instance
instance (p : Profile) (w : ℕ) : Decidable (correct p w) := by unfold correct; infer_instance

def fits : List Profile → List ℕ → Bool
  | [], [] => true
  | p :: ps, w :: ws =>
    (if w = 0 then decide (clearRow p) else decide (correct p w)) && fits ps ws
  | _, _ => false

def Solved (p : Profile) := ¬Lost (deck p)

theorem fits_ok (ps : List Profile) (ws : List ℕ) (h : fits ps ws = true) :
    ∀ p ∈ ps, Solved p := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [fits,Bool.and_eq_true_iff] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · intro lost
        have hw := h.1
        split at hw
        · rcases of_decide_eq_true hw with hc|⟨i,hi,he⟩
          · apply lost.1.2.1
            exact ⟨fun _ => 0,fun e h => by simp [hc e h]⟩
          · have hc := (show ∀ j ∈ ([2,9,11,16] : List Edge), core j by decide) i hi
            apply lost.1.2.2 15 i (by decide) hc
            exact ⟨fun _ => 0,fun e h => by simp [he e h.1 h.2]⟩
        · exact lost.2 ⟨ink w,of_decide_eq_true hw⟩
      · exact ih _ h.2 _ hq

def Done (xs : List X) := ∀ x ∈ xs, ∀ p ∈ profiles x, Solved p

theorem done (xs : List X) (ws : List ℕ) (h : fits (xs.flatMap profiles) ws = true) :
    Done xs := fun x hx p hp => fits_ok _ _ h p (List.mem_flatMap.mpr ⟨x,hx,hp⟩)

theorem append {xs ys} (a : Done xs) (b : Done ys) : Done (xs ++ ys) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (a x) (b x)

end FiveRegular.Voltage.Quinary

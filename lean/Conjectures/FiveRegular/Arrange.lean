import Conjectures.FiveRegular.Template

/-!
Expose one joining port at a time. On the first shore the exposed
prefix may be permuted, on the second it is prescribed by the first.
Every row of a transition certificate must handle *every* possible
position of the new port among the unexposed ones.
-/
namespace FiveRegular
open List

abbrev Step := List (ℕ × List (ℕ × Word))

def stepOK (W : List Word) (n m : ℕ) (ordered : Bool) (as bs : Masks) (t : Step) :=
  as.all fun a => t.any fun (a',row) =>
    a == a' && (range n).all fun j => j < m ||
      match row[j-m]? with
      | none => false
      | some (b,p) =>
        bs.contains b && permOK p (range n) &&
        (if ordered then p.take (m+1) == range m ++ [j]
         else permOK (p.take (m+1)) (range m ++ [j])) &&
        turns W a p b

def Arrange (W : List Word) (n m : ℕ) (ordered : Bool) (start stop : Masks) : Prop :=
  ∀ {E : Type} {Q : Language E}, Stable Q →
    ∀ (l d : List E), l.length = n → d.length = m → d.Nodup → d ⊆ l →
    ∀ a ∈ start, Fits Q l W a →
    ∃ (g x : List E), g.Perm d ∧ (ordered → g = d) ∧ (g ++ x).Perm l ∧
      ∃ b ∈ stop, Fits Q (g ++ x) W b

theorem beginArrange (W : List Word) (n : ℕ) (o : Bool) (as : Masks) :
    Arrange W n 0 o as as := by
  intro E Q s l d hl hd hn hs a ha h
  simp at hd
  subst d
  exact ⟨[],l,.refl _,fun _ => rfl,.refl _,a,ha,h⟩

theorem nextArrange {W : List Word} {n m : ℕ} {o : Bool} {as bs cs : Masks}
    {t : Step} (prev : Arrange W n m o as bs) (ok : stepOK W n m o bs cs t) :
    Arrange W n (m+1) o as cs := by
  intro E Q s l d hl hd hn hs a ha h
  induction d using reverseRecOn with
  | nil => simp at hd
  | append_singleton d e _ =>
    simp only [length_append, length_cons, length_nil, Nat.add_right_cancel_iff] at hd
    rw [nodup_append] at hn
    obtain ⟨g,x,hg,ho,hx,b,hb,hf⟩ := prev s l d hl hd hn.1
      (fun _ hv => hs (mem_append_left _ hv)) a ha h
    have hglen := hg.length_eq.trans hd
    have hl' := hx.length_eq.trans hl
    have he : e ∈ g ++ x := hx.mem_iff.mpr (hs (by simp))
    obtain ⟨j,hj⟩ := mem_iff_getElem?.mp he
    obtain ⟨hlt,hget⟩ := List.getElem?_eq_some_iff.mp hj
    have hjm : ¬ j < m := by
      intro hj'
      rw [getElem_append_left (by omega)] at hget
      exact hn.2.2 _ (hg.mem_iff.mp (getElem_mem _)) e (by simp) hget
    obtain ⟨⟨b',r⟩,_,hr⟩ := any_eq_true.mp (all_eq_true.mp ok b hb)
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨rfl,hr⟩ := hr
    have hh := all_eq_true.mp hr j (mem_range.mpr (by omega))
    simp only [hjm, decide_false, Bool.false_or] at hh
    cases hv : r[j-m]? with
    | none => simp [hv] at hh
    | some z =>
      obtain ⟨c,p⟩ := z
      simp only [hv, Bool.and_eq_true, contains_iff_mem] at hh
      obtain ⟨⟨⟨hc,hp⟩,ht⟩,hturn⟩ := hh
      have hpe : (p.take (m+1)).Perm (range m ++ [j]) := by
        split at ht
        · rw [eq_of_beq ht]
        · exact permOK_sound ht
      have id : pick (g ++ x) (range m ++ [j]) = g ++ [e] := by
        rw [show ∀ u v, pick (g ++ x) (u ++ v) = pick (g ++ x) u ++ pick (g ++ x) v
              from fun _ _ => filterMap_append, pick_range _ _ (by simp; omega),
            ← hglen, take_left]
        simp [pick,hj]
      have hpre := pick_perm hpe (g ++ x)
      rw [id] at hpre
      have hpost := (full_pick (permOK_sound hp) hl').trans hx
      have ht' := turns_sound s hf hturn
      let g' := pick (g ++ x) (p.take (m+1))
      let x' := pick (g ++ x) (p.drop (m+1))
      have happ : g' ++ x' = pick (g ++ x) p := by
        simp only [g', x', pick, ← filterMap_append, take_append_drop]
      refine ⟨g',x', hpre.trans (hg.append_right _), ?_, happ.symm ▸ hpost, c,hc, ?_⟩
      · intro oo
        rw [ite_eq_left oo] at ht
        unfold g'
        rw [eq_of_beq ht, id, ho oo]
      · rwa [happ]

end FiveRegular

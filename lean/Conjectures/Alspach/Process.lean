import Conjectures.Alspach.Track

/-! A finite packing lemma with simultaneous control of an arbitrary
family of edge sets. Test complexity enters only via the scalar budget. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {X J : Type*} {A B : Finset X} {H S : Finset (Finset X)}

variable {m R b η r w u C ρ : ℝ} {N j : ℕ} {s : Stage X} {P : Law (Finset X)}

lemma TripleSystem.step (g : TripleSystem A H) (q : Params m R b η r w u C ρ N) (hj : j ≤ N)
    (card : (#A:ℝ) ≤ m/2) (lot : Lottery s.free (kept s.free H id) (cap m R b η j) (m-j) P)
    (i : Option X) (z : Bool) :
    Safe P r b (stat A H m R b η j s i z)
      (fun E => stat A H m R b η (j+1) (advance s E) i z) := by
  have pm : 0 < m := by linarith [q.m1]
  have lt : (j:ℝ) < m := by linarith [show (j:ℝ) ≤ N by exact_mod_cast hj,q.stop]
  have hn : 0 ≤ start A R i ∧ start A R i ≤ 2*m := by
    cases i
    · simp only [start]; exact ⟨by positivity,by linarith⟩
    · exact ⟨q.R0,q.Rm⟩
  have isize : (#(items A H i):ℝ) ≤ 2*m := by
    cases i with
    | none =>
      rw [items,card_image_of_injOn (by intro x _ y _; simp)]
      linarith
    | some x =>
      have degA : deg H x ≤ #A := by
        have lo := g.test (some x)
        let F := items A H (some x)
        have c : ∑ E ∈ F, #(A.filter fun y => y ∈ need (some x) E) ≤ #A * 2 := by
          refine (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (fun E y => y ∈ need (some x) E) (s := F) (t := A)).trans_le ?_
          change ∑ y ∈ A, #(F.filter fun E => y ∈ need (some x) E) ≤ #A * 2
          simpa using sum_le_sum (s := A) (f := fun y => #(F.filter fun E => y ∈ need (some x) E))
            (g := fun _ => 2) (fun y _ => lo.load y)
        have eq (E) (hE : E ∈ F) : #(A.filter fun y => y ∈ need (some x) E) = 2 := by
          rw [show (A.filter fun y => y ∈ need (some x) E) = need (some x) E by
            ext; exact mem_filter.trans (and_iff_right_of_imp fun h => lo.reqSub E hE h)]
          exact lo.size E hE
        rw [sum_congr rfl eq,sum_const,smul_eq_mul] at c
        change #F ≤ #A
        omega
      exact (Nat.cast_le.mpr degA).trans (by linarith)
  have st := (g.test i).kept_test s.free
  have tiny := (bounds q hj).2.2.2
  have le : (#(kept s.free (items A H i) (need i)):ℝ) ≤ 2*m :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans isize
  have pmj := lot.pm
  have pc := lot.pl
  have tb := (mul_le_mul_of_nonneg_right le
    (show 0 ≤ 2 / ((m-j)*cap m R b η j) by positivity)).trans tiny
  obtain ⟨mv,ref⟩ := curve_step (by positivity) lt q.m1 hn.1 hn.2 st.small
  simp only [stat,Nat.cast_succ,advance,kept_step]
  exact st.control lot.haz (by positivity) (sign_abs z) mv tb (ref.trans q.tiny)
    (by positivity) q.r0 q.re q.η1

def checks (A : Finset X) (T : Finset J) : Finset ((Option X × Bool) ⊕ Option J) :=
  (((insert none (A.image some)) ×ˢ univ).disjSum (insert none (T.image some)))

def rate (r ρ : ℝ) : ((Option X × Bool) ⊕ Option J) → ℝ
  | .inr (.some _) => ρ
  | _ => r

def score (A : Finset X) (H : Finset (Finset X)) (F : J → Finset (Finset X))
    (m R b η r w u C ρ : ℝ) (j : ℕ) (s : Stage X) :
    ((Option X × Bool) ⊕ Option J) → ℝ
  | .inl (i,z) => stat A H m R b η j s i z
  | .inr none => lag r b j (s.waste - j*w)
  | .inr (.some t) => lag ρ C j ((1/u)*#(F t) - credit (F t) u s)

lemma checks_fee (T : Finset J) (A : Finset X) (r b ρ C : ℝ) :
    ∑ i ∈ checks A T, fee (rate r ρ i) (rate b C i) =
      ((#A+1:ℝ)*2 + 1)*fee r b + #T*fee ρ C := by
  unfold checks
  rw [sum_disjSum,sum_insert (by simp : none ∉ T.image some),sum_image (by intro x _ y _; simp)]
  simp [rate,card_insert_of_notMem,card_image_of_injective _ (Option.some_injective X)]
  <;> ring

def blank (A : Finset X) : Stage X := ⟨A,∅,0⟩

lemma start_check (g : TripleSystem A H) (initial : ∀ x ∈ A, |(deg H x:ℝ)-R| ≤ b/2)
    (pb : 0 ≤ b) (pm : 0 < m) (T : Finset J) (F : J → Finset (Finset X)) (sub : ∀ t ∈ T, F t ⊆ H)
    (i : (Option X × Bool) ⊕ Option J) (hi : i ∈ checks A T) :
    score A H F m R b η r w u C ρ 0 (blank A) i ≤ -rate (b/2) C i := by
  cases i with
  | inl v =>
    obtain ⟨o,z⟩ := v
    have hh := g.test o
    have eq : kept A (items A H o) (need o) = items A H o :=
      filter_eq_self.mpr hh.reqSub
    have bd : |(#(items A H o) : ℝ) - start A R o| ≤ b/2 := by
      cases o with
      | none => simp [items,start,show 0 ≤ b/2 by positivity,card_image_of_injOn (show Set.InjOn (fun x => ({x} : Finset X)) ↑A by
          intro x _ y _; simp)]
      | some x => exact initial x (by simpa [checks] using hi)
    have h := le_abs_self (sign z * ((#(items A H o):ℝ)-start A R o))
    rw [abs_mul,sign_abs,one_mul] at h
    simp only [score,stat,blank,rate,err,curve,eq,Nat.cast_zero,sub_zero,
      div_self pm.ne',one_pow,mul_one,zero_mul,add_zero]
    linarith
  | inr v =>
    cases v with
    | none => simp [rate,score,blank,lag]; linarith
    | some t =>
      have eq : kept A (F t) id = F t :=
        filter_eq_self.mpr fun E h => g.sub E (sub t (by simpa [checks] using hi) h)
      simp [score,lag,blank,rate,credit,eq]

end Alspach

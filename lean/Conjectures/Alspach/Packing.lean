import Conjectures.Alspach.Process

/-! Finite simultaneous packing with quantitative error terms. -/

open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {X J : Type*} {A B : Finset X} {H S : Finset (Finset X)}

variable {m R b η r w u C ρ : ℝ} {N j : ℕ} {s : Stage X}

def budget (x y : ℕ) (r b ρ C : ℝ) (N : ℕ) :=
  (N+1:ℝ) * (((x+1:ℝ)*2 + 1)*fee r (b/2) + y*fee ρ C) < 1

lemma relax {Ω : Type*} {P : Law Ω} {x : ℝ} {y : Ω → ℝ}
    (h : Safe P r b x y) (hb : 0 ≤ b) : Safe P r (b/2) x y := by
  rcases h with l|u
  · exact .inl fun a ha => by linarith [l a ha]
  · exact .inr u

set_option maxHeartbeats 800000 in
lemma navigate (g : TripleSystem A H) (q : Params m R b η r w u C ρ N)
    (card : (#A:ℝ) ≤ m/2) (initial : ∀ x ∈ A, |(deg H x:ℝ)-R| ≤ b/2)
    (T : Finset J) (F : J → Finset (Finset X)) (sub : ∀ t ∈ T, F t ⊆ H)
    (money : budget #A #T r b ρ C N) :
    ∃ s, GoodStage A H s ∧ ∀ i ∈ checks A T, score A H F m R b η r w u C ρ N s i ≤ 0 := by
  refine follow (Ω := Finset X) (checks A T) N (blank A) (fun _ => GoodStage A H)
    (score A H F m R b η r w u C ρ) (rate r ρ) (rate (b/2) C) ?_ ?_ ?_
    (start_check g initial q.b0 (by linarith [q.m1]) T F sub) ?_
  · rintro (v|(_|t)) _
    · exact ⟨q.r0,by simp only [rate]; linarith [q.re,q.η1]⟩
    · exact ⟨q.r0,by simp only [rate]; linarith [q.re,q.η1]⟩
    · exact ⟨q.rho,by simp only [rate]; linarith [q.rho1]⟩
  · rw [checks_fee]
    exact money
  · simp [GoodStage,blank]
  · intro j hj s gs ok
    have test (i) (hi : i ∈ insert none (A.image some)) (z) :
        stat A H m R b η j s i z ≤ 0 := ok (.inl (i,z)) (by simp [checks,hi])
    obtain ⟨P,lot,low⟩ := g.now q hj.le card gs test
    refine ⟨P,advance s,fun E he => gs.next g.size (lot.plays he),?_⟩
    rintro (⟨i,z⟩|(_|t)) hi
    · exact relax (g.step q hj.le card lot i z) q.b0
    · simp only [score,rate,Nat.cast_succ]
      exact relax (lot.waste_step q.w0 q.w1 low q.r0 (by linarith [q.re,q.η1])) q.b0
    · have ht : t ∈ T := by simpa [checks] using hi
      simp only [score,rate,Nat.cast_succ]
      exact lot.credit_step gs g.size (sub t ht) (bounds q hj.le).2.1 q.rho q.rho1

lemma Live.remaining {L : ℝ} (h : Live A H L) : (#H:ℝ) ≤ #A * L := by
  let G (x : X) := H.filter fun F => x ∈ F
  have sub : H ⊆ A.biUnion G := by
    intro F hf
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #F by rw [h.size _ hf]; decide)
    exact mem_biUnion.mpr ⟨x,h.sub F hf hx,mem_filter.mpr ⟨hf,hx⟩⟩
  have u : #H ≤ ∑ x ∈ A, #(G x) := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ((∑ x ∈ A, #(G x) : ℕ):ℝ) := Nat.cast_le.mpr u
    _ = ∑ x ∈ A, (#(G x):ℝ) := Nat.cast_sum ..
    _ ≤ ∑ _x ∈ A, L := sum_le_sum fun x hx => h.high x hx
    _ = _ := by simp

/- A matching meeting all the tests simultaneously. For small
test families one can also take T empty. -/
set_option maxHeartbeats 800000 in
theorem pack_tests (g : TripleSystem A H) (q : Params m R b η r w u C ρ N)
    (card : (#A:ℝ) ≤ m/2) (initial : ∀ x ∈ A, |(deg H x:ℝ)-R| ≤ b/2)
    (T : Finset J) (F : J → Finset (Finset X)) (sub : ∀ t ∈ T, F t ⊆ H)
    (money : budget #A #T r b ρ C N) :
    ∃ D ⊆ H, (∀ E ∈ D, ∀ G ∈ D, E ≠ G → Disjoint E G) ∧
      (#A:ℝ) ≤ 3*#D + (m-N + N*w + b + N*(2048*r)) ∧
      ∀ t ∈ T, (1/u)*#(F t) ≤ (#(D ∩ F t):ℝ) + (m-N + C + N*(2048*ρ)) := by
  obtain ⟨s,gs,ok⟩ := navigate g q card initial T F sub money
  have test (i) (hi : i ∈ insert none (A.image some)) (z) :
      stat A H m R b η N s i z ≤ 0 := ok (.inl (i,z)) (by simp [checks,hi])
  obtain ⟨P,lot,_⟩ := g.now q le_rfl card gs test
  refine ⟨s.used,gs.2.1,gs.2.2.2.1,?_,?_⟩
  · have l := ok (.inr none) (by simp [checks])
    simp only [score,lag] at l
    linarith [gs.2.2.2.2,lot.small]
  intro t ht
  have l := ok (.inr (some t)) (by simp [checks,ht])
  simp only [score,lag,credit] at l
  have k : kept s.free (F t) id ⊆ kept s.free H id := filter_subset_filter _ (sub t ht)
  have rem : (1/u)*#(kept s.free (F t) id) ≤ (m-N) := by
    rw [one_div,inv_mul_le_iff₀ q.up,mul_comm u]
    have ub := (bounds q le_rfl).2.1
    have cap_le : cap m R b η N ≤ u := by linarith [q.up]
    exact (Nat.cast_le.mpr (card_le_card k)).trans (lot.live.remaining.trans
      (mul_le_mul lot.small cap_le lot.pl.le lot.pm.le))
  linarith

end Alspach

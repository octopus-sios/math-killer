import Conjectures.Schrijver.Finish

namespace SchrijverEulerianOrientations.Mix
open Five
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem limit_lt (a b : ℕ) : limit a b < 2 ^ width a := by
  have hh : limit a b ≤ T^a*T := by
    have hg : gain a b ≤ 1000 := by unfold gain; split <;> decide
    have hn := Nat.div_mul_le_self ((T*gain a b)^a*T) (1000^a)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (1000:ℕ)^a)
    apply hn.trans
    rw [mul_pow,mul_right_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _)
  apply lt_of_le_of_lt hh
  rw [T,← pow_mul,← pow_add,width]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem rows_of_test {a b : ℕ} {h : Bool} {xs ys : List Rec}
    (hu : ∀ s ∈ xs, Safe a s) (hv : ∀ t ∈ ys, Safe b t)
    (H : test a b h xs ys = true) {s t : Rec} (hs : s ∈ xs) (ht : t ∈ ys)
    (hh : s.high = h) : Row a b s t := by
  let f (s : Rec) := dot (target h a b t) (source a s)
  let g := fun (_:Rec) => limit a b
  have hn : ∀ s ∈ xs, f s ≤ 2 ^ width a := by
    intro u hu'
    have hc (x) := Nat.pow_le_pow_left (((hv _ ht).2 x).2.2) a
    have hz : (0:ℕ) ≤ (2^94)^a := Nat.zero_le _
    rw [width,pow_add,pow_mul,Nat.mul_comm]
    apply le_trans _ (Nat.mul_le_mul_left _ (hu _ hu').1)
    simp only [size,Nat.mul_add]
    cases h
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_right _ (hc (.inl 0))) (Nat.mul_le_mul_right _ (hc (.inl 1))))
        (Nat.mul_le_mul_right _ (hc (.inl 2)))) (Nat.mul_le_mul_right _ (hc (.inl 3))))
        (Nat.mul_le_mul_right _ hz)
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_right _ (hc (.inr 0))) (Nat.mul_le_mul_right _ (hc (.inr 1))))
        (Nat.mul_le_mul_right _ (hc (.inr 2)))) (Nat.mul_le_mul_right _ (hc (.inr 3))))
        (Nat.mul_le_mul_right _ (hc (.inr 4)))
  unfold Row
  rw [hh]
  apply compare_sound _ _ f g hn (fun _ _ => limit_lt _ _) _ s hs
  have he := of_decide_eq_true (List.all_eq_true.mp H t ht)
  unfold compareAll
  simp only [dot,packed,pack_mul,pack_add] at he
  exact he

def quartet (a : ℕ) (h : Bool) (p : Bool) :=
  (layer a h).filter (fun s => exactLow s == p)

abbrev Safety := ∀ i : Fin 8, ∀ h : Bool, ∀ s ∈ layer (i.val+1) h, Safe (i.val+1) s

abbrev Tested := ∀ i j : Fin 8, j.val ≤ i.val →
  ∀ h p k q : Bool, ¬(p ∧ q) →
    test (i.val+1) (j.val+1) h (quartet (i.val+1) h p) (quartet (j.val+1) k q) = true

theorem close_checks (H : Safety) (Y : Tested) : Checks where
  safe := by
    rintro (_|a) hp s h
    · omega
    obtain ⟨hl,hh⟩ := cover h
    exact H ⟨a,by omega⟩ s.high s hl
  rows := by
    rintro (_|a) (_|b) hp hl s t hs ht he <;> try omega
    obtain ⟨hs',ha⟩ := cover hs
    obtain ⟨ht',hb⟩ := cover ht
    let i : Fin 8 := ⟨a,by omega⟩
    let j : Fin 8 := ⟨b,by omega⟩
    exact rows_of_test
      (fun u hu => H i s.high u (List.mem_filter.mp hu).1)
      (fun v hv => H j t.high v (List.mem_filter.mp hv).1)
      (Y i j (Nat.le_of_succ_le_succ hl) s.high _ t.high _ he)
      (List.mem_filter.mpr ⟨hs',by simp⟩)
      (List.mem_filter.mpr ⟨ht',by simp⟩) rfl

end SchrijverEulerianOrientations.Mix

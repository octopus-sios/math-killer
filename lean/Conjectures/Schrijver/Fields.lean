import Conjectures.Schrijver.Pack
import Conjectures.Schrijver.MixedReduction
import Conjectures.Schrijver.Mix

namespace SchrijverEulerianOrientations.Mix
open Five Finset
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def valid (k : ℕ) (s : Rec) : Prop :=
  if s.high then size s.p + sz s.q + k = 8
  else k + size s.p ≤ 6 ∧ s.q ∈ family (k + size s.p)

def seed (k : ℕ) : Rec :=
  if k=8 then ⟨true,⟨0,0,0,0⟩,nonePinned⟩ else ⟨false,initial k,nonePinned⟩

theorem seed_valid (k) (hk : EvenTo 8 k) : valid k (seed k) := by
  by_cases h : k=8
  · subst k; rfl
  have ht : EvenTo 6 k := by unfold EvenTo at *; omega
  simpa [valid,seed,h,nonePinned,size] using (show k ≤ 6 ∧ initial k ∈ family k from
    ⟨ht.2,Four.mem ht⟩)

theorem pw_add (p : Pins) (x : F) (f : F → ℕ) : pw (add p x) f = pw p f * f x := by
  fin_cases x <;> simp [pw,add,pow_succ] <;> ring
theorem fw_add (q : Weight) (x : Color) (f : Color → ℕ) : fw (incr q x) f = fw q f * f x := by
  fin_cases x <;> simp [fw,incr,pow_succ] <;> ring

theorem update (s : Rec) (x y : C) :
    val (step s x) y = val s y * M x y := by
  have hei (q : Weight) (x y : Color) : (pin q x).get y = q.get y * Four.M x y := by
    fin_cases x <;> fin_cases y <;> simp [Four.M, pin, Weight.get, initial, mul_comm]
  have sym (x y) : big y x = big x y := by simp [big,eq_comm,or_comm]
  obtain ⟨h,q,p⟩ := s
  cases h <;> cases x <;> cases y <;>
    simp [step,M,val,hiVal,lowVal,pw_add,fw_add,hei,sym] <;> ring

theorem high_step (s : Rec) (x : C) : (step s x).high = s.high := by
  cases x <;> rfl

theorem childVec_eq (s : Rec) (x : C) : childVec s x = vector (step s x) := by
  have hv (r : Rec) : vector r = if r.high then
      ⟨val r (.inr 0), val r (.inr 1), val r (.inr 2), val r (.inr 3), val r (.inr 4)⟩
    else ⟨val r (.inl 0), val r (.inl 1), val r (.inl 2), val r (.inl 3), 0⟩ := by
    cases h : r.high <;> simp [vector, val, h]
  cases h : s.high <;> simp [childVec, hv, high_step, h, update]

theorem nextUp_eq (k : ℕ) (s : Rec) (x : C) :
    nextUp k s x = up k (step s x) := by
  by_cases hk : k=0
  · simp [nextUp, up, lo, hk, childVec_eq]
  by_cases he : exactLow (step s x) <;>
    simp [nextUp, up, lo, childVec_eq, high_step, hk, he]

theorem down {k s} (h : valid k s) (hp : 0 < k) (x : C) :
    valid (k-1) (step s x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨b,q,p⟩ := s
  cases b <;> cases x <;> simp [valid,step,add_size] at *
  · rw [show k+1+size p = k+size p+1 by omega] at h
    exact ⟨by omega,pin_mem_family ⟨k+size p, by omega⟩ q h.2 _⟩
  · simpa only [Nat.add_assoc,Nat.add_comm 1] using h
  · next x => fin_cases x <;> simp [incr,sz] at * <;> omega
  · omega

theorem cover {k s} (h : valid k s) : s ∈ layer k s.high ∧ k ≤ 8 := by
  have hq (q) : q ∈ quarters (sz q) := by
    obtain ⟨a,b,c,d⟩ := q
    simp only [sz,quarters,List.mem_flatMap,List.mem_range,List.mem_map,Weight.mk.injEq]
    exact ⟨a,by omega,b,by omega,c,by omega,rfl,rfl,rfl,by omega⟩
  obtain ⟨b,q,p⟩ := s
  cases b <;> simp only [valid,Bool.false_eq_true,ite_false,ite_true] at h <;>
    refine ⟨List.mem_flatMap.mpr ⟨size p,List.mem_range.mpr (by omega),?_⟩,by omega⟩ <;>
    simp only [group,Bool.false_eq_true,ite_false,ite_true]
  · exact List.mem_flatMap.mpr ⟨q,h.2,List.mem_map.mpr ⟨p,mem rfl,rfl⟩⟩
  · rw [show 8-k-size p=sz q by omega]
    exact List.mem_flatMap.mpr ⟨q,hq q,List.mem_map.mpr ⟨p,mem rfl,rfl⟩⟩

theorem exact_of {k s} (h : valid k s) (he : exactLow s) :
    s.high=false ∧ s.p=nonePinned ∧ k ≤ 6 ∧ s.q ∈ family k := by
  simp [exactLow] at he
  have hp : s.p = nonePinned := by
    have := he.2
    generalize s.p = p at *
    cases p; simp only [size] at this; simp [nonePinned,Pins.mk.injEq]; omega
  simp [valid,he.1,hp,nonePinned,size] at h
  exact ⟨he.1,hp,h⟩

theorem sumVal (s : Rec) : ∑ x, val s x = size (vector s) := by
  obtain ⟨b,q,p⟩ := s
  cases b <;> simp [Fintype.sum_sum_type,vector,val,F,Color,Fin.sum_univ_succ,size,add_assoc]

abbrev sand (k : ℕ) (s : Rec) :=
  lo k s ^ 420 ≤ S^420 * K k s.q ∧ S^420 * K k s.q ≤ up k s ^ 420

set_option maxHeartbeats 0 in
theorem enclose : ∀ i : Fin 7, ∀ q ∈ family i.val,
    sand i.val ⟨false,q,nonePinned⟩ := by
  intro i
  fin_cases i <;> decide +kernel

noncomputable section

def price (k : ℕ) (s : Rec) : ℝ :=
  if exactLow s then P k s.q else (lo k s:ℝ)/S

theorem nn (k s) : 0 ≤ price k s := by
  unfold price
  split
  · exact P_nonneg _ _
  positivity

theorem bounds {k s} (h : valid k s) :
    (lo k s:ℝ) ≤ S*price k s ∧ (S:ℝ)*price k s ≤ up k s := by
  by_cases he : exactLow s
  · obtain ⟨hb,hp,hk,hq⟩ := exact_of h he
    have hh : sand k s := by
      convert enclose ⟨k,by omega⟩ s.q hq using 1
      cases s; simp_all
    rw [price,ite_eq_left he]
    have hn : (0:ℝ) ≤ (S:ℝ)*P k s.q := mul_nonneg (Nat.cast_nonneg _) (P_nonneg _ _)
    constructor
    · apply le_of_pow_le_pow_left₀ (by decide : (420:ℕ) ≠ 0) hn
      rw [mul_pow,P_pow]; exact_mod_cast hh.1
    apply le_of_pow_le_pow_left₀ (by decide : (420:ℕ) ≠ 0) (Nat.cast_nonneg _)
    rw [mul_pow,P_pow]; exact_mod_cast hh.2
  simp [price,up,he,mul_div_cancel₀ _ (show (S:ℝ) ≠ 0 by norm_num [S])]

theorem base (s) (h : valid 0 s) : (∑ x, (val s x:ℝ)) = price 0 s := by
  rw [← Nat.cast_sum,sumVal]
  have hh := bounds h
  simp [lo,up] at hh
  have hp : (0:ℝ) < S := by norm_num [S]
  exact mul_left_cancel₀ hp.ne' (by linarith)

end
end SchrijverEulerianOrientations.Mix

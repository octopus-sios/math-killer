import Conjectures.Schrijver.Short

/-! Reflection around color zero preserves both grids. Keep one orientation
of the target; the corresponding source can have either orientation. -/

namespace SchrijverEulerianOrientations.Mix
open Five
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def rev4 (i : Color) : Color := ⟨(4-i.val)%4, by omega⟩
def rev5 (i : F) : F := ⟨(5-i.val)%5, by omega⟩
def turn : C → C
  | .inl i => .inl (rev4 i)
  | .inr i => .inr (rev5 i)

theorem twice (s : Rec) : mirror (mirror s) = s := rfl
theorem pure_mirror (s : Rec) : exactLow (mirror s) = exactLow s := by
  simp only [exactLow, mirror, size]
  rw [show s.p.a+s.p.e+s.p.d+s.p.c+s.p.b = size s.p by unfold size; omega]
  rfl

theorem valid_mirror {s : Rec} {a : ℕ} (h : valid a s) : valid a (mirror s) := by
  have hc : ∀ i : Fin 7, ∀ q ∈ family i.val,
      Weight.mk q.a q.d q.c q.b ∈ family i.val := by decide +kernel
  cases s with
  | mk z q p =>
    cases z <;> simp [valid,mirror,size,sz] at *
    · have he : p.a+p.e+p.d+p.c+p.b = size p := by unfold size; omega
      rw [he]
      exact ⟨h.1,hc ⟨a+size p, by unfold size; omega⟩ q h.2⟩
    omega

theorem val_mirror (s : Rec) (x : C) : val (mirror s) (turn x) = val s x := by
  obtain ⟨h,q,p⟩ := s
  cases h <;> cases x with
  | inl i | inr i =>
    fin_cases i <;>
      norm_num [val,mirror,turn,rev4,rev5,hiVal,lowVal,fw,pw,big,D,cross,Weight.get] <;> ring_nf <;> simp

def flip (h : Bool) (v : Pins) : Pins :=
  if h then ⟨v.a,v.e,v.d,v.c,v.b⟩ else ⟨v.a,v.d,v.c,v.b,v.e⟩

theorem vector_mirror (s : Rec) : vector (mirror s) = flip s.high (vector s) := by
  cases he : s.high
  · have hh (i : Color) := val_mirror s (.inl i)
    simp only [turn,val,he,show (mirror s).high = false from he,Bool.false_eq_true,ite_false] at hh
    simp only [vector,flip,he,show (mirror s).high = false from he,Bool.false_eq_true,ite_false]
    rw [Pins.mk.injEq]
    exact ⟨hh 0,hh 3,hh 2,hh 1,rfl⟩
  · have hh (i : F) := val_mirror s (.inr i)
    simp only [turn,val,he,show (mirror s).high = true from he,ite_true] at hh
    simp only [vector,flip,he,show (mirror s).high = true from he,ite_true]
    rw [Pins.mk.injEq]
    exact ⟨hh 0,hh 4,hh 3,hh 2,hh 1⟩

theorem peak_flip (h v) : peak (flip h v) = peak v := by
  cases h <;> simp only [flip,peak,ite_true, Bool.false_eq_true,ite_false] <;> omega

theorem idx_mirror (s : Rec) : idx (vector (mirror s)) s.high = idx (vector s) s.high := by
  rw [vector_mirror]
  simp only [idx,peak_flip]
  cases h : s.high
  · have hz : (vector s).e = 0 := by simp [vector,h]
    simp [flip,hz,min_comm]
  simp [flip,min_comm]

theorem lo_mirror (s : Rec) (a : ℕ) : lo a (mirror s) = lo a s := by
  have hs : size (vector (mirror s)) = size (vector s) := by
    rw [vector_mirror]
    cases h : s.high <;> simp [flip,size] <;> omega
  have hp : peak (vector (mirror s)) = peak (vector s) := by rw [vector_mirror,peak_flip]
  have hm (i) : mant a (mirror s) i = mant a s i := by
    delta mant
    rw [pure_mirror]
    rfl
  simp only [lo,hs,hp,hm,show (mirror s).high = s.high from rfl,idx_mirror]

theorem step_mirror (s : Rec) (x : C) : step (mirror s) (turn x) = mirror (step s x) := by
  obtain ⟨h,q,p⟩ := s
  cases h <;> cases x with
  | inl i | inr i => fin_cases i <;> rfl

theorem child_mirror (b h s x) : child h b (mirror s) (turn x) = child h b s x := by
  unfold child
  rw [nextUp_eq,nextUp_eq,step_mirror,lo_mirror]
  simp only [up,pure_mirror,lo_mirror,vector_mirror,peak_flip]

theorem rho_mirror (a s x) : rho a (mirror s) (turn x) = rho a s x := by
  unfold rho
  rw [val_mirror,lo_mirror]
  rfl

theorem source_mirror (a s) : source a (mirror s) = flip s.high (source a s) := by
  simp only [source,vector_mirror,lo_mirror,show (mirror s).high = s.high from rfl]
  cases h : s.high <;> rfl

theorem tag_turn (x) : tag (turn x) = tag x := by cases x <;> rfl

theorem safe_mirror {a s} (hh : Safe a (mirror s)) : Safe a s := by
  constructor
  · have hs := hh.1
    rw [source_mirror] at hs
    cases h : s.high <;> simp [h,flip,size] at hs ⊢ <;> omega
  intro x
  have h := hh.2 (turn x)
  unfold SafeAt at h ⊢
  rw [val_mirror,tag_turn,rho_mirror,lo_mirror,child_mirror,nextUp_eq,step_mirror] at h
  rw [nextUp_eq]
  simp only [up,pure_mirror,lo_mirror,vector_mirror,peak_flip] at h
  exact h

theorem row_mirror {a b s t} (h : Row a b (mirror s) (mirror t)) : Row a b s t := by
  have ht : ∀ x, turn (turn x) = x := by decide +kernel
  let e : C ≃ C := ⟨turn,turn,ht,ht⟩
  unfold Row at h ⊢
  rw [← dots] at h ⊢
  refine le_trans (le_of_eq ?_) h
  apply Fintype.sum_equiv e
  intro x
  change _ = rho a (mirror s) (turn x) * child (tag (turn x)) b (mirror t) (turn x) ^ a
  rw [rho_mirror,tag_turn,child_mirror]

end SchrijverEulerianOrientations.Mix

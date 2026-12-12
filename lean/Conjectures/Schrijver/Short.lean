import Conjectures.Schrijver.MixPack

/-! Drop the duplicate high color at angle zero. On the high side its
action differs from low zero by the scalar D. -/
namespace SchrijverEulerianOrientations.Mix
open Five
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {a b k : ℕ} {u v : Rec}

def norm (u : Rec) : Rec :=
  if u.high then ⟨true,{u.q with a:=0},{u.p with a:=u.p.a+u.q.a}⟩ else u

def mult (u : Rec) := if u.high then D^u.q.a else 1

theorem mult_pos (u) : 0 < mult u := by unfold mult D; split <;> positivity

theorem norm_mem (h : valid a u) : norm u ∈ short a u.high := by
  obtain ⟨b,q,p⟩ := u
  cases b
  · exact (cover h).1
  let v : Rec := ⟨true,{q with a:=0},{p with a:=p.a+q.a}⟩
  have hv : valid a v := by simp [v,valid,size,sz] at *; omega
  obtain ⟨n,hn,hh⟩ := List.mem_flatMap.mp (cover hv).1
  obtain ⟨w,hw,hh⟩ := List.mem_flatMap.mp hh
  obtain ⟨r,hr,hr'⟩ := List.mem_map.mp hh
  have hw' : w.a = 0 := congrArg (fun s => s.q.a) hr'
  exact List.mem_flatMap.mpr ⟨n,hn,List.mem_flatMap.mpr ⟨w,
    List.mem_filter.mpr ⟨hw,by simp [hw']⟩,List.mem_map.mpr ⟨r,hr,hr'⟩⟩⟩

theorem high_norm (u) : (norm u).high = u.high := by unfold norm; split <;> simp_all
theorem pure_norm (u) : exactLow (norm u) = exactLow u := by
  cases u; simp [norm,exactLow]; split <;> simp_all

theorem val_norm (u x) : val (norm u) x = mult u * val u x := by
  have he : ∀ i, big i 0 = D * cross 0 i := by decide +kernel
  obtain ⟨b,q,p⟩ := u
  cases b <;> cases x <;> simp [norm,val,mult,hiVal,fw,pw,pow_add,he,mul_pow] <;> ring

def scale (k : ℕ) (p : Pins) : Pins := ⟨k*p.a,k*p.b,k*p.c,k*p.d,k*p.e⟩
theorem peak_scale (k p) : peak (scale k p) = k*peak p := by
  have hm (a b : ℕ) : max (k*a) (k*b) = k*max a b := by
    rcases le_total a b with h|h
    · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left k h)]
    rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left k h)]
  simp only [scale,peak,hm]
theorem idx_scale (hk : 0 < k) (p h) : idx (scale k p) h = idx p h := by
  simp only [idx,peak_scale]
  simp only [scale,Nat.mul_assoc,Nat.mul_div_mul_left _ _ hk, Nat.zero_mul, Nat.zero_div]

theorem lo_scale (hk : 0 < k) (hu : u.high) (hv : v.high)
    (he : ∀ x, val v x = k*val u x) (a) : lo a v = k*lo a u := by
  have hw (i) := he (.inr i)
  simp only [val,hu,hv,ite_true] at hw
  have hh : vector v = scale k (vector u) := by
    simp [vector,hv,hu,scale,hw]
  simp only [lo,hh,hv,hu,ite_true]
  by_cases ha : a=0
  · simp [ha,size,scale]; ring
  have hm (i) : mant a v i = mant a u i := by
    delta mant
    rw [ite_eq_left hu,ite_eq_left hv]
  rw [ite_eq_right ha,ite_eq_right ha,idx_scale hk,peak_scale,hm]; ring

theorem price_norm (u a) : lo a (norm u) = mult u * lo a u := by
  by_cases hh : u.high
  · exact lo_scale (mult_pos _) hh (by rw [high_norm,hh]) (val_norm _) _
  simp [norm,mult,hh]

theorem up_norm (u x a) : up a (step (norm u) x) = mult u * up a (step u x) := by
  by_cases hh : u.high
  · have h1 : (step (norm u) x).high := by cases x <;> simp [step,high_norm,hh]
    have h2 : (step u x).high := by cases x <;> simp [step,hh]
    simp only [up,exactLow,h1,h2,Bool.not_true,Bool.false_and,Bool.false_eq_true,
      and_false,ite_false]
    apply lo_scale (mult_pos _) h2 h1
    intro i
    rw [update,update,val_norm,mul_assoc]
  simp [norm,mult,hh]

theorem ceil_scale (hk : 0 < k) (n d : ℕ) : ceil (k*n) (k*d) = ceil n d := by
  by_cases hd : d=0
  · simp [hd,ceil]
  unfold ceil
  rw [← Nat.mul_add]
  let q := (n+d-1)/d
  have hb : q*d ≤ n+d-1 := Nat.div_mul_le_self _ _
  have ht : n+d-1 < (q+1)*d := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ (show 0<d by omega)
  apply Nat.div_eq_of_lt_le
  · have := Nat.mul_lt_mul_of_pos_left (show q*d < n+d by omega) hk
    rw [Nat.mul_left_comm q k]; omega
  · have := Nat.mul_le_mul_left k (show n+d ≤ (q+1)*d by omega)
    have hp := Nat.mul_pos hk (show 0<n+d by omega)
    rw [Nat.mul_left_comm (q+1) k]; omega

theorem src_norm (u a x) : rho a (norm u) x = rho a u x := by
  unfold rho
  rw [val_norm,high_norm,price_norm]
  simp only [Nat.mul_assoc]
  exact ceil_scale (mult_pos _) _ _

theorem child_norm (u b h x) : child h b (norm u) x = child h b u x := by
  unfold child
  rw [nextUp_eq,nextUp_eq,up_norm,price_norm,Nat.mul_left_comm T,Nat.mul_left_comm (units h)]
  exact ceil_scale (mult_pos _) _ _

theorem source_norm (u a) : source a (norm u) = source a u := by
  by_cases hh : u.high
  · have he (i) := src_norm u a (.inr i)
    simp only [rho,val,high_norm,hh,ite_true] at he
    simp only [source,vector,high_norm,hh,ite_true,he]
  simp [norm,hh]

theorem safe_norm (hs : Safe a (norm u)) : Safe a u := by
  refine ⟨by rw [← source_norm u]; exact hs.1,?_⟩
  intro x
  have hh := hs.2 x
  unfold SafeAt at hh ⊢
  rw [nextUp_eq]
  rw [nextUp_eq,val_norm,high_norm,src_norm,price_norm,up_norm,child_norm] at hh
  refine ⟨?_,?_,hh.2.2⟩
  · apply Nat.le_of_mul_le_mul_left _ (mult_pos u)
    convert hh.1 using 1 <;> ring
  · apply Nat.le_of_mul_le_mul_left _ (mult_pos u)
    convert hh.2.1 using 1 <;> ring

theorem row_norm (h : Row a b (norm u) (norm v)) : Row a b u v := by
  simpa only [Row,source_norm,high_norm,target,child_norm] using h

end SchrijverEulerianOrientations.Mix

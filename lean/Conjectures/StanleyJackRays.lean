import Conjectures.StanleyJackTwins

/-! Residue formula for a pair at a third point, outside the pair. -/

namespace StanleyJackNearPieri.Exchange.Twin
open Three (Good natPoly interaction)
noncomputable section

namespace Pair

variable (A : Pair)

def ray (t : Q) : Q := interaction (α-1) A.h A.u (t+A.w) *
  interaction (α-1) A.k A.v (t+A.v)

private theorem convertRay (t b h : Q) :
    interaction b h (b+h) (t+(b+h)) = 1+b*h/((t+(b+h))*t) ∨ (t+(b+h))*t = 0 := by
  by_cases hn : (t+(b+h))*t = 0
  · exact Or.inr hn
  left
  unfold interaction
  rw [add_sub_cancel_right,show (1:Q) = (t+(b+h))*t/((t+(b+h))*t) from (div_self hn).symm,
    ← add_div]
  congr 1
  ring

private theorem closeEq (t : Q) (ht : Good t) :
    A.info.d * (A.close/t + A.far/(t+A.r)) =
      (A.info.y*(t+A.r)-A.info.x)/(t*(t+A.r)) := by
  rw [← A.right.1, ← A.right.2]
  have h := ht.ne
  have h' := (ht.add A.gr).ne
  field_simp
  ring

private theorem innerEq (t : Q) (ht : Good t) :
    A.info.d * (A.outer/(t+A.w)+A.inner/(t+A.v)) =
      (A.info.y*(t+A.v)+A.info.z)/((t+A.w)*(t+A.v)) := by
  rw [← A.left.1,← A.left.2]
  have h := (ht.add A.gw).ne
  have h' : t+A.v ≠ 0 := (ht.add A.hv).ne
  field_simp
  unfold w l
  ring

private theorem regroup (D Y X Z r w v t H : Q)
    (hy : Y*w = H*D + X + Z) :
    (Y*(t+r)-X)*((t+w)*(t+v))-(Y*(t+v)+Z)*(t*(t+r)) =
      H*D*(t+r)*(t+v) + X*(r-w)*(t+v) + Z*v*(t+r) := by
  linear_combination (t+r)*(t+v)*hy

private theorem partialAux (t : Q) :
    (A.info.y*(t+A.r)-A.info.x)*((t+A.w)*(t+A.v)) -
        (A.info.y*(t+A.v)+A.info.z)*(t*(t+A.r)) =
    A.info.d*(A.h*(t+A.v)*t + A.k*(t+A.w)*(t+A.r)+(α-1)*A.h*A.k) := by
  rw [regroup A.info.d A.info.y A.info.x A.info.z A.r A.w A.v t A.info.h
    (by dsimp only [info]; ring),show A.r-A.w = -A.u by unfold r w; ring]
  have he (b h k g : Q) (u v : Q)
      (hu : u = b+h) (hv : v = b+k) :
      let r := g+v
      let w := u+g+v
      (h+k)*g*(t+r)*(t+v) - h*(g+k)*(g+b)*(t+v) + k*(g+h)*(g+b)*(t+r) =
      g*(h*(t+v)*t+k*(t+w)*(t+r)+b*h*k) := by
    dsimp only
    rw [hu,hv]; ring
  have hh := he (α-1) A.h A.k A.g A.u A.v rfl rfl
  dsimp only at hh
  dsimp only [info]
  unfold r w
  linear_combination A.u*A.v*(A.u+A.g+A.v)*hh

private theorem combine (t d v r w b h k Y X Z : Q)
    (ht : t ≠ 0) (hv : t+v ≠ 0) (hr : t+r ≠ 0) (hw : t+w ≠ 0)
    (he : (Y*(t+r)-X)*((t+w)*(t+v))-(Y*(t+v)+Z)*(t*(t+r)) =
        d*(h*(t+v)*t+k*(t+w)*(t+r)+b*h*k)) :
    d*((1+b*h/((t+w)*(t+r)))*(1+b*k/((t+v)*t))) =
      d + b*((Y*(t+r)-X)/(t*(t+r))-(Y*(t+v)+Z)/((t+w)*(t+v))) := by
  have hs : (Y*(t+r)-X)/(t*(t+r))-(Y*(t+v)+Z)/((t+w)*(t+v)) =
      (d*(h*(t+v)*t+k*(t+w)*(t+r)+b*h*k))/(t*(t+r)*((t+w)*(t+v))) := by
    rw [← he]
    field_simp
  rw [hs]
  field_simp
  ring

theorem ray_eq {t : Q} (ht : Good t) :
    A.ray t = 1+(α-1)*((A.close/t+A.far/(t+A.r))-
      (A.outer/(t+A.w)+A.inner/(t+A.v))) := by
  have hw : t+A.r+(α-1+A.h) = t+A.w := by unfold r w u; ring
  have ho := convertRay (t+A.r) (α-1) A.h
  rw [hw] at ho
  have hr := (ht.add A.gr).ne
  have hv := (ht.add A.hv).ne
  have hn := (ht.add A.gw).ne
  apply mul_left_cancel₀ A.nd
  rw [ray,u,v,ho.resolve_right (mul_ne_zero hn hr),
    (convertRay t (α-1) A.k).resolve_right (mul_ne_zero hv ht.ne),
    ← show A.v = α-1+A.k by rfl,mul_add A.info.d 1,mul_one,mul_left_comm A.info.d (α-1),mul_sub A.info.d,
    A.closeEq t ht,A.innerEq t ht]
  exact combine _ _ _ _ _ _ _ _ _ _ _ ht.ne hv hr hn (A.partialAux t)

end Pair

end
end StanleyJackNearPieri.Exchange.Twin

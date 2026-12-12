import Conjectures.StanleyJackThree
import Mathlib.Tactic.Convert
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Subsemiring.Basic

/-!
# A subtraction-free certificate for the three-column kernel

Membership in *any* subsemiring containing the inputs stands for
coefficientwise positivity (take the image of the natural polynomials).
No order on the ambient ring is used.

The cross pairs in gap coordinates are g(g+u+v). Write e = g+u+k.
Then the factors of a ray are (g+b)e and g'u+(g'+b)(g'+l).
Split b² = 1 - 2α + α². The two long rays pay for the constant part,
up to an error paid for by the linear term. Each of the four short rays
contributes a factor α from *both* of its incident edges.
-/

namespace StanleyJackNearPieri.Three

variable {R : Type*} [CommRing R] (S : Subsemiring R)

private def pair (g u v : R) := g*(g+u+v)

private theorem prodDiff {a b c d : R} (ha : a-b ∈ S) (hc : c-d ∈ S)
    (hb : b ∈ S) (hd : d ∈ S) : a*c - b*d ∈ S := by
  rw [show a*c - b*d = (a-b)*((c-d)+d) + b*(c-d) by ring]
  exact S.add_mem (S.mul_mem ha (S.add_mem hc hd)) (S.mul_mem hb hc)

private theorem factors (b k l u v w g f P T : R) (hv : v = b+k) (hw : w = b+l)
    (hp : P = pair g u v) (ht : T = pair f u w) :
    shiftPair b k u P = (g+b)*(g+u+k) ∧
    tilt b l T = f*u+(f+b)*(f+l) := by
  rw [hp, ht, hv, hw]
  unfold shiftPair tilt pair
  constructor <;> ring

private theorem shortRay (a b h k l u v w g f P Q T : R)
    (ha : a ∈ S) (hh : h ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hg : g ∈ S) (hf : f ∈ S) (hq : Q ∈ S)
    (eg : g+b-a ∈ S) (ef : f+b-a ∈ S)
    (ev : v = b+k) (ew : w = b+l)
    (hp : P = pair g u v) (ht : T = pair f u w) :
    ray b h k l u v w P Q T -
      a^2*(h*k*l)*(v*w)*(g+u+k)*Q ∈ S := by
  obtain ⟨eq₁,eq₂⟩ := factors b k l u v w g f P T ev ew hp ht
  have he := S.add_mem (S.add_mem hg hu) hk
  have h₁ : shiftPair b k u P - a*(g+u+k) ∈ S := by
    rw [eq₁, ← sub_mul]
    exact S.mul_mem eg he
  have h₂ : tilt b l T - a*l ∈ S := by
    rw [eq₂, show f*u+(f+b)*(f+l)-a*l = f*u+(f+b-a)*(f+l)+a*f by ring]
    exact S.add_mem (S.add_mem (S.mul_mem hf hu)
      (S.mul_mem ef (S.add_mem hf hl))) (S.mul_mem ha hf)
  have hc := prodDiff S h₁ h₂ (S.mul_mem ha he) (S.mul_mem ha hl)
  convert S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem hh hk) hv) hw)
    (S.mul_mem hc hq) using 1
  unfold ray
  ring

private theorem longRay (b h k l u v w g f P Q T : R)
    (hh : h ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hg : g ∈ S) (hf : f ∈ S) (hq : Q ∈ S)
    (eg : g+b-l ∈ S) (ef : f-1 ∈ S) (eb : f+b ∈ S)
    (ev : v = b+k) (ew : w = b+l)
    (hp : P = pair g u v) (ht : T = pair f u w) :
    ray b h k l u v w P Q T -
      (h*k*l)*(u*v*w)*(g+u+k)*Q ∈ S := by
  obtain ⟨eq₁,eq₂⟩ := factors b k l u v w g f P T ev ew hp ht
  have he := S.add_mem (S.add_mem hg hu) hk
  have h₁ : shiftPair b k u P - l*(g+u+k) ∈ S := by
    rw [eq₁, ← sub_mul]
    exact S.mul_mem eg he
  have h₂ : tilt b l T - u ∈ S := by
    rw [eq₂, show f*u+(f+b)*(f+l)-u = (f-1)*u+(f+b)*(f+l) by ring]
    exact S.add_mem (S.mul_mem ef hu) (S.mul_mem eb (S.add_mem hf hl))
  have hc := prodDiff S h₁ h₂ (S.mul_mem hl he) hu
  convert S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem hh hk) hv) hw)
    (S.mul_mem hc hq) using 1
  unfold ray
  ring

/-- After taking out the common hkl uvw, account for 1-2α. -/
private theorem longBalance (a M u v w g f G P Q T e : R)
    (ha : a ∈ S) (hm : M ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hg : g ∈ S) (hf : f ∈ S) (hr : g-1 ∈ S) (hs : f-1 ∈ S)
    (eg : G = g+f+v) (hp : P = pair g u v) (hq : Q = pair f v w)
    (ht : T = pair G u w) (ee : e-1 = M+a+(g-1)+(f-1))
    (es : e-1 = G+u+w-a) :
    e*(P+Q) - (1-2*a)*cost M u v w P Q T ∈ S := by
  have hj : G ∈ S := by rw [eg]; repeat' first | assumption | apply S.add_mem
  have ht' : T ∈ S := by rw [ht]; unfold pair; repeat' first | assumption | apply S.add_mem | apply S.mul_mem
  have hd : P+Q-G-(u+v+w) ∈ S := by
    rw [hp, hq, eg]
    unfold pair
    rw [show g*(g+u+v)+f*(f+v+w)-(g+f+v)-(u+v+w) =
      (g-1)*(g+u+v)+(f-1)*(f+v+w) by ring]
    repeat' first | assumption | apply S.add_mem | apply S.mul_mem
  have hc : cost M u v w P Q T - G ∈ S := by
    unfold cost
    rw [show P+Q+T+M*(u+v+w)-G = (P+Q-G-(u+v+w))+(u+v+w)+T+M*(u+v+w) by ring]
    repeat' first | assumption | apply S.add_mem | apply S.mul_mem
  have hc' : cost M u v w P Q T ∈ S := by
    simpa only [sub_add_cancel] using S.add_mem hc hj
  have he : e-1 ∈ S := by rw [ee]; repeat' first | assumption | apply S.add_mem
  have he' : e-1-M ∈ S := by
    rw [ee, show M+a+(g-1)+(f-1)-M = a+(g-1)+(f-1) by ring]
    repeat' first | assumption | apply S.add_mem
  have hid : (e-1)*G = T-a*G := by rw [es, ht]; unfold pair; ring
  convert S.add_mem (S.add_mem (S.mul_mem he hd)
    (S.mul_mem he' (S.add_mem (S.add_mem hu hv) hw)))
    (S.mul_mem ha (S.add_mem hc' hc)) using 1
  unfold cost
  linear_combination hid

/-- The extra contribution of the two short rays from the middle
group covers the part M(u+v+w) of the cost. -/
private theorem shortBalance (M u v w g f G P Q T : R)
    (hm : M ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hg : g ∈ S) (hf : f ∈ S) (eg : G = g+f+v) (ht : T = pair G u w) :
    (v*w)*u*Q + (v*u)*w*P + (u*w)*(v+M+g+f)*T -
      (u*v*w)*cost M u v w P Q T ∈ S := by
  have ht' : T ∈ S := by rw [ht, eg]; unfold pair; repeat' first | assumption | apply S.add_mem | apply S.mul_mem
  have hd : T-v*(u+v+w) ∈ S := by
    rw [ht, eg]
    unfold pair
    rw [show (g+f+v)*(g+f+v+u+w)-v*(u+v+w) =
      (g+f)*(g+f+v+u+w)+v*(g+f) by ring]
    repeat' first | assumption | apply S.add_mem | apply S.mul_mem
  convert S.mul_mem (S.mul_mem hu hw)
    (S.add_mem (S.mul_mem hm hd) (S.mul_mem (S.add_mem hg hf) ht')) using 1
  unfold cost
  ring

set_option maxHeartbeats 1200000 in
private theorem balance (a b h k l u v w g f G P Q T M : R)
    (ha : a ∈ S) (hh : h ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hg : g ∈ S) (hf : f ∈ S) (hr : g-1 ∈ S) (hs : f-1 ∈ S)
    (eb : b = a-1) (eu : u = b+h) (ev : v = b+k) (ew : w = b+l)
    (eg : G = g+f+v) (hp : P = pair g u v) (hq : Q = pair f v w)
    (ht : T = pair G u w) (em : M = b+h+k+l) :
    core b h k l u v w P Q T ∈ S := by
  have hj : G ∈ S := by rw [eg]; repeat' first | assumption | apply S.add_mem
  have hm : M ∈ S := by rw [em, ← eu]; repeat' first | assumption | apply S.add_mem
  have hp' : P ∈ S := by rw [hp]; unfold pair; repeat' first | assumption | apply S.add_mem | apply S.mul_mem
  have hq' : Q ∈ S := by rw [hq]; unfold pair; repeat' first | assumption | apply S.add_mem | apply S.mul_mem
  have ht' : T ∈ S := by rw [ht]; unfold pair; repeat' first | assumption | apply S.add_mem | apply S.mul_mem
  have hp₂ : P = pair g v u := by rw [hp]; unfold pair; ring
  have hq₂ : Q = pair f w v := by rw [hq]; unfold pair; ring
  have ht₂ : T = pair G w u := by rw [ht]; unfold pair; ring
  have er : g+b-a ∈ S := by rw [eb, show g+(a-1)-a=g-1 by ring]; exact hr
  have es : f+b-a ∈ S := by rw [eb, show f+(a-1)-a=f-1 by ring]; exact hs
  have et : G+b-a ∈ S := by
    rw [eg, eb, show g+f+v+(a-1)-a=g-1+f+v by ring]; repeat' first | assumption | apply S.add_mem
  have ex : G+b-k ∈ S := by
    rw [eg, ev, eb, show g+f+(a-1+k)+(a-1)-k=(g-1)+(f-1)+a+a by ring]; repeat' first | assumption | apply S.add_mem
  have e₁ : g+b ∈ S := by simpa only [sub_add_cancel] using S.add_mem er ha
  have e₂ : f+b ∈ S := by simpa only [sub_add_cancel] using S.add_mem es ha
  have r₁ := shortRay S a b h k l u v w g G P Q T ha hh hk hl hu hv hw
    hg hj hq' er et ev ew hp ht
  have r₂ := longRay S b h l k u w v G g T Q P hh hl hk hu hw hv
    hj hg hq' ex hr e₁ ew ev ht hp
  have r₃ := shortRay S a b k l h v w u f g Q T P ha hk hl hh hv hw hu
    hf hg ht' es er ew eu hq hp₂
  have r₄ := shortRay S a b k h l v u w g f P T Q ha hk hh hl hv hu hw
    hg hf ht' er es eu ew hp₂ hq
  have r₅ := longRay S b l h k w u v G f T P Q hl hh hk hw hu hv
    hj hf hp' ex hs e₂ eu ev ht₂ hq₂
  have r₆ := shortRay S a b l k h w v u f G Q P T ha hl hk hh hw hv hu
    hf hj hp' es et ev eu hq₂ ht₂
  have lb := longBalance S a M u v w g f G P Q T (G+u+l) ha hm hu hv hw hg hf hr hs
    eg hp hq ht (by rw [eg, em, eu, ev, eb]; ring) (by rw [ew, eb]; ring)
  have sb := shortBalance S M u v w g f G P Q T hm hu hv hw hg hf eg ht
  have el : G+w+h = G+u+l := by rw [eu, ew]; ring
  have emid : v+M+g+f = (f+v+l)+(g+v+h) := by rw [em, ev]; ring
  rw [el] at r₅
  rw [emid] at sb
  have hx : (v*w)*(g+k)*Q + (v*u)*(f+k)*P ∈ S := by repeat' first | assumption | apply S.add_mem | apply S.mul_mem
  have hy : a^2*(h*k*l) ∈ S := S.mul_mem (S.pow_mem ha 2) (S.mul_mem (S.mul_mem hh hk) hl)
  have hz : (h*k*l)*(u*v*w) ∈ S := by repeat' first | assumption | apply S.mul_mem
  convert S.add_mem
    (S.add_mem (S.add_mem (S.add_mem r₁ r₂) (S.add_mem r₃ r₄)) (S.add_mem r₅ r₆))
    (S.add_mem (S.mul_mem hz lb) (S.mul_mem hy (S.add_mem sb hx))) using 1
  unfold core
  rw [← em, show b^2 = 1-2*a+a^2 by rw [eb]; ring]
  ring

/-- K₃ belongs to every subsemiring containing the Jack parameter,
the three excess heights and the two excess gaps. -/
theorem core_mem (a i j n r s : R) (ha : a ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hn : n ∈ S) (hr : r ∈ S) (hs : s ∈ S) :
    let b := a-1
    let h := i+1
    let k := j+1
    let l := n+1
    let u := b+h
    let v := b+k
    let w := b+l
    let x := 1+r+v
    let y := 1+s+w
    core b h k l u v w (crossPair x u v) (crossPair y v w)
      (crossPair (-(x+y)) w u) ∈ S := by
  dsimp only
  apply balance S a (a-1) (i+1) (j+1) (n+1) _ _ _ (1+r) (1+s)
    (1+r+(1+s)+(a-1+(j+1))) _ _ _ (a-1+(i+1)+(j+1)+(n+1))
  · exact ha
  · exact S.add_mem hi S.one_mem
  · exact S.add_mem hj S.one_mem
  · exact S.add_mem hn S.one_mem
  · rw [show a-1+(i+1) = a+i by ring]; exact S.add_mem ha hi
  · rw [show a-1+(j+1) = a+j by ring]; exact S.add_mem ha hj
  · rw [show a-1+(n+1) = a+n by ring]; exact S.add_mem ha hn
  · exact S.add_mem S.one_mem hr
  · exact S.add_mem S.one_mem hs
  · simpa only [add_sub_cancel_left] using hr
  · simpa only [add_sub_cancel_left] using hs
  all_goals first | rfl | (unfold crossPair pair; ring)

/-- Cleared form, with no division by the Vandermonde or positivity
inference from such division. -/
theorem threeColumnIdentity (a i j n r s : R) (ha : a ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hn : n ∈ S) (hr : r ∈ S) (hs : s ∈ S) :
    let x := 1+r+(a-1+(j+1))
    let y := 1+s+(a-1+(n+1))
    ∃ K ∈ S, cleared (a-1) (i+1) (j+1) (n+1) x y = x*y*(-(x+y))*K := by
  exact ⟨_, core_mem S a i j n r s ha hi hj hn hr hs, clear_eq ..⟩

end StanleyJackNearPieri.Three

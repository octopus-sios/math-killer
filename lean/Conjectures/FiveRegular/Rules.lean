import Conjectures.FiveRegular.Closure
import Conjectures.FiveRegular.Prefixes
import Conjectures.FiveRegular.Exposure

/-! Final comparisons: the product must contain one of the indicated
target masks, which must in turn yield a base template. -/
namespace FiveRegular

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def targets5 : Targets :=
  [(1,[0,1,2,3,4],1)]

theorem targets5_ok : targetOK 5 targets5 := by decide +kernel

def targets6 : Targets :=
  [(1590,[0,4,5,1,2,3],32256),
   (32256,[0,1,2,3,4,5],32256),
   (30774,[0,3,1,2,4,5],8112),
   (11803,[0,5,1,2,3,4],8112),
   (8112,[0,1,2,3,4,5],8112),
   (26502,[0,2,1,3,4,5],8112),
   (12715,[0,3,1,4,2,5],8112)]

theorem targets6_ok : targetOK 6 targets6 := by decide +kernel

def targets7 : Targets :=
  [(57820,[1,2,3,0,4,5,6],4186112),
   (523712,[4,5,6,0,1,2,3],267829248),
   (1057014168,[1,2,3,0,4,5,6],267829248),
   (13556214976,[0,1,6,2,3,4,5],267829248),
   (1007081856,[0,1,4,2,3,5,6],267829248),
   (5512915987,[0,3,6,1,2,4,5],1056973242),
   (15737053388,[1,2,3,0,6,4,5],267829248),
   (1077977419,[1,4,6,0,2,3,5],4186112),
   (1006749059,[1,5,6,0,4,2,3],267829248),
   (1056972868,[0,5,6,4,1,2,3],4186112),
   (858839064,[0,2,4,1,3,5,6],267829248),
   (3734556,[4,5,6,0,2,1,3],267829248),
   (15737053395,[0,2,3,1,6,4,5],1056973242),
   (4186112,[0,1,2,3,4,5,6],4186112),
   (3677632,[0,1,3,2,4,5,6],4186112),
   (7694147584,[0,1,2,3,6,4,5],267829248),
   (1019615256,[0,2,3,1,4,5,6],267829248),
   (1069622336,[4,0,1,2,3,5,6],12632574)]

theorem targets7_ok : targetOK 7 targets7 := by decide +kernel

theorem rule556 : Rule 5 5 6 :=
  buildRule rfl exposeL52 exposeR52 ok556 targets6_ok
    (by decide +kernel)

theorem rule655 : Rule 6 5 5 :=
  buildRule rfl exposeL63 exposeR53 ok655 targets5_ok
    (by decide +kernel)

theorem rule657 : Rule 6 5 7 :=
  buildRule rfl exposeL62 exposeR52 ok657 targets7_ok
    (by decide +kernel)

theorem rule666 : Rule 6 6 6 :=
  buildRule rfl exposeL63 exposeR63 ok666 targets6_ok
    (by decide +kernel)

theorem rule756 : Rule 7 5 6 :=
  buildRule rfl exposeL73 exposeR53 ok756 targets6_ok
    (by decide +kernel)

theorem rule765 : Rule 7 6 5 :=
  buildRule rfl exposeL74 exposeR64 ok765 targets5_ok
    (by decide +kernel)

theorem rule767 : Rule 7 6 7 :=
  buildRule rfl exposeL73 exposeR63 ok767 targets7_ok
    (by decide +kernel)

theorem rule776 : Rule 7 7 6 :=
  buildRule rfl exposeL74 exposeR74 ok776 targets6_ok
    (by decide +kernel)

theorem width_rule (i j k : ℕ) (hji : j ≤ i) (hi : 5 ≤ i) (hi' : i ≤ 7)
    (hj : 5 ≤ j) (hj' : j ≤ 7) (hk : 5 ≤ k) (hk' : k ≤ 7) (he : (i+j-k)%2 = 0) :
    Rule i j k := by
  have I : i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have J : j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have K : k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases I with rfl|rfl|rfl <;> rcases J with rfl|rfl|rfl <;> rcases K with rfl|rfl|rfl <;>
    first | omega | exact @rule556 | exact @rule655 | exact @rule657 | exact @rule666 |
      exact @rule756 | exact @rule765 | exact @rule767 | exact @rule776

end FiveRegular

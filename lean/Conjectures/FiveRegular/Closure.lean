import Conjectures.FiveRegular.Dictionary
import Conjectures.FiveRegular.Arrange
import Conjectures.FiveRegular.Matrix

namespace FiveRegular
open List

/-- A listing of the boundary, up to arbitrary reordering, on which a
whole template is attainable. -/
def Wins {E : Type} (Q : Language E) (l : List E) :=
  ∃ x, x.Perm l ∧ ∃ a ∈ base l.length, Fits Q x (dict l.length) a

/-- Interface with the graph proof. There are exactly the edges d in
common; gluing partial colourings is legal in every compatible order. -/
def Link {E : Type} (A B C : Language E) (u v w d : List E) : Prop :=
  d.Nodup ∧ d ⊆ u ∧ d ⊆ v ∧
  ∀ (g x y : List E), g.Perm d → (g ++ x).Perm u → (g ++ y).Perm v →
    (x ++ y).Perm w ∧ Join A B C g x y

def Rule (i j k : ℕ) : Prop :=
  ∀ {E : Type} {A B C : Language E} {u v w d : List E},
  Stable A → Stable B → Stable C → Link A B C u v w d →
  u.length = i → v.length = j → w.length = k → d.length = (i+j-k)/2 →
    Wins A u → Wins B v → Wins C w

abbrev Targets := List (ℕ × Word × ℕ)

def targetOK (k : ℕ) (ts : Targets) :=
  ts.all fun (a,p,b) => permOK p (range k) && (base k).contains b && turns (dict k) a p b

def dominates (ts : Targets) (val : ℕ) :=
  ts.any fun t => t.1 &&& val == t.1

def closes (as bs : Masks) (ts : Targets) (t : Table) :=
  as.all fun a => bs.all fun b => dominates ts (mult (mat t) a b)

theorem buildRule {i j k m r : ℕ} {as bs : Masks} {ts : Targets} {t : Table}
    (hm : (i+j-k)/2 = m)
    (left : Arrange (dict i) i m false (base i) as)
    (right : Arrange (dict j) j m true (base j) bs)
    (pok : tableOK m r (dict i) (dict j) (dict k) t)
    (tok : targetOK k ts)
    (done : closes as bs ts t) : Rule i j k := by
  rintro E A B C u v w d sa sb sc ⟨hd,du,dv,link⟩ hu hv hw hd'
    ⟨u',pu,a,ha,fa⟩ ⟨v',pv,b,hb,fb⟩
  rw [hu] at ha fa
  rw [hv] at hb fb
  obtain ⟨g,x,hg,_,hx,a',ha',fa'⟩ := left sa u' d (pu.length_eq.trans hu)
    (hd'.trans hm) hd (fun _ h => pu.mem_iff.mpr (du h)) a ha fa
  have lg := hg.length_eq.trans (hd'.trans hm)
  obtain ⟨g',y,_,he,hy,b',hb',fb'⟩ := right sb v' g (pv.length_eq.trans hv)
    lg (hg.nodup_iff.mpr hd) (fun _ h => pv.mem_iff.mpr (dv (hg.mem_iff.mp h))) b hb fb
  obtain rfl := he rfl
  obtain ⟨pw,jw⟩ := link _ _ _ hg (hx.trans pu) (hy.trans pv)
  have f := mult_sound sa sb jw lg pok fa' fb'
  obtain ⟨⟨a₀,p,b₀⟩,ht,hsub⟩ := any_eq_true.mp (all_eq_true.mp
    (all_eq_true.mp done a' ha') b' hb')
  have ht' := all_eq_true.mp tok (a₀,p,b₀) ht
  simp only [Bool.and_eq_true, contains_iff_mem] at ht'
  unfold Wins
  rw [hw]
  exact ⟨_,(full_pick (permOK_sound ht'.1.1) (pw.length_eq.trans hw)).trans pw,
    b₀, ht'.1.2, turns_sound sc (f.mono (eq_of_beq hsub)) ht'.2⟩

end FiveRegular

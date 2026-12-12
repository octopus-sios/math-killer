import Conjectures.Alspach.Est
import Conjectures.Alspach.Entropy

/-! Running both exposures with the separated tolerances. -/
open Finset
open scoped Classical
noncomputable section
namespace Alspach

variable {I V : Type*} [Fintype I] [Fintype V] {e : I → V → V → Prop} {W : Finset V}
    {i : I} {x y : V} {E : Finset (I ⊕ V)}


local instance (priority := 2000) : DecidableEq (I ⊕ V) := Classical.typeDecidableEq _

variable {d N b : ℕ} {l : ℝ} {D : Finset (Finset (I ⊕ V))}

lemma sample_ready (h : Factors e) (di : Fintype.card I = d) (nv : Fintype.card V = N)
    (dn : 2*d ≤ N) (nd : N ≤ 4*d) (q : Far d l) :
    ∃ B, Balanced e B (errAt d l 43+32+N*(1/l^44)) ∧
      errAt d l 43+32+N*(1/l^44) ≤ errAt d l 42 / 2 := by
  have pl := q.pos
  have pd := q.dp
  have ne : 0 < N := by
    have d1 : 1 ≤ d := by exact_mod_cast pd
    omega
  have np : 0 < (N:ℝ) := by positivity
  have lo : 2*(d:ℝ) ≤ N := by exact_mod_cast dn
  have hi : (N:ℝ) ≤ 4*d := by exact_mod_cast nd
  have tiny : 2/(N:ℝ) ≤ 1/l^44 / 4 := by
    have big := q.big (by decide : 44 < 300)
    rw [errAt,le_div_iff₀ (by positivity)] at big
    field_simp
    linarith
  have fee0 := q.poly (x := 1/l^44/4096) (y := errAt d l 43) (by
    have e : errAt d l 43 * (1/l^44) = errAt d l 87 := q.scaled 43 44
    linarith [q.ep 87])
  have paid : (N+1:ℝ) * ((d+(N:ℝ))*2*fee (1/l^44/4096) (errAt d l 43)) < 1 := by
    rw [← mul_assoc]
    apply lt_of_le_of_lt _ fee0
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  obtain ⟨B,hB⟩ := balance h di nv dn ne (by positivity)
    (by linarith) ((div_le_one (by positivity)).mpr (one_le_pow₀ q.one)) tiny paid
  refine ⟨B,hB,?_⟩
  have eq : d*(1/l^44) = errAt d l 44 := by simp [errAt,div_eq_mul_inv]
  linarith [mul_le_mul_of_nonneg_right hi (show 0 ≤ 1/l^44 by positivity),
    q.sep (by decide : 42 < 43),q.sep (by decide : 42 < 44),q.big (by decide : 42 < 300)]

def Covers (e : I → V → V → Prop) (W : Finset V) (b : ℕ) (d l : ℝ)
    (D : Finset (Finset (I ⊕ V))) :=
  ∀ t ∈ seeds I V b, (1/(100*d))*#(family e W t) ≤
    (#(D ∩ family e W t):ℝ) + 10*errAt d l 2

set_option maxHeartbeats 800000 in
lemma prepare (h : Factors e) (di : Fintype.card I = d) (nv : Fintype.card V = N)
    (dn : 2*d ≤ N) (nd : N ≤ 4*d) (q : Far d l) (sb : (b:ℝ) ≤ errAt d l 8) :
    ∃ (W B : Finset V) (p : V → I) (D : Finset (Finset (I ⊕ V))),
      Balanced e W (errAt d l 43+32+N*(1/l^44)) ∧ B ⊆ W ∧ Active e B p ∧
      ((d:ℝ) - #(B.image p)) ≤ errAt d l 10 ∧ D ⊆ triples e W ∧
      Covers e W b d l D ∧ ∀ X Y, #(rect D X Y) ≤ #(hits B p X Y) := by
  have dp := q.dp
  have d1 : 1 ≤ d := by exact_mod_cast dp
  have ni : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨W,hw,small⟩ := sample_ready h di nv dn nd q
  have ca : #(nodes I W) = 3*d := by
    rw [nodes,card_disjSum,card_univ,hw.size,di]
    omega
  have x : (#(nodes I W):ℝ) = 3*d := by exact_mod_cast ca
  have lo : 2*(d:ℝ) ≤ N := by exact_mod_cast dn
  have hi : (N:ℝ) ≤ 4*d := by exact_mod_cast nd
  have cy := q.seed_cost I V (by rw [di]) (by rw [nv]; exact hi) sb
  have R : (d:ℝ) ≤ degreeTarget d N ∧ degreeTarget d N ≤ 2*d := by
    have pp : (0:ℝ) < N := by linarith
    rw [degreeTarget,le_div_iff₀ pp,div_le_iff₀ pp]
    constructor <;> nlinarith
  obtain ⟨M,ml,mh⟩ := q.stop_time
  have qs := q.params R.1 R.2 ml mh
  have paid := q.money x.le cy (by linarith [q.ep 11] : (M:ℝ) ≤ 8*d)
  have init : ∀ a ∈ nodes I W, |(deg (triples e W) a:ℝ)-degreeTarget d N| ≤ errAt d l 42 / 2 := by
    rintro (i|v) ha
    · rw [factor_deg,← di,← nv]
      exact (hw.row i).trans (by rwa [di])
    · have vw : v ∈ W := by simpa [nodes] using ha
      rw [point_deg h vw,← di,← nv]
      exact (hw.point v).trans (by rwa [di])
  obtain ⟨D,sub,dis,lost,good⟩ := pack_tests (system h W) qs
    (by linarith) init (seeds I V b) (family e W) (fun _ _ => filter_subset _ _) paid
  obtain ⟨B,bw,p,act,count,hits⟩ := read_match h sub dis
  obtain ⟨er,ec⟩ := q.errors ml mh
  refine ⟨W,B,p,D,hw,bw,act,?_,sub,?_,hits⟩
  · have c : (#D:ℝ) ≤ #(B.image p) := by exact_mod_cast count
    linarith [q.ep 10]
  · exact fun t ht => (good t ht).trans (add_le_add_right ec _)

end Alspach

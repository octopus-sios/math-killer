import Mathlib.Tactic.Tauto
import Conjectures.NbKResistance

/-! Local K₄ lower certificate and accumulation on separating bridges. -/

noncomputable section
namespace NbK
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Net
set_option linter.unusedSectionVars false
variable (G : Net V)

/-- A separating bridge, oriented from the s side toward the t side.
A 0-1 potential certifies the cut in the original graph. -/
def Bridge (s t a b : V) := b ∈ G.N a ∧ ∃ p : V → ℝ,
  p s = 1 ∧ p t = 0 ∧ p a = 1 ∧ p b = 0 ∧
  (∀ x, p x = 1 ∨ p x = 0) ∧
  ∀ x y, y ∈ G.N x → p x ≠ p y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem arcs_one {a b : V} (hab : b ∈ G.N a) (z : ℝ) :
    G.arcs (fun x y => if x = a ∧ y = b then z else 0) = z := by
  unfold arcs
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · simp [hab]
  · intro x _ hxa
    simp [hxa]

variable {G} {s t a b x y : V}
theorem Bridge.flow (hb : G.Bridge s t a b) {F : V → V → ℝ}
    (hs : G.Skew F) (hd : ∀ z, G.div F z = unitSupply s t z) : F a b = 1 := by
  obtain ⟨hab, p, ps, pt, pa, pb, _, he⟩ := hb
  have hh : G.arcs (fun x y => (p x - p y) * F x y) =
      G.arcs (fun x y => (if x = a ∧ y = b then F a b else 0) +
        (if x = b ∧ y = a then F a b else 0)) := by
    refine arcs_congr fun x y hy => ?_
    have hn : a ≠ b := by rintro rfl; linarith
    by_cases hxy : p x = p y
    · have h1 : ¬(x = a ∧ y = b) := by rintro ⟨rfl,rfl⟩; linarith
      have h2 : ¬(x = b ∧ y = a) := by rintro ⟨rfl,rfl⟩; linarith
      simp [h1, h2, hxy]
    rcases he x y hy hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [pa, pb, hn, hn.symm]
    · simp [pa, pb, hn, hn.symm, hs _ _ hab]
  have add (f g : V → V → ℝ) : G.arcs (fun i j => f i j + g i j) = G.arcs f + G.arcs g := by
    simp only [arcs, sum_add_distrib]
  rw [ibp hs p, add (fun i j => if i = a ∧ j = b then F a b else 0)
    (fun i j => if i = b ∧ j = a then F a b else 0), G.arcs_one hab, G.arcs_one (G.sym hab)] at hh
  simp only [hd, sum_unit, ps, pt] at hh
  linarith

theorem Bridge.move (hb : G.Bridge s t a b) (hx : x ∈ G.N s) (hy : y ∈ G.N t)
    (hxs : ¬((s = a ∧ x = b) ∨ (s = b ∧ x = a)))
    (hyt : ¬((t = a ∧ y = b) ∨ (t = b ∧ y = a))) : G.Bridge x y a b := by
  obtain ⟨hab, p, ps, pt, pa, pb, hv, he⟩ := hb
  have hx' : p s = p x := Classical.byContradiction fun hn => hxs (he s x hx hn)
  have hy' : p t = p y := Classical.byContradiction fun hn => hyt (he t y hy hn)
  exact ⟨hab, p, hx'.symm.trans ps, hy'.symm.trans pt, pa, pb, hv, he⟩

/-- Two ports a,b; internal vertices u,v; exterior neighbors l,r. -/
structure Tile (V : Type*) where
  a : V
  b : V
  u : V
  v : V
  l : V
  r : V

def Tile.body (p : Tile V) : Finset V := {p.a,p.b,p.u,p.v}

structure Good (G : Net V) (s t : V) (p : Tile V) : Prop where
  ab : p.a ≠ p.b
  au : p.a ≠ p.u
  av : p.a ≠ p.v
  bu : p.b ≠ p.u
  bv : p.b ≠ p.v
  uv : p.u ≠ p.v
  lo : p.l ∉ p.body
  ro : p.r ∉ p.body
  na : G.N p.a = {p.b,p.u,p.v,p.l}
  nb : G.N p.b = {p.a,p.u,p.v,p.r}
  nu : G.N p.u = {p.a,p.b,p.v}
  nv : G.N p.v = {p.a,p.b,p.u}
  left : G.Bridge s t p.l p.a
  right : G.Bridge s t p.b p.r

variable {p : Tile V}

theorem Good.move (hg : G.Good s t p) (hx : x ∈ G.N s) (hy : y ∈ G.N t)
    (hs : s ∉ p.body) (ht : t ∉ p.body) (hxo : x ∉ p.body) (hyo : y ∉ p.body) :
    G.Good x y p := by
  refine { hg with left := hg.left.move hx hy ?_ ?_, right := hg.right.move hx hy ?_ ?_ }
  all_goals simp only [Tile.body, mem_insert, mem_singleton] at hs ht hxo hyo
  all_goals tauto

/-- Scaled cost charged at just one end of every incident edge. -/
def charge (G : Net V) (F : V → V → ℝ) (x : V) :=
  (11 / 2 - 11 / G.d x) * ∑ y ∈ G.N x, F x y ^ 2

theorem charge_nn (h : G.Admissible) (F : V → V → ℝ) (x : V) : 0 ≤ G.charge F x := by
  unfold charge
  apply mul_nonneg _ (sum_nonneg fun _ _ => sq_nonneg _)
  have he : 11 / G.d x = 11 * (1 / G.d x) := by ring
  rw [he]
  linarith only [(inv_bounds h x).2]

theorem charge_total (G : Net V) {F : V → V → ℝ} (hs : G.Skew F) :
    (∑ x, G.charge F x) = 11 * G.energy F := by
  let f (x y : V) := (11 / 2 - 11 / G.d x) * F x y ^ 2
  have hh : G.arcs (fun x y => f x y + f y x) =
      G.arcs (fun x y => 11 * (G.r x y * F x y ^ 2)) := by
    refine arcs_congr fun x y hy => ?_
    unfold f r
    rw [hs x y hy]
    ring
  have he : G.arcs f = ∑ x, G.charge F x := by simp only [f, charge, arcs, mul_sum]
  have hrev := G.swap f
  have hmul : G.arcs (fun x y => 11 * (G.r x y * F x y ^ 2)) =
      22 * G.energy F := by
    unfold energy arcs
    simp only [div_eq_mul_inv, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hmul] at hh
  simp only [arcs, sum_add_distrib] at hh hrev he
  linarith only [hh, hrev, he]
private theorem tile_squares (z a b c d e : ℝ)
    (hin : z + a + b = 1) (hout : -z + c + d = -1) :
    8 ≤ 11/4 * (z^2 + a^2 + b^2 + 1) + 11/4 * (z^2 + c^2 + d^2 + 1) +
      11/6 * (a^2 + c^2 + e^2) + 11/6 * (b^2 + d^2 + e^2) := by
  linarith only [hin, hout, sq_nonneg (z - 5/11), sq_nonneg (a - 3/11),
    sq_nonneg (b - 3/11), sq_nonneg (c + 3/11), sq_nonneg (d + 3/11), sq_nonneg e]

theorem Good.lower (hg : G.Good s t p) (hso : s ∉ p.body) (hto : t ∉ p.body)
    {F : V → V → ℝ} (hs : G.Skew F) (hd : ∀ x, G.div F x = unitSupply s t x) :
    8 ≤ ∑ x ∈ p.body, G.charge F x := by
  have ha := hd p.a
  have hb := hd p.b
  have hl := hg.left.flow hs hd
  have hr := hg.right.flow hs hd
  have sl := hs _ _ hg.left.1
  have sab := hs p.a p.b (by simp [hg.na])
  have sau := hs p.a p.u (by simp [hg.na])
  have sav := hs p.a p.v (by simp [hg.na])
  have sbu := hs p.b p.u (by simp [hg.nb])
  have sbv := hs p.b p.v (by simp [hg.nb])
  have suv := hs p.u p.v (by simp [hg.nu])
  have hl' := hg.lo
  have hr' := hg.ro
  simp only [Tile.body, mem_insert, mem_singleton, not_or] at hso hto hl' hr'
  obtain ⟨sa, sb, _⟩ := hso
  obtain ⟨ta, tb, _⟩ := hto
  obtain ⟨_, lb, lu, lv⟩ := hl'
  obtain ⟨ra, _, ru, rv⟩ := hr'
  simp [div, hg.na, hg.nb, hg.au, hg.av, hg.bu, hg.bv, hg.uv,
    Ne.symm lb, Ne.symm lu, Ne.symm lv, Ne.symm ra, Ne.symm ru, Ne.symm rv,
    unitSupply, Ne.symm sa, Ne.symm sb, Ne.symm ta, Ne.symm tb, sl, hl, hr, sab] at ha hb
  have h1 : F p.a p.b + F p.a p.u + F p.a p.v = 1 := by linarith only [ha]
  have h2 : -F p.a p.b + F p.b p.u + F p.b p.v = -1 := by linarith only [hb]
  have hh := tile_squares _ _ _ _ _ (F p.u p.v) h1 h2
  simp [Tile.body, charge, d, hg.na, hg.nb, hg.nu, hg.nv, hg.ab, hg.au, hg.av, hg.bu,
    hg.bv, hg.uv, Ne.symm lb, Ne.symm lu, Ne.symm lv, Ne.symm ra, Ne.symm ru, Ne.symm rv, sl, hl, hr, sab,
    sau, sav, sbu, sbv, suv]
  <;> linarith only [hh]

theorem tiles_lower {ι : Type*} (h : G.Admissible) (I : Finset ι) (P : ι → Tile V)
    (ok : ∀ i ∈ I, G.Good s t (P i) ∧ s ∉ (P i).body ∧ t ∉ (P i).body)
    (dis : (I : Set ι).PairwiseDisjoint (fun i => (P i).body)) :
    8 * (I.card : ℝ) ≤ 11 * G.R s t := by
  obtain ⟨F, v, e⟩ := solveUnit h s t
  rw [e.resistance h, ← G.charge_total e.skew]
  calc
    _ = ∑ _ ∈ I, (8 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ i ∈ I, ∑ x ∈ (P i).body, G.charge F x := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hg, hs, ht⟩ := ok i hi
      exact hg.lower hs ht e.skew e.balance
    _ = ∑ x ∈ I.biUnion (fun i => (P i).body), G.charge F x := (sum_biUnion dis).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => charge_nn h F x)

end Net
end NbK


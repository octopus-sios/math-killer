import Conjectures.Schrijver.Moment
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Real.Sqrt

/-! Exact regular tournament counts by a six-phase filter. Unlike five phases,
this filter has no alias even at degree ten. -/
namespace SchrijverEulerianOrientations
open Finset
set_option maxRecDepth 8192

def tour : ℕ → ℕ
  | 0 => 1
  | 2 => 2
  | 4 => 24
  | 6 => 2640
  | 8 => 3230080
  | 10 => 48251508480
  | _ => 0

abbrev EvenTo (d r : ℕ) := r % 2 = 0 ∧ r ≤ d

namespace Hex
abbrev F := Fin 6
structure Vec where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

def atI (u : Vec) (i : F) : ℤ :=
  match i.val with
  | 0 => u.a | 1 => u.b | 2 => u.c | 3 => u.d | 4 => u.e | _ => u.f

def row (x : F) : Vec :=
  match x.val with
  | 0 => ⟨72,36,36,0,-36,-36⟩
  | 1 => ⟨36,24,36,12,0,-12⟩
  | 2 => ⟨36,36,72,36,36,0⟩
  | 3 => ⟨0,12,36,24,36,12⟩
  | 4 => ⟨-36,0,36,36,72,36⟩
  | _ => ⟨-36,-12,0,12,36,24⟩

def hex : Grid F where
  D := -3
  den := 1
  hd := by decide
  scale := 36
  a i := match i.val with
    | 0 => (6,0) | 1 => (3,1) | 2 => (3,3) | 3 => (0,2) | 4 => (-3,3) | _ => (-3,1)
  mat i j := atI (row i) j
  start r i := if i.val % 2 = 0 then 1 else 3^(r/2)
  edge := by decide +kernel

theorem sym : ∀ i j, hex.mat i j = hex.mat j i := by decide +kernel

set_option maxHeartbeats 0 in
theorem test : ∀ j k : Fin 11, EvenTo 10 (j.val + k.val) →
    hex.Check j.val k.val (if j.val=k.val then Fintype.card F * hex.scale^j.val else 0) := by
  decide +kernel

theorem formula {V : Type*} [Fintype V] [LinearOrder V] {G : Graph V} {s : Finset V}
    (h : ∀ i ∈ s, EvenTo 10 (G.deg s i)) :
    hex.S G s = G.count s * ∏ v ∈ s, ((6:ℝ) * 36^(G.deg s v / 2)) := by
  have hz : (Complex.I * (Real.sqrt 3:ℂ))^2 = hex.D := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num [hex]
  have ht := Grid.exact_count G s hz (by
    intro i hi j k he
    have hh := h i hi
    rw [← he] at hh
    exact test ⟨j,by omega⟩ ⟨k,by omega⟩ hh)
  simpa [F,hex] using ht

def mul (u v : Vec) : Vec :=
  ⟨u.a*v.a,u.b*v.b,u.c*v.c,u.d*v.d,u.e*v.e,u.f*v.f⟩

-- Normalize the six coordinates before the recursive call so repeated
-- subproblems (different orders giving identical fields) can be shared.
def normI (i : ℤ) (f : ℤ → ℤ) : ℤ :=
  match i with
  | .ofNat 0 => f 0
  | .ofNat (n+1) => f (.ofNat (n+1))
  | .negSucc 0 => f (-1)
  | .negSucc (n+1) => f (.negSucc (n+1))

theorem normI_eq (i : ℤ) (f : ℤ → ℤ) : normI i f = f i := by
  cases i with
  | ofNat n | negSucc n => cases n <;> rfl

def normV (u : Vec) (g : Vec → ℤ) :=
  normI u.a fun a => normI u.b fun b => normI u.c fun c =>
  normI u.d fun d => normI u.e fun e => normI u.f fun f => g ⟨a,b,c,d,e,f⟩

def calcZ : ℕ → Vec → ℤ
  | 0, _ => 1
  | k+1, u => ∑ i : F, if atI u i = 0 then 0 else
      atI u i * normV (mul u (row i)) (calcZ k)

def init (r : ℕ) : Vec :=
  let t := (3:ℤ)^(r/2)
  ⟨1,t,1,t,1,t⟩

set_option maxHeartbeats 0 in
theorem tests : ∀ i : Fin 6, calcZ (2*i.val+1) (init (2*i.val)) =
    (tour (2*i.val):ℤ) * (6 * 36^i.val)^(2*i.val+1) := by
  intro i
  fin_cases i <;> decide +kernel

variable {V : Type*} [Fintype V] [LinearOrder V] {G : Graph V} {s : Finset V}

def Complete (G : Graph V) (s : Finset V) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G.adj i j

omit [Fintype V] in
theorem degree (h : Complete G s) {i : V} (hi : i ∈ s) :
    G.deg s i = s.card - 1 := by
  have he : G.N s i = s.erase i := by
    ext j
    rw [Graph.mem_N, mem_erase]
    exact ⟨fun ⟨hj,ha⟩ => ⟨by rintro rfl; exact G.irr _ ha, hj⟩,
      fun ⟨hne,hj⟩ => ⟨hj,h i hi j hj hne.symm⟩⟩
  rw [Graph.deg, he, card_erase_of_mem hi]

theorem expand (h : Complete G s) (u : Vec) :
    G.spin s (fun _ _ i j => hex.mat i j) (fun _ i => atI u i) = (calcZ s.card u:ℝ) := by
  induction s using Finset.induction_on generalizing u with
  | empty => simp [calcZ]
  | @insert w s hw ih =>
    rw [Graph.spin_step (mem_insert_self _ _) (fun _ _ i j => by rw [sym i j]),
      erase_insert hw, card_insert_of_notMem hw, calcZ, Int.cast_sum]
    have ht : Complete G s := fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    apply sum_congr rfl
    intro x _
    by_cases hz : atI u x = 0
    · simp [hz]
    rw [ite_eq_right hz, Int.cast_mul, normV]
    simp only [normI_eq]
    rw [← ih ht]
    congr 1
    apply Graph.spin_congr
    intro v hv y
    have ha := h w (mem_insert_self _ _) v (mem_insert_of_mem hv) (by rintro rfl; contradiction)
    have hm : atI (mul u (row x)) y = atI u y * hex.mat x y := by fin_cases y <;> rfl
    rw [Graph.updateField, ite_eq_left ha, hm, Int.cast_mul]

theorem tournament (h : Complete G s) {d : ℕ} (hc : s.card = d+1) (hd : EvenTo 10 d) :
    G.count s = tour d := by
  have hv (v) (hv : v ∈ s) : G.deg s v = d := by rw [degree h hv,hc]; omega
  have he := formula (G := G) (s := s) (by intro i hi; rw [hv _ hi]; exact hd)
  have hz : hex.S G s = (calcZ s.card (init d):ℝ) := by
    rw [← expand h, Grid.S]
    apply Graph.spin_congr
    intro i hi x
    rw [hv i hi]
    fin_cases x <;> simp [hex, atI, init]
  have hp := tests ⟨d/2, by omega⟩
  change calcZ (2*(d/2)+1) (init (2*(d/2))) =
    (tour (2*(d/2)):ℤ) * (6 * 36^(d/2))^(2*(d/2)+1) at hp
  rw [show 2*(d/2) = d by omega] at hp
  rw [hz, prod_congr rfl (fun i hi => by rw [hv i hi] :
    ∀ i ∈ s, (6:ℝ) * 36^(G.deg s i / 2) = 6 * 36^(d/2)), prod_const, hc, hp] at he
  push_cast at he
  exact_mod_cast (mul_right_cancel₀ (by positivity : (6 * (36:ℝ)^(d/2))^(d+1) ≠ 0) he.symm)

end Hex
end SchrijverEulerianOrientations

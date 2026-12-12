import Conjectures.NbKFanBound

/-! Terminal pairs with a direct edge or at least two common neighbors.
The four-vertex equality case is handled separately. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block

def common (G : Net V) (S : Finset V) (a b : V) :=
  (G.N a ∩ S) ∩ (G.N b ∩ S)

namespace Zone
variable (h : Zone G s t S a b)

theorem internal_degree {z : V} (hz : z ∈ S) : deg G S z ≤ S.card - 1 := by
  have hs : G.N z ∩ S ⊆ S.erase z := by
    intro w hw
    obtain ⟨he,hm⟩ := mem_inter.mp hw
    exact mem_erase.mpr ⟨fun h => G.simple z (h ▸ he),hm⟩
  have he := card_le_card hs
  rw [card_erase_of_mem hz] at he
  exact he

theorem middle {C : Finset V} (hs : C ⊆ common G S a b) {z : V} (hz : z ∈ C) :
    z ∈ S ∧ z ≠ a ∧ z ≠ b ∧ z ∈ G.N a ∧ z ∈ G.N b := by
  obtain ⟨h1,h2⟩ := mem_inter.mp (hs hz)
  obtain ⟨ha,hm⟩ := mem_inter.mp h1
  have hb := (mem_inter.mp h2).1
  exact ⟨hm,fun e => G.simple a (e ▸ ha),fun e => G.simple b (e ▸ hb),ha,hb⟩

theorem common_a : (common G S a b).card ≤ deg G S a :=
  card_le_card inter_subset_left

theorem common_b : (common G S a b).card ≤ deg G S b :=
  card_le_card inter_subset_right

include h
theorem card_common : (common G S a b).card + 2 ≤ S.card := by
  have hs : insert a (insert b (common G S a b)) ⊆ S :=
    insert_subset h.start (insert_subset h.stop (fun _ hz => (middle (Subset.refl _) hz).1))
  have ha : a ∉ common G S a b := fun he => (middle (Subset.refl _) he).2.1 rfl
  have hb : b ∉ common G S a b := fun he => (middle (Subset.refl _) he).2.2.1 rfl
  have he := card_le_card hs
  rw [card_insert_of_notMem (by simp [ha,h.ne]),card_insert_of_notMem hb] at he
  exact he

theorem charge_mid {C : Finset V} (hs : C ⊆ common G S a b) (z : V) (hz : z ∈ C) :
    11*G.halfCost z ≤ rate (S.card-1) := by
  obtain ⟨hm,ha,hb,_,_⟩ := middle hs hz
  have hn := internal_degree (G := G) hm
  rw [deg,inter_eq_left.mpr (h.inside z hm ha hb)] at hn
  have hp := card_le_card hs
  have hc := h.card_common
  have hg := card_pos.mpr ⟨z,hz⟩
  have hj : 0 < (G.N z).card := card_pos.mpr ⟨a,G.sym (middle hs hz).2.2.2.1⟩
  unfold halfCost
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 11),mul_zero]
  apply max_le (rate_nn (by omega))
  have ht := mono hj hn
  unfold rate at ht ⊢
  unfold Net.d
  exact le_trans (le_of_eq (by ring)) ht

theorem get_fan {C : Finset V} (hs : C ⊆ common G S a b) {u v : ℝ}
    (hu : u ≠ 0 → b ∈ G.N a) (hm : u + C.card * v = 1) (hc : u^2 + C.card * v^2 ≤ 1) :
    Fan G S a b C u v :=
  ⟨h.ne,h.start,h.stop,fun _ hz => (middle hs hz).1,fun _ hz => (middle hs hz).2.2.2.1,
    fun _ hz => (middle hs hz).2.2.2.2,hu,hm,hc⟩

theorem adjacent_deg (he : b ∈ G.N a) :
    (common G S a b).card + 1 ≤ deg G S a ∧
    (common G S a b).card + 1 ≤ deg G S b ∧
    deg G S a + deg G S b ≤ S.card + (common G S a b).card := by
  have ha : a ∉ common G S a b := fun e => (middle (Subset.refl _) e).2.1 rfl
  have hb : b ∉ common G S a b := fun e => (middle (Subset.refl _) e).2.2.1 rfl
  have h1 : insert b (common G S a b) ⊆ G.N a ∩ S :=
    insert_subset (mem_inter.mpr ⟨he,h.stop⟩) inter_subset_left
  have h2 : insert a (common G S a b) ⊆ G.N b ∩ S :=
    insert_subset (mem_inter.mpr ⟨G.sym he,h.start⟩) inter_subset_right
  have h3 := card_le_card h1
  have h4 := card_le_card h2
  rw [card_insert_of_notMem hb] at h3
  rw [card_insert_of_notMem ha] at h4
  refine ⟨h3,h4,?_⟩
  unfold deg common
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset inter_subset_right inter_subset_right)) _

theorem nonadjacent_deg (he : b ∉ G.N a) :
    deg G S a + deg G S b + 2 ≤ S.card + (common G S a b).card ∧
    deg G S a + 2 ≤ S.card ∧ deg G S b + 2 ≤ S.card := by
  let U := (G.N a ∩ S) ∪ (G.N b ∩ S)
  have he' : a ∉ G.N b := fun ha => he (G.sym ha)
  have ha : a ∉ U := by simp [U,he',G.simple]
  have hb : b ∉ U := by simp [U,he,G.simple]
  have hu : insert a (insert b U) ⊆ S :=
    insert_subset h.start (insert_subset h.stop (union_subset inter_subset_right inter_subset_right))
  have hc := card_le_card hu
  rw [card_insert_of_notMem (by simp [ha,h.ne]),card_insert_of_notMem hb] at hc
  have hl : deg G S a ≤ U.card := card_le_card subset_union_left
  have hr : deg G S b ≤ U.card := card_le_card subset_union_right
  have hh : U.card + (common G S a b).card = deg G S a + deg G S b :=
    card_union_add_card_inter _ _
  omega

theorem adjacent_small (he : b ∈ G.N a) (ho : (common G S a b).card ≤ 1) : Plan G s t S a b := by
  obtain ⟨ha,hb,hd⟩ := h.adjacent_deg he
  rcases Nat.eq_zero_or_pos (common G S a b).card with hz | hz
  · have f := h.get_fan (Subset.refl (common G S a b)) (u := 1) (v := 0)
      (fun _ => he) (by simp) (by norm_num)
    apply empty_plan f.flow
    have hu := f.bill (h.charge_mid (Subset.refl _))
    simp [hz] at hu
    have le : (deg G S a : ℝ) + deg G S b ≤ S.card := by
      exact_mod_cast (show deg G S a + deg G S b ≤ S.card by omega)
    have ht : 0 ≤ 2-toll := by norm_num [toll]
    linarith only [hu, pole_direct (show 1 ≤ deg G S a by omega) (extDeg G S a),
      pole_direct (show 1 ≤ deg G S b by omega) (extDeg G S b),
      mul_le_mul_of_nonneg_left le ht]
  · have eq : (common G S a b).card = 1 := by omega
    have f := h.get_fan (Subset.refl (common G S a b)) (u := 1/2) (v := 1/2)
      (fun _ => he) (by norm_num [eq]) (by norm_num [eq])
    apply empty_plan f.flow
    have hu := f.bill (h.charge_mid (Subset.refl _))
    norm_num [eq] at hu
    have le : (deg G S a : ℝ) + deg G S b ≤ (S.card : ℝ) + 1 := by
      rw [eq] at hd; exact_mod_cast hd
    have hs := h.card_common
    linarith only [hu,pole_loose (show 2 ≤ deg G S a by omega) (extDeg G S a),
      pole_loose (show 2 ≤ deg G S b by omega) (extDeg G S b),le,
      fan_one (show 3 ≤ S.card by omega)]

theorem adjacent_many (he : b ∈ G.N a) (ho : 2 ≤ (common G S a b).card)
    (hn : 5 ≤ S.card) : Plan G s t S a b := by
  obtain ⟨ha,hb,_⟩ := h.adjacent_deg he
  obtain ⟨C,hs,eq⟩ := exists_subset_card_eq ho
  have f := h.get_fan hs (u := 1/2) (v := 1/4) (fun _ => he)
    (by norm_num [eq]) (by norm_num [eq])
  apply empty_plan f.flow
  have hu := f.bill (h.charge_mid hs)
  norm_num [eq] at hu
  have ha' := internal_degree (G := G) h.start
  have hb' := internal_degree (G := G) h.stop
  have bound (z : V) (hz : 3 ≤ deg G S z) (le : deg G S z ≤ S.card - 1) :=
    pole_many hz (show deg G S z + 1 ≤ S.card by omega) (extDeg G S z)
      (by norm_num : (0:ℝ) ≤ 3/8)
  linarith only [hu, bound a (by omega) ha', bound b (by omega) hb', (fan_many hn).1]

theorem nonadjacent_many (he : b ∉ G.N a) (ho : 2 ≤ (common G S a b).card) :
    Plan G s t S a b := by
  obtain ⟨hd,h1,h2⟩ := h.nonadjacent_deg he
  have ha := common_a (G := G) (a := a) (b := b) (S := S)
  have hb := common_b (G := G) (a := a) (b := b) (S := S)
  have hsize := h.card_common
  by_cases eq : (common G S a b).card = 2
  · have f := h.get_fan (Subset.refl (common G S a b)) (u := 0) (v := 1/2)
      (fun h => (h rfl).elim) (by norm_num [eq]) (by norm_num [eq])
    apply empty_plan f.flow
    have hu := f.bill (h.charge_mid (Subset.refl _))
    norm_num [eq] at hu
    have le : (deg G S a : ℝ) + deg G S b ≤ (S.card : ℝ) := by
      exact_mod_cast (show deg G S a + deg G S b ≤ S.card by omega)
    linarith only [hu,pole_loose (show 2 ≤ deg G S a by omega) (extDeg G S a),
      pole_loose (show 2 ≤ deg G S b by omega) (extDeg G S b),le,
      fan_two (show 4 ≤ S.card by omega)]
  · obtain ⟨C,hs,eq'⟩ := exists_subset_card_eq
      (show 3 ≤ (common G S a b).card by omega)
    have f := h.get_fan hs (u := 0) (v := 1/3) (fun h => (h rfl).elim)
      (by norm_num [eq']) (by norm_num [eq'])
    apply empty_plan f.flow
    have hu := f.bill (h.charge_mid hs)
    norm_num [eq'] at hu
    have bound (z : V) (hz : 3 ≤ deg G S z) (le : deg G S z + 2 ≤ S.card) :=
      pole_many hz (show deg G S z + 1 ≤ S.card - 1 by omega) (extDeg G S z)
        (by norm_num : (0:ℝ) ≤ 1/3)
    linarith only [hu, bound a (by omega) h1, bound b (by omega) h2,
      (fan_many (show 5 ≤ S.card by omega)).2]

end Zone
end Block
end Net
end NbK

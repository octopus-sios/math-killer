import Conjectures.NbKSmall

/-! The only local case without a uniform strict saving. -/

noncomputable section
namespace NbK

open Finset
set_option linter.unusedSectionVars false

namespace Net
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Net V}
variable {s t a b x y : V} {S X Y : Finset V}

namespace Block

theorem external (he : extDeg G S a = 1) : ∃ y, onlyOut G S a y := by
  have hc : (G.N a \ S).card = 1 := by
    have hu : G.N a \ S = G.N a \ (G.N a ∩ S) := by
      ext z; simp
    rw [hu,card_sdiff_of_subset inter_subset_left]
    exact he
  obtain ⟨y,hy⟩ := card_eq_one.mp hc
  have hm := mem_sdiff.mp (show y ∈ G.N a \ S by rw [hy]; simp)
  refine ⟨y,hm.1,hm.2,fun z hz hn => ?_⟩
  have hh := mem_sdiff.mpr ⟨hz,hn⟩
  rw [hy] at hh
  exact mem_singleton.mp hh

theorem neighbors_eq {u v w z l : V} (hu : onlyOut G S u l)
    (hi : G.N u ∩ S = {v,w,z}) : G.N u = {v,w,z,l} := by
  ext y
  have eq : y ∈ G.N u ↔ y ∈ G.N u ∩ S ∨ y = l := by
    constructor
    · intro he
      by_cases hy : y ∈ S
      · exact Or.inl (mem_inter.mpr ⟨he,hy⟩)
      · exact Or.inr (hu.2.2 _ he hy)
    · rintro (he|rfl)
      · exact (mem_inter.mp he).1
      · exact hu.1
  rw [eq,hi]
  simp [or_assoc]

theorem Zone.four (h : Zone G s t S a b) (he : b ∈ G.N a)
    (ho : 2 ≤ (common G S a b).card) (hn : S.card = 4) : Plan G s t S a b := by
  have hi := h.card_common
  have eq : (common G S a b).card = 2 := by omega
  obtain ⟨ha,hb,_⟩ := h.adjacent_deg he
  have da : deg G S a = 3 := by have := Zone.internal_degree (G := G) h.start; omega
  have db : deg G S b = 3 := by have := Zone.internal_degree (G := G) h.stop; omega
  have f := h.get_fan (Subset.refl (common G S a b)) (u := 5/11) (v := 3/11)
    (fun _ => he) (by norm_num [eq]) (by norm_num [eq])
  have paid := f.bill (h.charge_mid (Subset.refl _))
  rw [da, db, hn,eq] at paid
  have estimate : expense G S a b (fan a b (common G S a b) (5/11) (3/11)) ≤
      8 + (if extDeg G S a = 1 then 0 else -(1/10)) +
      (if extDeg G S b = 1 then 0 else -(1/10)) := by
    norm_num [pole,rate] at paid
    split_ifs at paid ⊢ <;> linarith only [paid]
  by_cases clean : extDeg G S a = 1 ∧ extDeg G S b = 1
  case neg =>
    apply empty_plan f.flow
    rw [hn]
    unfold toll
    split_ifs at estimate <;> norm_num <;> first | tauto | linarith
  obtain ⟨ea,eb⟩ := clean
  simp only [ea,eb,if_true,add_zero] at estimate
  obtain ⟨u,v,uv,hc⟩ := card_eq_two.mp eq
  have mu : u ∈ common G S a b := by rw [hc]; simp
  have mv : v ∈ common G S a b := by rw [hc]; simp
  obtain ⟨us,ua,ub,au,bu⟩ := Zone.middle (Subset.refl _) mu
  obtain ⟨vs,va,vb,av,bv⟩ := Zone.middle (Subset.refl _) mv
  have ab := h.ne
  have body : ({a,b,u,v} : Finset V) = S := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, h.start,h.stop,us,vs]
    · simp [hn,ab,Ne.symm ua,Ne.symm ub,Ne.symm va,Ne.symm vb,uv]
  have nu := h.inside u us ua ub
  have nv := h.inside v vs va vb
  by_cases huv : v ∈ G.N u
  case neg =>
    have hvu : u ∉ G.N v := fun hv => huv (G.sym hv)
    have eu : G.N u = {a,b} := by
      ext z
      constructor
      · intro hz
        have hm := nu hz
        rw [← body] at hm
        simp only [mem_insert,mem_singleton] at hm ⊢
        rcases hm with rfl|rfl|rfl|rfl <;> first | tauto | exact (G.simple _ hz).elim | exact (huv hz).elim
      · simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl); exact G.sym au; exact G.sym bu
    have ev : G.N v = {a,b} := by
      ext z
      constructor
      · intro hz
        have hm := nv hz
        rw [← body] at hm
        simp only [mem_insert,mem_singleton] at hm ⊢
        rcases hm with rfl|rfl|rfl|rfl <;> first | tauto | exact (G.simple _ hz).elim | exact (hvu hz).elim
      · simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl); exact G.sym av; exact G.sym bv
    have paid' := f.bill (r := 0) (by
      intro z hz
      rw [hc] at hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl <;> norm_num [halfCost, Net.d, eu,ev,ab])
    apply empty_plan f.flow
    norm_num [da,db,pole,rate,eq,ea,eb,hn,toll] at paid' ⊢
    linarith only [paid']
  obtain ⟨l,hl⟩ := external ea
  obtain ⟨r,hr⟩ := external eb
  have ia : G.N a ∩ S = {b,u,v} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,he,au,av,h.stop,us,vs]
    · change deg G S a ≤ _
      simp [da,Ne.symm ub,Ne.symm vb,uv]
  have ib : G.N b ∩ S = {a,u,v} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,G.sym he,bu,bv,h.start,us,vs]
    · change deg G S b ≤ _
      simp [db,Ne.symm ua,Ne.symm va,uv]
  have iu : G.N u = {a,b,v} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,G.sym au,G.sym bu,huv]
    · have hh := Zone.internal_degree (G := G) us
      rw [deg,inter_eq_left.mpr nu,hn] at hh
      simpa [ab,Ne.symm va,Ne.symm vb] using hh
  have iv : G.N v = {a,b,u} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,G.sym av,G.sym bv,G.sym huv]
    · have hh := Zone.internal_degree (G := G) vs
      rw [deg,inter_eq_left.mpr nv,hn] at hh
      simpa [ab,Ne.symm ua,Ne.symm ub] using hh
  let p : Tile V := ⟨a,b,u,v,l,r⟩
  have hp : p.body = S := body
  have good : G.Good s t p :=
    ⟨ab,Ne.symm ua,Ne.symm va,Ne.symm ub,Ne.symm vb,uv,
      by rw [hp]; exact hl.2.1,by rw [hp]; exact hr.2.1,neighbors_eq hl ia,neighbors_eq hr ib,
      iu,iv,h.left l hl,h.right r hr⟩
  refine ⟨1,fun _ => p,_,f.flow,⟨fun _ => good, fun i j ne =>
    (ne (Subsingleton.elim i j)).elim⟩,fun _ => ⟨hp.subset,?_⟩,?_⟩
  · intro z hz
    change z ∈ ({a,b,u,v} : Finset V) at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact da.ge
    · exact db.ge
    · rw [deg,inter_eq_left.mpr nu,iu]; simp [ab,Ne.symm va,Ne.symm vb]
    · rw [deg,inter_eq_left.mpr nv,iv]; simp [ab,Ne.symm ua,Ne.symm ub]
  · norm_num [hn]; linarith only [estimate]

end Block
end Net
end NbK

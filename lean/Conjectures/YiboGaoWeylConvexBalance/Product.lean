import Conjectures.YiboGaoWeylConvexBalance.Project

namespace YiboGaoWeylConvexBalance.Diagram.Projection

/-! Length decomposition for a detached component. The component
is taken with its own Coxeter presentation. -/

open CoxeterSystem

variable {B D W V : Type} [Group W] [Group V] {M : CoxeterMatrix B}
  {N : CoxeterMatrix D} (f : Projection M N) (cs : CoxeterSystem M W) (sys : CoxeterSystem N V)

noncomputable section

def inc : V →* W := sys.lift ⟨fun i => cs.simple (f.e i), fun i j => by
  rw [← f.entries]; exact cs.simple_mul_simple_pow _ _⟩

private def send (i : B) : V :=
  match f.p i with
  | none => 1
  | some j => sys.simple j

private def keep (i : B) : W :=
  match f.p i with
  | none => cs.simple i
  | some _ => 1

private lemma send_ok : M.IsLiftable (f.send sys) := by
  intro i j
  unfold send
  cases a : f.p i with
  | none =>
    cases b : f.p j with
    | none => simp
    | some k =>
      rw [show M i j = 2 by rw [(f.some_iff _ _).mp b,f.apart i a]]
      simp
  | some l =>
    cases b : f.p j with
    | none =>
      rw [show M i j = 2 by rw [M.symmetric,(f.some_iff _ _).mp a,f.apart j b]]
      simp
    | some k =>
      rw [show M i j = N l k by rw [(f.some_iff _ _).mp a,(f.some_iff _ _).mp b,f.entries]]
      exact sys.simple_mul_simple_pow l k

private lemma keep_ok : M.IsLiftable (f.keep cs) := by
  intro i j
  unfold keep
  cases a : f.p i with
  | none =>
    cases b : f.p j with
    | none => exact cs.simple_mul_simple_pow i j
    | some k =>
      rw [show M i j = 2 by rw [(f.some_iff _ _).mp b,f.apart i a]]
      simp
  | some l =>
    cases b : f.p j with
    | none =>
      rw [show M i j = 2 by rw [M.symmetric,(f.some_iff _ _).mp a,f.apart j b]]
      simp
    | some k => simp

def pr : W →* V := cs.lift ⟨f.send sys,f.send_ok sys⟩
def rest : W →* W := cs.lift ⟨f.keep cs,f.keep_ok cs⟩

lemma inc_simple (i : D) : f.inc cs sys (sys.simple i) = cs.simple (f.e i) := by
  unfold inc
  exact sys.lift_apply_simple _ i

lemma pr_simple {i : B} {j : D} (h : f.p i = some j) :
    f.pr cs sys (cs.simple i) = sys.simple j := by
  rw [pr,cs.lift_apply_simple (f.send_ok sys)]
  simp [send,h]

@[simp] lemma pr_inc (v : V) : f.pr cs sys (f.inc cs sys v) = v := by
  induction v using sys.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul,map_mul,ih,f.inc_simple,f.pr_simple cs sys (f.on_image i)]

@[simp] lemma rest_inc (v : V) : f.rest cs (f.inc cs sys v) = 1 := by
  induction v using sys.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul,map_mul,ih,f.inc_simple,rest,cs.lift_apply_simple (f.keep_ok cs)]
    simp [keep,on_image]

lemma inc_word (a : List D) : f.inc cs sys (sys.wordProd a) = cs.wordProd (a.map f.e) := by
  induction a with
  | nil => simp
  | cons i a ih => rw [wordProd_cons,map_mul,ih,f.inc_simple,List.map_cons,wordProd_cons]

lemma inc_le (v : V) : cs.length (f.inc cs sys v) ≤ sys.length v := by
  obtain ⟨a,h,rfl⟩ := sys.exists_isReduced v
  rw [h.eq,f.inc_word]
  simpa using cs.length_wordProd_le (a.map f.e)

lemma second {a : List B} (h : a.filterMap f.p = []) :
    f.pr cs sys (cs.wordProd a) = 1 ∧ f.rest cs (cs.wordProd a) = cs.wordProd a := by
  induction a with
  | nil => simp
  | cons i a ih =>
    cases hi : f.p i with
    | some j => simp [hi] at h
    | none =>
      obtain ⟨u,v⟩ := ih (by simpa [hi] using h)
      rw [wordProd_cons,map_mul,map_mul,u,v,pr,rest,cs.lift_apply_simple (f.send_ok sys),
        cs.lift_apply_simple (f.keep_ok cs)]
      simp [send,keep,hi]

lemma representation (w : W) :
    ∃ (z : List D) (b : List B), sys.wordProd z = f.pr cs sys w ∧
      cs.wordProd b = f.rest cs w ∧ w = f.inc cs sys (sys.wordProd z) * cs.wordProd b ∧
      cs.length w = z.length + b.length := by
  obtain ⟨a,h,rfl⟩ := cs.exists_isReduced w
  obtain ⟨b,hb,l,u⟩ := f.separate cs a
  obtain ⟨r,s⟩ := f.second cs sys hb
  rw [wordProd_append,← f.inc_word cs sys] at u
  refine ⟨a.filterMap f.p,b,?_,?_,u,h.eq.trans l⟩
  · rw [u,map_mul,f.pr_inc,r,mul_one]
  · rw [u,map_mul,f.rest_inc,s,one_mul]

lemma split_word (w : W) : f.inc cs sys (f.pr cs sys w) * f.rest cs w = w := by
  obtain ⟨z,b,h,g,u,_⟩ := f.representation cs sys w
  rw [← h,← g]; exact u.symm

lemma split_length (w : W) :
    cs.length w = sys.length (f.pr cs sys w) + cs.length (f.rest cs w) := by
  obtain ⟨z,b,h,g,u,n⟩ := f.representation cs sys w
  rw [← h,← g]
  apply le_antisymm
  · calc
      _ = cs.length (f.inc cs sys (sys.wordProd z) * cs.wordProd b) := congrArg _ u
      _ ≤ _ := (cs.length_mul_le _ _).trans (Nat.add_le_add_right (f.inc_le cs sys _) _)
  · rw [n]
    exact Nat.add_le_add (sys.length_wordProd_le _) (cs.length_wordProd_le _)

lemma pr_rest (w : W) : f.pr cs sys (f.rest cs w) = 1 := by
  have eq := congrArg (f.pr cs sys) (f.split_word cs sys w)
  rw [map_mul,f.pr_inc] at eq
  exact mul_left_cancel (eq.trans (mul_one _).symm)

lemma rest_rest (w : W) : f.rest cs (f.rest cs w) = f.rest cs w := by
  induction w using cs.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul,map_mul,ih]
    have eq : f.rest cs (cs.simple i) = f.keep cs i := cs.lift_apply_simple (f.keep_ok cs) i
    rw [eq]
    cases h : f.p i with
    | none =>
      have k : f.keep cs i = cs.simple i := by simp [keep,h]
      rw [k,eq,k]
    | some j => simp [keep,h]

end

end YiboGaoWeylConvexBalance.Diagram.Projection

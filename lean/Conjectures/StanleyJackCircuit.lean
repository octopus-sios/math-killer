import Conjectures.StanleyJackDigits

/-! Kronecker substitution in four variables. A mask certifies both the
coefficient bound and the support of a quotient. The final comparison
is an equality of multisets, not positivity inferred by division. -/

namespace StanleyJackNearPieri.Packed
open Multiset
open scoped Classical
noncomputable section

abbrev Vec := ℕ × ℕ × ℕ × ℕ

def idx (v : Vec) : ℕ := v.1 + 21*(v.2.1 + 10*(v.2.2.1 + 13*v.2.2.2))

private theorem pair_le {a b c d : Vec} (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d :=
  ⟨Nat.add_le_add h.1 k.1,Nat.add_le_add h.2.1 k.2.1,
    Nat.add_le_add h.2.2.1 k.2.2.1,Nat.add_le_add h.2.2.2 k.2.2.2⟩

theorem idx_add (u v : Vec) : idx (u+v) = idx u + idx v := by
  simp only [idx,Prod.fst_add,Prod.snd_add]
  omega

def Fits (v : Vec) := v.1 < 21 ∧ v.2.1 < 10 ∧ v.2.2.1 < 13
instance (v : Vec) : Decidable (Fits v) := by unfold Fits; infer_instance

theorem Fits.down {u v : Vec} (h : Fits v) (hle : u ≤ v) : Fits u :=
  ⟨lt_of_le_of_lt hle.1 h.1,lt_of_le_of_lt hle.2.1 h.2.1,
    lt_of_le_of_lt hle.2.2.1 h.2.2⟩

private theorem idx_inj {v w : Vec} (h : Fits v) (k : Fits w) (he : idx v = idx w) :
    v = w := by
  unfold idx at he
  unfold Fits at h k
  apply Prod.ext
  · omega
  apply Prod.ext
  · omega
  apply Prod.ext <;> omega

/-- 64 bits per coefficient. -/
def base : ℕ := 2^64

inductive Circuit
  | num : ℕ → Circuit
  | atom : Vec → Circuit
  | plus : Circuit → Circuit → Circuit
  | times : Circuit → Circuit → Circuit

instance : Add Circuit := ⟨Circuit.plus⟩
instance : Mul Circuit := ⟨Circuit.times⟩
instance (n : ℕ) : OfNat Circuit n := ⟨Circuit.num n⟩

namespace Circuit

def terms : Circuit → Multiset Vec
  | num n => replicate n 0
  | atom v => {v}
  | plus a b => a.terms + b.terms
  | times a b => a.terms.bind fun i => b.terms.map (i+·)

def code : Circuit → ℕ
  | num n => n
  | atom v => 1 <<< (64 * idx v)
  | plus a b => a.code+b.code
  | times a b => a.code*b.code

def mass : Circuit → ℕ
  | num n => n
  | atom _ => 1
  | plus a b => a.mass+b.mass
  | times a b => a.mass*b.mass

def box : Circuit → Vec
  | num _ => 0
  | atom v => v
  | plus a b => a.box ⊔ b.box
  | times a b => a.box+b.box

theorem size (a : Circuit) : a.terms.card = a.mass := by
  induction a with
  | num n => simp [terms,mass]
  | atom v => simp [terms,mass]
  | plus a b ha hb => simp [terms,mass,ha,hb]
  | times a b ha hb =>
    simp [terms,mass,card_bind,ha,hb]

theorem bound (a : Circuit) {v : Vec} (hv : v ∈ a.terms) : v ≤ a.box := by
  induction a generalizing v with
  | num n =>
    rw [terms] at hv
    rw [(mem_replicate.mp hv).2]; exact le_rfl
  | atom w =>
    rw [terms] at hv
    rw [mem_singleton.mp hv]; exact le_rfl
  | plus a b ha hb =>
    rw [terms] at hv
    rw [box]
    exact (mem_add.mp hv).elim (fun h => (ha h).trans le_sup_left)
      (fun h => (hb h).trans le_sup_right)
  | times a b ha hb =>
    rw [terms] at hv
    obtain ⟨i,hi,hv⟩ := mem_bind.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    exact pair_le (ha hi) (hb hj)

variable {R : Type*} [CommSemiring R]

def value (x : Vec → R) : Circuit → R
  | num n => (n:R)
  | atom i => x i
  | plus a b => value x a + value x b
  | times a b => value x a * value x b

theorem sum_terms (x : Vec → R) (hx : x 0 = 1) (hm : ∀ i j, x (i+j) = x i*x j)
    (a : Circuit) : (a.terms.map x).sum = value x a := by
  induction a with
  | num n => simp [terms,value,hx]
  | atom v => simp [terms,value]
  | plus a b ha hb => simp [terms,value,ha,hb]
  | times a b ha hb =>
    simp only [terms,value,map_bind,sum_bind,map_map,Function.comp_def,
      hm,sum_map_mul_left,hb,sum_map_mul_right,ha]

theorem encode (a : Circuit) : pack base (a.terms.map idx) = a.code := by
  let f := fun i => base^idx i
  have hh : pack base (a.terms.map idx) = value f a := by
    rw [← sum_terms f (by simp [f,idx]) (by intro i j; simp [f,idx_add,pow_add])]
    simp [pack,total,map_map,f]
  rw [hh]
  clear hh
  induction a with
  | num n => simp [value,code]
  | atom v => simp [value,code,f,Nat.shiftLeft_eq,base,Nat.pow_mul]
  | plus a b ha hb => rw [value,code,ha,hb]
  | times a b ha hb => rw [value,code,ha,hb]

end Circuit

def mono {R : Type*} [CommSemiring R] (a b c d : R) (v : Vec) :=
  a^v.1*b^v.2.1*c^v.2.2.1*d^v.2.2.2

theorem mono_zero {R : Type*} [CommSemiring R] (a b c d : R) : mono a b c d 0 = 1 :=
  by simp [mono]

theorem mono_mul {R : Type*} [CommSemiring R] (a b c d : R) (i j : Vec) :
    mono a b c d (i+j) = mono a b c d i * mono a b c d j := by
  simp only [mono,Prod.fst_add,Prod.snd_add,pow_add]
  ring

private theorem lift_sub {s : Multiset Vec} {t : Multiset ℕ} (ht : t ≤ s.map idx) :
    ∃ r ≤ s, r.map idx = t := by
  induction t using Multiset.induction_on generalizing s with
  | empty => exact ⟨0,zero_le _,rfl⟩
  | cons i t ih =>
    obtain ⟨v,hv,rfl⟩ := mem_map.mp (mem_of_le ht (mem_cons_self ..))
    obtain ⟨s',rfl⟩ := exists_cons_of_mem hv
    rw [map_cons] at ht
    obtain ⟨r,hr,h⟩ := ih ((cons_le_cons_iff _).mp ht)
    exact ⟨v ::ₘ r,cons_le_cons _ hr,by rw [map_cons,h]⟩

private theorem recover {s t : Multiset Vec} (hs : ∀ i ∈ s, Fits i) (ht : ∀ i ∈ t, Fits i)
    (he : s.map idx = t.map idx) : s=t := by
  induction s using Multiset.induction_on generalizing t with
  | empty => symm; simpa using he
  | cons i s ih =>
    obtain ⟨v,hv,hx⟩ := mem_map.mp (show idx i ∈ t.map idx by rw [← he]; simp)
    have hi := idx_inj (ht _ hv) (hs _ (mem_cons_self ..)) hx
    subst v
    obtain ⟨t',rfl⟩ := exists_cons_of_mem hv
    rw [map_cons,map_cons] at he
    rw [ih (fun a h => hs a (mem_cons_of_mem h))
      (fun a h => ht a (mem_cons_of_mem h)) (by simpa using he)]

private theorem witness (s : Multiset Vec) (v : Vec) (hs : ∀ i ∈ s, i ≤ v) :
    ∃ a : Circuit, a.terms = s ∧ a.box ≤ v := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨.num 0,rfl,show (0:Vec) ≤ v from ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩⟩
  | cons i s ih =>
    obtain ⟨a,ha,hh⟩ := ih (fun j hj => hs _ (mem_cons_of_mem hj))
    exact ⟨.plus (.atom i) a,by simp [Circuit.terms,ha],sup_le (hs i (mem_cons_self ..)) hh⟩

def quotient (A B V : Circuit) := (A.code-B.code)/V.code

def Safe (A B V M : Circuit) :=
  M.mass < base ∧ A.mass < base ∧ (B+V*M).mass < base ∧
  Fits A.box ∧ Fits (B+V*M).box ∧
  quotient A B V &&& M.code = quotient A B V ∧ A.code = B.code + V.code*quotient A B V

theorem certificate {R : Type*} [CommSemiring R] (S : Subsemiring R)
    (x : Vec → R) (hx : x 0 = 1) (hm : ∀ i j, x (i+j)=x i*x j)
    (hs : ∀ i, x i ∈ S) {A B V M : Circuit} (safe : Safe A B V M) :
    ∃ w ∈ S, Circuit.value x A = Circuit.value x B + Circuit.value x V * w := by
  obtain ⟨hmass,ha,hb,hf,hg,hmask,he⟩ := safe
  have hn : 1 < 2^64 := by decide
  rw [← M.encode] at hmask
  obtain ⟨t,ht,ht'⟩ := take _ _ hn _ (by rw [card_map,M.size]; exact hmass) hmask
  obtain ⟨r,hr,rfl⟩ := lift_sub ht
  obtain ⟨C,hC,hc⟩ := witness r M.box (fun _ h => M.bound (mem_of_le hr h))
  have h₁ : C.code = quotient A B V := by rw [← C.encode,hC]; exact ht'
  have h₂ : C.mass ≤ M.mass := by rw [← C.size,← M.size,hC]; exact card_le_card hr
  have h₃ : (B+V*C).mass < base := by
    change B.mass + V.mass*C.mass < base
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₂) _) hb
  have h₄ : (B+V*C).box ≤ (B+V*M).box :=
    sup_le_sup le_rfl (pair_le le_rfl hc)
  have hx' : A.terms = (B+V*C).terms := by
    apply recover (fun i hi => hf.down (A.bound hi)) (fun i hi =>
      hg.down (((B+V*C).bound hi).trans h₄))
    apply inject (b := base) hn (by rw [card_map,A.size]; exact ha)
      (by rw [card_map,Circuit.size]; exact h₃)
    rw [A.encode,Circuit.encode]
    rw [← h₁] at he
    exact he
  refine ⟨Circuit.value x C,?_,?_⟩
  · rw [← Circuit.sum_terms x hx hm]
    suffices ∀ s : Multiset Vec, (s.map x).sum ∈ S from this _
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons i s ih => simpa using S.add_mem (hs i) ih
  · rw [← Circuit.sum_terms x hx hm,hx',Circuit.sum_terms x hx hm]; rfl

end
end StanleyJackNearPieri.Packed

import Conjectures.FiveRegular.Action

/-!
Four elementary moves and their signed six-coordinate formulas.
The finite coverage checks only need the indicated products of
powers, not the assertion that they exhaust the automorphism group.
-/
namespace FiveRegular.Voltage

variable {K : Type} [AddCommGroup K]

def m2 : Move where
  vertex v := [0, 4, 9, 6, 1, 5, 3, 7, 8, 2].getD v.val 0
  edge e := [4, 14, 9, 11, 0, 5, 13, 12, 8, 2, 10, 3, 7, 6, 1].getD e.val 0
  rev e := [true, false, false, true, true, false, false, true, false, false, false, true, true, false, false].getD e.val false

theorem validm2 : m2.Valid := by decide +kernel

def turn2 (x : Six K) : Six K :=
  ⟨- x.a, - x.a + x.c, - x.a + x.b, - x.d, x.a + x.e, x.d + x.f⟩

theorem goodturn2 (x : Six K) (h : Good x) : Good (turn2 x) := by
  have he : turn2 x = signature (move m2 (expand x)) := by
    change Six.mk (- x.a) (- x.a + x.c) (- x.a + x.b) (- x.d) (x.a + x.e) (x.d + x.f) = Six.mk ((0 : K) + -0 - ((((((0 + -0) + -0) - 0) - -x.a) + 0) - 0))
      (0 + x.c - ((((0 + -0) + -0) - 0) - -x.a))
      (((0 + -0) + -0) + x.b - ((((((0 + -0) + -0) - 0) - -x.a) + 0) - 0))
      ((((0 + -0) + -0) - 0) + -0 - (- - x.d))
      ((((((0 + -0) + -0) - 0) - -x.a) + 0) + x.e - ((0 + -0) - 0))
      ((- - x.d) + x.f - ((0 + -0) - 0))
    congr 1 <;> abel
  rw [he]
  exact forward _ (relabel _ validm2 _ h)

def m3 : Move where
  vertex v := [6, 8, 5, 0, 1, 9, 3, 7, 4, 2].getD v.val 0
  edge e := [6, 8, 10, 0, 11, 7, 3, 12, 14, 2, 9, 13, 5, 4, 1].getD e.val 0
  rev e := [false, false, true, false, false, true, false, true, false, false, true, true, false, true, false].getD e.val false

theorem validm3 : m3.Valid := by decide +kernel

def turn3 (x : Six K) : Six K :=
  ⟨x.d - x.e, - x.f, x.b + x.d, x.a + x.e, - x.d, - x.c - x.e⟩

theorem goodturn3 (x : Six K) (h : Good x) : Good (turn3 x) := by
  have he : turn3 x = signature (move m3 (expand x)) := by
    change Six.mk (x.d - x.e) (- x.f) (x.b + x.d) (x.a + x.e) (- x.d) (- x.c - x.e) = Six.mk ((0 : K) + -0 - ((((((x.e + 0) + -0) - 0) - 0) + -x.d) - 0))
      (x.e + -x.f - ((((x.e + 0) + -0) - 0) - 0))
      (((x.e + 0) + -0) + x.b - ((((((x.e + 0) + -0) - 0) - 0) + -x.d) - 0))
      ((((x.e + 0) + -0) - 0) + x.a - (-0))
      ((((((x.e + 0) + -0) - 0) - 0) + -x.d) + 0 - ((x.e + 0) - -0))
      ((-0) + -x.c - ((x.e + 0) - -0))
    congr 1 <;> abel
  rw [he]
  exact forward _ (relabel _ validm3 _ h)

def m4 : Move where
  vertex v := [5, 7, 9, 6, 8, 0, 2, 4, 1, 3].getD v.val 0
  edge e := [5, 7, 9, 6, 8, 4, 1, 3, 0, 2, 10, 12, 14, 11, 13].getD e.val 0
  rev e := [false, false, false, false, false, true, true, true, true, true, true, true, true, true, true].getD e.val false

theorem validm4 : m4.Valid := by decide +kernel

def turn4 (x : Six K) : Six K :=
  ⟨x.a, x.c, x.a - x.b, x.e, - x.a - x.d, - x.d - x.f⟩

theorem goodturn4 (x : Six K) (h : Good x) : Good (turn4 x) := by
  have he : turn4 x = signature (move m4 (expand x)) := by
    change Six.mk (x.a) (x.c) (x.a - x.b) (x.e) (- x.a - x.d) (- x.d - x.f) = Six.mk ((0 : K) + -0 - ((((((0 + -0) + -0) - -0) - 0) + -x.a) - -0))
      (0 + x.c - ((((0 + -0) + -0) - -0) - 0))
      (((0 + -0) + -0) + -x.b - ((((((0 + -0) + -0) - -0) - 0) + -x.a) - -0))
      ((((0 + -0) + -0) - -0) + x.e - (-0))
      ((((((0 + -0) + -0) - -0) - 0) + -x.a) + -0 - ((0 + -0) - -x.d))
      ((-0) + -x.f - ((0 + -0) - -x.d))
    congr 1 <;> abel
  rw [he]
  exact forward _ (relabel _ validm4 _ h)

def m5 : Move where
  vertex v := [8, 5, 7, 2, 3, 6, 0, 9, 1, 4].getD v.val 0
  edge e := [8, 5, 12, 2, 13, 9, 0, 14, 11, 4, 6, 10, 7, 1, 3].getD e.val 0
  rev e := [false, false, true, false, false, true, false, true, false, false, true, true, false, true, false].getD e.val false

theorem validm5 : m5.Valid := by decide +kernel

def turn5 (x : Six K) : Six K :=
  ⟨x.b - x.f, x.b, x.b + x.d, x.e, x.a - x.b - x.c, - x.c - x.e⟩

theorem goodturn5 (x : Six K) (h : Good x) : Good (turn5 x) := by
  have he : turn5 x = signature (move m5 (expand x)) := by
    change Six.mk (x.b - x.f) (x.b) (x.b + x.d) (x.e) (x.a - x.b - x.c) (- x.c - x.e) = Six.mk ((0 : K) + -x.f - ((((((0 + 0) + -0) - 0) - x.b) + -0) - 0))
      (0 + -0 - ((((0 + 0) + -0) - 0) - x.b))
      (((0 + 0) + -0) + x.d - ((((((0 + 0) + -0) - 0) - x.b) + -0) - 0))
      ((((0 + 0) + -0) - 0) + 0 - (-x.e))
      ((((((0 + 0) + -0) - 0) - x.b) + -0) + x.a - ((0 + 0) - -x.c))
      ((-x.e) + -0 - ((0 + 0) - -x.c))
    congr 1 <;> abel
  rw [he]
  exact forward _ (relabel _ validm5 _ h)

private theorem close {l : List (Six K)} {f : Six K → List (Six K)}
    (p : ∀ x ∈ l, Good x) (q : ∀ x, Good x → ∀ y ∈ f x, Good y) :
    ∀ y ∈ l.flatMap f, Good y := by
  intro y hy
  obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp hy
  exact q x (p x hx) _ he

private theorem stageturn5 (u : Six K) (h : Good u) :
    ∀ y ∈ [u, turn5 (u), turn5 (turn5 (u)), turn5 (turn5 (turn5 (u))), turn5 (turn5 (turn5 (turn5 (u))))], Good y := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro y (rfl|rfl|rfl|rfl|rfl)
  · exact h
  · exact goodturn5 _ (h)
  · exact goodturn5 _ (goodturn5 _ (h))
  · exact goodturn5 _ (goodturn5 _ (goodturn5 _ (h)))
  · exact goodturn5 _ (goodturn5 _ (goodturn5 _ (goodturn5 _ (h))))

private theorem stageturn4 (u : Six K) (h : Good u) :
    ∀ y ∈ [u, turn4 (u), turn4 (turn4 (u)), turn4 (turn4 (turn4 (u)))], Good y := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro y (rfl|rfl|rfl|rfl)
  · exact h
  · exact goodturn4 _ (h)
  · exact goodturn4 _ (goodturn4 _ (h))
  · exact goodturn4 _ (goodturn4 _ (goodturn4 _ (h)))

private theorem stageturn3 (u : Six K) (h : Good u) :
    ∀ y ∈ [u, turn3 (u), turn3 (turn3 (u))], Good y := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro y (rfl|rfl|rfl)
  · exact h
  · exact goodturn3 _ (h)
  · exact goodturn3 _ (goodturn3 _ (h))

private theorem stageturn2 (u : Six K) (h : Good u) :
    ∀ y ∈ [u, turn2 (u)], Good y := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro y (rfl|rfl)
  · exact h
  · exact goodturn2 _ (h)

def images (x : Six K) : List (Six K) :=
  (((([x]).flatMap (fun u => [u, turn5 (u), turn5 (turn5 (u)), turn5 (turn5 (turn5 (u))), turn5 (turn5 (turn5 (turn5 (u))))])).flatMap (fun u => [u, turn4 (u), turn4 (turn4 (u)), turn4 (turn4 (turn4 (u)))])).flatMap (fun u => [u, turn3 (u), turn3 (turn3 (u))])).flatMap (fun u => [u, turn2 (u)])

theorem images_good (x : Six K) (h : Good x) :
    ∀ y ∈ images x, Good y := by
  unfold images
  exact (close (close (close (close (show ∀ z ∈ [x], Good z by simpa using h) stageturn5) stageturn4) stageturn3) stageturn2)

end FiveRegular.Voltage

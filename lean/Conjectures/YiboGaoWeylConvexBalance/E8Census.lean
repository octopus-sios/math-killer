import Conjectures.YiboGaoWeylConvexBalance.Branch

/-!
# E₈: a kernel check in subtrees

The first split uses the bottom label. In the larger branches we
repeat the same split at the indicated children (in increasing label
order). A rotation only selects the next large goal; all unsplit
siblings still have to pass the kernel test.
-/

namespace YiboGaoWeylConvexBalance.Automaton

open Cuts CoxeterSystem

variable {n : ℕ} {W : Type} [Group W] {M : CoxeterMatrix (Fin n)} (cs : CoxeterSystem M W)

set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

private theorem below0 : subtree CoxeterMatrix.E₈ e8 29 1 0 [0] = true := by
  apply descend
  · decide +kernel
  intro i0; fin_cases i0
  rotate_left 1
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 3
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      rotate_left 2
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        all_goals decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 3
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      rotate_left 1
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        rotate_left 4
        · intro _
          apply descend
          · decide +kernel
          intro i4; fin_cases i4
          rotate_left 3
          · intro _
            apply descend
            · decide +kernel
            intro i5; fin_cases i5
            rotate_left 2
            · intro _
              apply descend
              · decide +kernel
              intro i6; fin_cases i6
              · intro _
                apply descend
                · decide +kernel
                intro i7; fin_cases i7
                all_goals decide +kernel
              all_goals decide +kernel
            all_goals decide +kernel
          all_goals decide +kernel
        all_goals decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 1
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      all_goals decide +kernel
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      all_goals decide +kernel
    all_goals decide +kernel
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 3
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      all_goals decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

private theorem below1 : subtree CoxeterMatrix.E₈ e8 29 2 0 [1] = true := by
  apply descend
  · decide +kernel
  intro i0; fin_cases i0
  rotate_left 3
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 2
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        rotate_left 4
        · intro _
          apply descend
          · decide +kernel
          intro i4; fin_cases i4
          rotate_left 3
          · intro _
            apply descend
            · decide +kernel
            intro i5; fin_cases i5
            all_goals decide +kernel
          all_goals decide +kernel
        all_goals decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 3
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      rotate_left 2
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        all_goals decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

private theorem below2 : subtree CoxeterMatrix.E₈ e8 29 4 0 [2] = true := by
  apply descend
  · decide +kernel
  intro i0; fin_cases i0
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 1
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      rotate_left 3
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        rotate_left 2
        · intro _
          apply descend
          · decide +kernel
          intro i4; fin_cases i4
          rotate_left 4
          · intro _
            apply descend
            · decide +kernel
            intro i5; fin_cases i5
            rotate_left 3
            · intro _
              apply descend
              · decide +kernel
              intro i6; fin_cases i6
              all_goals decide +kernel
            all_goals decide +kernel
          all_goals decide +kernel
        all_goals decide +kernel
      all_goals decide +kernel
    rotate_left 1
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      rotate_left 1
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        all_goals decide +kernel
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        all_goals decide +kernel
      all_goals decide +kernel
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      rotate_left 3
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        all_goals decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  rotate_left 2
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 1
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      rotate_left 4
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        rotate_left 3
        · intro _
          apply descend
          · decide +kernel
          intro i4; fin_cases i4
          rotate_left 2
          · intro _
            apply descend
            · decide +kernel
            intro i5; fin_cases i5
            · intro _
              apply descend
              · decide +kernel
              intro i6; fin_cases i6
              all_goals decide +kernel
            all_goals decide +kernel
          all_goals decide +kernel
        all_goals decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

private theorem below3 : subtree CoxeterMatrix.E₈ e8 29 8 0 [3] = true := by
  apply descend
  · decide +kernel
  intro i0; fin_cases i0
  rotate_left 1
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 4
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      rotate_left 3
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        rotate_left 2
        · intro _
          apply descend
          · decide +kernel
          intro i4; fin_cases i4
          all_goals decide +kernel
        all_goals decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      rotate_left 1
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        rotate_left 3
        · intro _
          apply descend
          · decide +kernel
          intro i4; fin_cases i4
          rotate_left 2
          · intro _
            apply descend
            · decide +kernel
            intro i5; fin_cases i5
            rotate_left 4
            · intro _
              apply descend
              · decide +kernel
              intro i6; fin_cases i6
              rotate_left 3
              · intro _
                apply descend
                · decide +kernel
                intro i7; fin_cases i7
                all_goals decide +kernel
              all_goals decide +kernel
            all_goals decide +kernel
          all_goals decide +kernel
        all_goals decide +kernel
      rotate_left 2
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        rotate_left 3
        · intro _
          apply descend
          · decide +kernel
          intro i4; fin_cases i4
          all_goals decide +kernel
        all_goals decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

private theorem below4 : subtree CoxeterMatrix.E₈ e8 29 16 0 [4] = true := by
  apply descend
  · decide +kernel
  intro i0; fin_cases i0
  rotate_left 3
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 2
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        rotate_left 1
        · intro _
          apply descend
          · decide +kernel
          intro i4; fin_cases i4
          rotate_left 3
          · intro _
            apply descend
            · decide +kernel
            intro i5; fin_cases i5
            rotate_left 2
            · intro _
              apply descend
              · decide +kernel
              intro i6; fin_cases i6
              rotate_left 4
              · intro _
                apply descend
                · decide +kernel
                intro i7; fin_cases i7
                rotate_left 3
                · intro _
                  apply descend
                  · decide +kernel
                  intro i8; fin_cases i8
                  all_goals decide +kernel
                all_goals decide +kernel
              all_goals decide +kernel
            all_goals decide +kernel
          all_goals decide +kernel
        all_goals decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

private theorem below5 : subtree CoxeterMatrix.E₈ e8 29 32 0 [5] = true := by
  apply descend
  · decide +kernel
  intro i0; fin_cases i0
  rotate_left 4
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 3
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      rotate_left 2
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        · intro _
          apply descend
          · decide +kernel
          intro i4; fin_cases i4
          rotate_left 1
          · intro _
            apply descend
            · decide +kernel
            intro i5; fin_cases i5
            rotate_left 3
            · intro _
              apply descend
              · decide +kernel
              intro i6; fin_cases i6
              rotate_left 2
              · intro _
                apply descend
                · decide +kernel
                intro i7; fin_cases i7
                rotate_left 4
                · intro _
                  apply descend
                  · decide +kernel
                  intro i8; fin_cases i8
                  rotate_left 3
                  · intro _
                    apply descend
                    · decide +kernel
                    intro i9; fin_cases i9
                    all_goals decide +kernel
                  all_goals decide +kernel
                all_goals decide +kernel
              all_goals decide +kernel
            all_goals decide +kernel
          all_goals decide +kernel
        all_goals decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

private theorem below6 : subtree CoxeterMatrix.E₈ e8 29 64 0 [6] = true := by
  apply descend
  · decide +kernel
  intro i0; fin_cases i0
  rotate_left 5
  · intro _
    apply descend
    · decide +kernel
    intro i1; fin_cases i1
    rotate_left 4
    · intro _
      apply descend
      · decide +kernel
      intro i2; fin_cases i2
      rotate_left 3
      · intro _
        apply descend
        · decide +kernel
        intro i3; fin_cases i3
        all_goals decide +kernel
      all_goals decide +kernel
    all_goals decide +kernel
  all_goals decide +kernel

private theorem below7 : subtree CoxeterMatrix.E₈ e8 29 128 0 [7] = true := by
  decide +kernel

theorem check_e8 : census CoxeterMatrix.E₈ e8 30 = true := by
  apply at_root
  apply descend
  · decide +kernel
  intro i
  fin_cases i
  · exact fun _ => below0
  · exact fun _ => below1
  · exact fun _ => below2
  · exact fun _ => below3
  · exact fun _ => below4
  · exact fun _ => below5
  · exact fun _ => below6
  · exact fun _ => below7

theorem e8_classification (sys : CoxeterSystem CoxeterMatrix.E₈ W)
    {a : List (Fin 8)} (ra : sys.IsReduced a) (fc : FullyCommutative sys (sys.wordProd a)) :
    BalanceThird sys (Below sys (sys.wordProd a)) ↔ TemplateUnion (heap CoxeterMatrix.E₈ a) :=
  classify sys e8_correct (by rw [e8_count]; decide) check_e8 ra fc

end YiboGaoWeylConvexBalance.Automaton

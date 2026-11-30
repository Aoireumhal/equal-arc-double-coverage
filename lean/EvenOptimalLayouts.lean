import EvenMany
import SixCovered
import SixGapFamilies
import EvenFour

/-! Complete decision by widths for arbitrary real starts and every positive
even number of arcs. Conditions on the right only involve sorted phases. -/
namespace DoubleHits.RealCircle
open DoubleHits.RealSpacing MeasureTheory
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Six arcs below saturation, split at an actual uncovered open interval.
In the covered case the width 1/3 separates impossibility and two-fold tiling. -/
def sixGeometric (p : ℕ → ℝ) (w : ℝ) : Prop :=
  let x := ordered 6 p
  if ∃k:ℤ, x (k-1)+w<x k then ∃k:ℤ, x (k-1)+w<x k ∧ sixGapShape x k w
  else if w<1/3 then False else if w=1/3 then ∀i:ℤ, x (i+2)-x i=w
  else middleShape x w

theorem six_all_below_half {w : ℝ} (hw : 0<w) (hw1 : w≤1) (lo : 6*w<3)
    (p : ℕ → ℝ) : LayoutOptimal 6 w p ↔ sixGeometric p w := by
  classical
  have hx := ordered_mono (n:=6) (by decide) p
  have hp := ordered_period (n:=6) (by decide) p
  have ha := ordered_mem (n:=6) p
  have val : allWidthValue 6 w=2*w := by
    unfold allWidthValue lineC; norm_num [show ¬(3:ℝ)≤6*w by linarith]
  unfold sixGeometric
  dsimp only
  split
  · rename_i cut
    rw [layoutOptimal_sorted (by decide) hw.le hw1,val]
    constructor
    · intro h
      obtain ⟨k,hk⟩ := cut
      exact ⟨k,hk,six_gap_shape_of_guarantee hx hp ha hw hw1 hk.le h⟩
    · rintro ⟨k,hk,sh⟩
      exact six_guarantee_of_gap_shape hx hp ha hw hw1 hk.le sh
  · rename_i nocut
    have cover (i : ℤ) : gap (ordered 6 p) i≤w := by
      have h := not_lt.mp (fun h => nocut ⟨i+1,h⟩)
      simp only [show i+1-1=i by ring] at h
      unfold gap; linarith
    split
    · rename_i h
      exact ⟨fun opt => (not_lt_of_ge (six_covered_min_width hw.le hw1 lo p cover opt)) h,False.elim⟩
    · split
      · rename_i h; subst w; exact six_covered_boundary p cover
      · exact six_covered_layouts hw.le hw1 lo p cover


def evenShape (n : ℕ) (p : ℕ → ℝ) (w : ℝ) : Prop :=
  let x := ordered n p
  if n=2 ∨ w=0 then True
  else if n=4 then DoubleHits.EvenFour.fourShape p w
  else if (n:ℝ)*w=3 then ∀i:ℤ, x (i+3)-x i=w
  else if 3<(n:ℝ)*w then ∀i:ℤ, x (i+3)-x i≤w
  else if n=6 then sixGeometric p w
  else if (n:ℝ)*w<2 then paired x w
  else if (n:ℝ)*w=2 then ∀i:ℤ, x (i+2)-x i=w
  else middleShape x w

/-- The definition of optimality quantifies every competing guarantee and all labelled deletions. -/
theorem even_all_optimal_layouts {n : ℕ} (hn : 0<n) (he : n%2=0) {w : ℝ}
    (hw : 0≤w) (h1 : w≤1) (p : ℕ → ℝ) :
    LayoutOptimal n w p ↔ evenShape n p w := by
  unfold evenShape
  dsimp only
  split
  · rename_i h
    rcases h with rfl|rfl
    · simp [two_all_layouts hw h1 p]
    · simp [even_zero_layout hn he p]
  · rename_i nz
    have hn4 : 4≤n := by omega
    have wp : 0<w := lt_of_le_of_ne hw (fun h => nz (Or.inr h.symm))
    split
    · rename_i h; subst n
      have sorted_iff : LayoutOptimal 4 w p ↔
          ∀i<4, allWidthValue 4 w≤volume.real (survives 4 (phases p) w i) := by
        obtain ⟨att,upper⟩ := exact_value_all_windows (n:=4) (by decide) hw h1
        exact ⟨fun h => h _ att, fun h r hr i hi => (upper hr).trans (h i hi)⟩
      exact sorted_iff.trans (DoubleHits.EvenFour.four_optimal_iff p hw h1)
    · split
      · exact general_critical_layouts hn4 hw h1 (by assumption) p
      · split
        · exact general_wide_layouts hn4 hw h1 (by linarith) p
        · rename_i h
          have hi : (n:ℝ)*w<3 := lt_of_le_of_ne (not_lt.mp h) (by assumption)
          split
          · rename_i h6; subst n
            exact six_all_below_half wp h1 (by simpa using hi) p
          · have n8 : 8≤n := by omega
            split
            · exact even_strict_short_layouts n8 he wp h1 (by assumption) p
            · split
              · exact even_two_boundary_layouts n8 he wp h1 (by assumption) p
              · exact even_middle_layouts n8 hw h1 (by linarith) hi p

#print axioms even_all_optimal_layouts
end
end DoubleHits.RealCircle

import EvenShort
import EvenPairs
import EvenMiddle
import EvenObjective

namespace DoubleHits.RealCircle
open MeasureTheory DoubleHits.RealSpacing Function
noncomputable section

def sixShape (x : ℤ → ℝ) (w : ℝ) : Prop :=
  noSolo x w ∧ (∀ i, w ≤ x (i+3)-x i) ∧
    ∀ i:ℕ, i<6 → ∀ j:ℕ, j<6 →
      pairLength x w ((i:ℤ)-1)+pairLength x w i =
      pairLength x w ((j:ℤ)-1)+pairLength x w j

def middleShape (x : ℤ → ℝ) (w : ℝ) : Prop :=
  (∀ i, x (i+2)-x i≤w) ∧ (∀ i, w≤x (i+3)-x i) ∧ Periodic (threeSpan x) 2

theorem six_layouts {w : ℝ} (hw : 0≤w) (hw1 : w≤1) (lo : 6*w<3) (p : ℕ → ℝ) :
    LayoutOptimal 6 w p ↔ sixShape (ordered 6 p) w := by
  have val : allWidthValue 6 w=2*w := by
    unfold allWidthValue lineC
    norm_num [show ¬(3:ℝ)≤6*w by linarith]
  rw [layoutOptimal_sorted (by decide) hw hw1,val]
  exact six_short_geometry (ordered_mono (by decide) p) (ordered_period (by decide) p)
    (ordered_mem p) hw hw1

private theorem short_even_value {n : ℕ} (hn : 8≤n) (he : n%2=0) {w : ℝ}
    (hs : (n:ℝ)*w≤2) : allWidthValue n w=((n:ℝ)/2-1)*w := by
  simp only [allWidthValue,ite_eq_right (show ¬ n≤2 by omega),ite_eq_right (show n≠3 by omega),
    ite_eq_right (show ¬(3:ℝ)≤n*w by linarith), ite_eq_right (show n≠4 by omega),he,ite_true]
  split
  · rename_i h
    have eq : (n:ℝ)*w=2 := le_antisymm hs h
    have npos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    unfold lineC; field_simp
    nlinarith [congrArg (fun t:ℝ => t*(n:ℝ)) eq]
  · rfl

theorem even_strict_short_layouts {n : ℕ} (hn : 8≤n) (he : n%2=0) {w : ℝ}
    (hw : 0<w) (hw1 : w≤1) (hs : (n:ℝ)*w<2) (p : ℕ → ℝ) :
    LayoutOptimal n w p ↔ paired (ordered n p) w := by
  rw [layoutOptimal_sorted (by omega) hw.le hw1,short_even_value hn he hs.le]
  exact (large_short_geometry (by omega) (ordered_mono (by omega) p)
    (ordered_period (by omega) p) (ordered_mem p) hw.le hw1).trans
    (paired_iff_short (by omega) (ordered_mono (by omega) p) (ordered_period (by omega) p) hw hs)

theorem even_two_boundary_layouts {n : ℕ} (hn : 8≤n) (he : n%2=0) {w : ℝ}
    (hw : 0<w) (hw1 : w≤1) (hs : (n:ℝ)*w=2) (p : ℕ → ℝ) :
    LayoutOptimal n w p ↔ ∀i:ℤ, ordered n p (i+2)-ordered n p i=w := by
  rw [layoutOptimal_sorted (by omega) hw.le hw1,short_even_value hn he hs.le]
  exact (large_short_geometry (by omega) (ordered_mono (by omega) p)
    (ordered_period (by omega) p) (ordered_mem p) hw.le hw1).trans
    (two_tiling_at_mean (by omega) (ordered_mono (by omega) p) (ordered_period (by omega) p) hw hs)

theorem even_middle_layouts {n : ℕ} (hn : 8≤n) {w : ℝ}
    (hw : 0≤w) (hw1 : w≤1) (lo : 2≤(n:ℝ)*w) (hi : (n:ℝ)*w<3) (p : ℕ → ℝ) :
    LayoutOptimal n w p ↔ middleShape (ordered n p) w := by
  rw [layoutOptimal_sorted (by omega) hw hw1,show allWidthValue n w=lineC n w by
    simp [allWidthValue,show ¬n≤2 by omega,show n≠3 by omega,not_le.mpr hi,lo]]
  exact middle_classification (by omega) (ordered_mono (by omega) p)
    (ordered_period (by omega) p) (ordered_mem p) hw hw1

end
end DoubleHits.RealCircle

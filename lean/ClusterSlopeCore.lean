import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic certificates for the random deletion bound and the cluster cutoff. -/
namespace ClusterSlopeCore
open scoped BigOperators

/-- A unimodal sequence centered on its average has no positive prefix
if its last term is nonnegative. -/
theorem unimodal_nonpositive_prefix (A : ℕ → ℝ) {t pivot d : ℕ}
    (hd : d ≤ t) (hTotal : ∑ i ∈ Finset.range t, A i = 0)
    (hLast : 0 ≤ A (t-1))
    (hUp : ∀ i j, i ≤ j → j ≤ pivot → A i ≤ A j)
    (hDown : ∀ i j, pivot ≤ i → i ≤ j → j < t → A j ≤ A i) :
    (∑ i ∈ Finset.range d, A i) ≤ 0 := by
  classical
  by_contra! h
  have hEntry : ∃ i < d, 0 < A i := by
    by_contra! hNoEntry
    exact (not_le_of_gt h) (Finset.sum_nonpos fun i hi => hNoEntry i (Finset.mem_range.mp hi))
  obtain ⟨i, hi, hPos⟩ := hEntry
  have hSuffix : 0 ≤ ∑ j ∈ Finset.Ico d t, A j := by
    apply Finset.sum_nonneg
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    by_cases hBefore : j ≤ pivot
    · exact hPos.le.trans (hUp i j (by omega) hBefore)
    · exact hLast.trans (hDown j (t-1) (by omega) (by omega) (by omega))
  rw [← Finset.sum_range_add_sum_Ico A hd] at hTotal
  linarith

theorem increment_ratio_test (n k s d : ℝ) :
    (d-s+1)*(n-d) ≤ d*(k+s-d) ↔ d*(n-k-1) ≤ (s-1)*n := by
  constructor <;> intro h <;> nlinarith only [h]

theorem three_cluster_windows_exceed_budget (g a s k : ℝ)
    (hStep : g*a = k+s) (hCluster : 2*s-2 ≤ g) :
    k < g*(a+1)-3*(s-1) := by
  nlinarith

#print axioms unimodal_nonpositive_prefix
#print axioms increment_ratio_test
#print axioms three_cluster_windows_exceed_budget
end ClusterSlopeCore

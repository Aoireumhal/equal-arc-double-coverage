import RealCircle
import RealNoGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Set MeasureTheory
namespace DoubleHits.RealCircle
noncomputable section
open Classical
attribute [local instance] propDecidable

/-- Threshold and target, with the number of arcs equal to 2m+1. -/
def switchWidth (m : ℕ) : ℝ := (m:ℝ)*(2*m-1) / ((2*m+1)*(m^2-1))
def shortValue (m : ℕ) (w : ℝ) := ((m:ℝ)-1+1/m)*w

theorem below_switch {m : ℕ} {w : ℝ} (hm : 2 ≤ m) (h : w < switchWidth m) :
    (((2*m+1:ℕ):ℝ)-2)*(w-1/((2*m+1:ℕ):ℝ)) < shortValue m w := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hp : (0:ℝ) < (2*m+1)*((m:ℝ)^2-1) := by
    apply mul_pos (by linarith); nlinarith [sq_nonneg ((m:ℝ)-2)]
  have := (lt_div_iff₀ hp).mp h
  unfold shortValue
  push_cast
  field_simp [show (0:ℝ)<2*m+1 by linarith, hm0]
  nlinarith

theorem support_fits {m : ℕ} {w : ℝ} (hm : 2 ≤ m) (h : w < switchWidth m) :
    (m:ℝ)*w < 1 := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hp : (0:ℝ) < (2*m+1)*((m:ℝ)^2-1) := by
    apply mul_pos (by linarith); nlinarith [sq_nonneg ((m:ℝ)-2)]
  have u : switchWidth m ≤ 1/(m:ℝ) := by
    unfold switchWidth
    apply (div_le_div_iff₀ hp hm0).2
    nlinarith [sq_nonneg ((m:ℝ)-2)]
  have := (lt_div_iff₀ hm0).mp (lt_of_lt_of_le h u)
  linarith

def family {n : ℕ} (a : ℕ → ℝ) (w : ℝ) (i : Fin n) : Set ℝ :=
  (rotate (a i)) ⁻¹' Ico 0 w

theorem arc_measurable {n : ℕ} (a : ℕ → ℝ) (w : ℝ) (i : Fin n) :
    MeasurableSet (family a w i) := by
  apply measurableSet_Ico.preimage
  apply Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.add measurable_id) (measurable_const.add measurable_id)

private theorem chart_real (s : Set ℝ) :
    (volume.restrict chart).real s = volume.real (chart ∩ s) := by
  unfold Measure.real
  rw [Measure.restrict_apply' (show MeasurableSet chart from measurableSet_Ico), inter_comm]

theorem arc_length {n : ℕ} {a : ℕ → ℝ} {w : ℝ}
    (ha : ∀ i<n, a i ∈ chart) (hw : 0 ≤ w) (hw1 : w ≤ 1) (i : Fin n) :
    (volume.restrict chart).real (family a w i) = w := by
  rw [chart_real, Measure.real, family, volume_preimage_rotate _ (ha i i.isLt)]
  have sub : Ico (0:ℝ) w ⊆ chart := Ico_subset_Ico le_rfl hw1
  rw [inter_eq_right.mpr sub]
  change volume.real (Ico 0 w) = _
  rw [Real.volume_real_Ico_of_le hw, sub_zero]

theorem map_hits {n : ℕ} {a : ℕ → ℝ} {w y : ℝ}
    (ha : ∀ i<n, a i ∈ chart) (hy : y ∈ chart) :
    (RealNoGap.hits (family (n:=n) a w) y).map Fin.valEmbedding = hits n a w y := by
  classical
  ext k
  simp only [Finset.mem_map, Fin.valEmbedding_apply, RealNoGap.hits, Finset.mem_filter,
    Finset.mem_univ, true_and, family, mem_preimage, mem_Ico, mem_hits]
  constructor
  · rintro ⟨i,⟨_,h⟩,rfl⟩
    exact ⟨i.isLt,h⟩
  · rintro ⟨hk,hh⟩
    exact ⟨⟨k,hk⟩,⟨(rotate_mem (ha k hk) hy).1,hh⟩,rfl⟩

theorem deletion_length {n : ℕ} {a : ℕ → ℝ} {w : ℝ}
    (ha : ∀ i<n, a i ∈ chart) (i : Fin n) :
    (volume.restrict chart).real (RealNoGap.success (family a w) i) =
    volume.real (survives n a w i) := by
  rw [chart_real]
  congr 1
  ext y
  by_cases hy : y ∈ chart
  · have e := map_hits (w:=w) ha hy
    have er := congrArg (fun s : Finset ℕ => (s.erase i.val).card) e
    change ((RealNoGap.hits (family (n:=n) a w) y).map Fin.valEmbedding |>.erase (Fin.valEmbedding i)).card = _ at er
    rw [← Finset.map_erase, Finset.card_map] at er
    simp [survives, RealNoGap.success, hy, er]
  · simp [survives,hy]

/-- An actual uncovered phase must exist whenever every deletion attains
the short-branch target.  This is a point of the original (uncut) circle. -/
theorem exists_cut {m : ℕ} {w : ℝ} {a : ℕ → ℝ}
    (hm : 2 ≤ m) (hw : 0 < w) (hshort : w < switchWidth m)
    (ha : ∀ i<2*m+1, a i ∈ chart)
    (hg : ∀ i<2*m+1, shortValue m w ≤ volume.real (survives (2*m+1) a w i)) :
    ∃ c ∈ chart, hits (2*m+1) a w c = ∅ := by
  classical
  by_contra! h
  let μ : Measure ℝ := volume.restrict chart
  let : IsProbabilityMeasure μ := ⟨by simp [μ,chart,Real.volume_Ico]⟩
  have hw1 : w ≤ 1 := by
    have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [support_fits hm hshort, mul_nonneg (show (0:ℝ) ≤ (m:ℝ)-1 by linarith) hw.le]
  have hng : ∀ᵐ y ∂μ, 1 ≤ (RealNoGap.hits (family (n:=2*m+1) a w) y).card := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=chart) measurableSet_Ico] with y hy
    have hh := congrArg Finset.card (map_hits (w:=w) ha hy)
    rw [Finset.card_map] at hh
    rw [hh]
    exact Finset.card_pos.mpr (h y hy)
  have hb := RealNoGap.bound μ (family (n:=2*m+1) a w) (by omega) (arc_measurable a w)
    w (shortValue m w) (arc_length ha hw.le hw1) hng (fun i => by
      change _ ≤ (volume.restrict chart).real _
      rw [deletion_length ha]; exact hg _ i.isLt)
  exact (not_lt_of_ge hb) (below_switch hm hshort)

end
end DoubleHits.RealCircle

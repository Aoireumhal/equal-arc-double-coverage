import RealCircle
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Exact deletion losses for labelled real arcs on the unit circle.
The identities do not require an uncovered point or sorted/distinct starts. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
open scoped BigOperators
noncomputable section

/-- Chart points covered by at least k visits. -/
def phaseLevel (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (k : ℕ) : Set ℝ :=
  chart ∩ {y | k ≤ (hits n a w y).card}

/-- Points with exactly two original hits, one being the deleted label. -/
def lossSet (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (i : ℕ) : Set ℝ :=
  (phaseLevel n a w 2 \ phaseLevel n a w 3) ∩ {y | i ∈ hits n a w y}

theorem measurable_phaseHits (n : ℕ) (a : ℕ → ℝ) (w : ℝ) : Measurable (hits n a w) := by
  apply measurable_finset_iff.mpr
  intro i
  apply measurableSet_setOfPred.mp
  by_cases hi : i<n
  · have rot : Measurable (rotate (a i)) := by
      exact Measurable.piecewise measurableSet_Iio (measurable_const.add measurable_id)
        (measurable_const.add measurable_id)
    simpa [mem_hits,hi] using (measurableSet_lt rot (measurable_const (a:=w)))
  · simp [mem_hits,hi]

theorem measurable_phaseLevel (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (k : ℕ) :
    MeasurableSet (phaseLevel n a w k) := by
  apply measurableSet_Ico.inter
  exact (MeasurableSet.of_discrete : MeasurableSet {s : Finset ℕ | k≤s.card}).preimage
    (measurable_phaseHits n a w)

theorem measurable_lossSet (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (i : ℕ) :
    MeasurableSet (lossSet n a w i) :=
  ((measurable_phaseLevel n a w 2).diff (measurable_phaseLevel n a w 3)).inter
    ((MeasurableSet.of_discrete : MeasurableSet {s : Finset ℕ | i ∈ s}).preimage
      (measurable_phaseHits n a w))

/-- Pointwise identity, including the cut of the chart and all endpoints. -/
theorem survives_eq_sdiff_loss (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (i : ℕ) :
    survives n a w i = phaseLevel n a w 2 \ lossSet n a w i := by
  ext y
  simp only [survives, lossSet, phaseLevel, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_sdiff]
  by_cases hi : i ∈ hits n a w y
  · rw [Finset.card_erase_of_mem hi]
    by_cases hy : y ∈ chart <;> simp only [hi, hy, true_and, and_true, false_and,
      not_false_eq_true]
    omega
  · rw [Finset.erase_eq_of_notMem hi]
    simp only [hi, and_false, not_false_eq_true, and_true]

theorem volume_survives_eq_sub_loss (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (i : ℕ) :
    volume.real (survives n a w i) =
      volume.real (phaseLevel n a w 2) - volume.real (lossSet n a w i) := by
  rw [survives_eq_sdiff_loss]
  exact measureReal_sdiff (fun _ hy => hy.1.1) (measurable_lossSet n a w i)
    (measure_ne_top_of_subset inter_subset_left (measure_Ico_lt_top.ne : volume chart ≠ ⊤))

/-- Each point of depth exactly two is lost under exactly two deletions.
Integrating yields the global identity for actual real Lebesgue lengths. -/
theorem sum_volume_loss (n : ℕ) (a : ℕ → ℝ) (w : ℝ) :
    ∑ i ∈ Finset.range n, volume.real (lossSet n a w i) =
      2 * (volume.real (phaseLevel n a w 2) - volume.real (phaseLevel n a w 3)) := by
  classical
  let E := phaseLevel n a w 2 \ phaseLevel n a w 3
  let L := lossSet n a w
  have eMeas : MeasurableSet E := (measurable_phaseLevel n a w 2).diff (measurable_phaseLevel n a w 3)
  have lMeas (i : ℕ) : MeasurableSet (L i) := measurable_lossSet n a w i
  have lFin (i : ℕ) : volume (L i) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hy => hy.1.1.1) (measure_Ico_lt_top.ne : volume chart ≠ ⊤)
  have lint (i : ℕ) : Integrable ((L i).indicator (1 : ℝ → ℝ)) volume :=
    (integrableOn_const (lFin i)).integrable_indicator (lMeas i)
  have atPoint (y : ℝ) :
      (∑ i ∈ Finset.range n, (L i).indicator (1 : ℝ → ℝ) y) =
      2 * E.indicator (1 : ℝ → ℝ) y := by
    by_cases he : y∈E
    · have h2 : (hits n a w y).card = 2 := by
        obtain ⟨⟨hy,low⟩,no⟩ := he
        change 2 ≤ (hits n a w y).card at low
        have high : ¬3≤(hits n a w y).card := fun h => no ⟨hy,h⟩
        omega
      have iffL (i : ℕ) : y∈L i ↔ i∈hits n a w y := and_iff_right he
      have filter : (Finset.range n).filter (fun i => i∈hits n a w y) = hits n a w y := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact and_iff_right_of_imp fun hi => (mem_hits.mp hi).1
      simp only [Set.indicator_apply,iffL,he,ite_true,Pi.one_apply,Finset.sum_boole,filter,h2]
      norm_num
    · have noL (i : ℕ) : y∉L i := fun h => he h.1
      simp [he,noL]
  have integ := congrArg (fun f : ℝ → ℝ => ∫ y, f y)
    (funext atPoint)
  change (∫ y, ∑ i ∈ Finset.range n, (L i).indicator (1 : ℝ → ℝ) y) =
    ∫ y, 2 * E.indicator (1 : ℝ → ℝ) y at integ
  rw [integral_finsetSum _ (fun i _ => lint i),integral_const_mul,integral_indicator_one eMeas] at integ
  simp_rw [integral_indicator_one (lMeas _)] at integ
  have sub : phaseLevel n a w 3 ⊆ phaseLevel n a w 2 := fun _ h =>
    ⟨h.1,le_trans (by decide : 2≤3) h.2⟩
  have lenE : volume.real E = volume.real (phaseLevel n a w 2) -
      volume.real (phaseLevel n a w 3) :=
    measureReal_sdiff sub (measurable_phaseLevel n a w 3)
      (measure_ne_top_of_subset inter_subset_left (measure_Ico_lt_top.ne : volume chart ≠ ⊤))
  rw [lenE] at integ
  exact integ

#print axioms survives_eq_sdiff_loss
#print axioms volume_survives_eq_sub_loss
#print axioms sum_volume_loss
end
end DoubleHits.RealCircle

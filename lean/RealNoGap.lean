import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The no-gap estimate is measure-theoretic and does not use the ordering of the arcs. -/
open MeasureTheory Finset Set
open scoped BigOperators
namespace RealNoGap
noncomputable section
open Classical
attribute [local instance] propDecidable

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

def hits (F : Fin n → Set X) (x : X) : Finset (Fin n) :=
  univ.filter fun i => x ∈ F i

def success (F : Fin n → Set X) (i : Fin n) : Set X :=
  {x | 2 ≤ ((hits F x).erase i).card}

private theorem tally (S : Finset (Fin n)) (hn : 4 ≤ n) (hS : 1 ≤ S.card) :
    (∑ i : Fin n, if 2 ≤ (S.erase i).card then (1 : ℝ) else 0) ≤
      ((n : ℝ) - 2) * ((S.card : ℝ) - 1) := by
  classical
  by_cases h : S.card = 1
  · have hz (i : Fin n) : ¬2 ≤ (S.erase i).card := by
      have := Finset.card_le_card (Finset.erase_subset i S)
      omega
    simp [hz, h]
  by_cases ht : S.card = 2
  · have he (i : Fin n) : 2 ≤ (S.erase i).card ↔ i ∉ S := by
      by_cases hi : i ∈ S <;> simp [hi, Finset.card_erase_of_mem, ht]
    have hc : (univ.filter fun i : Fin n => i ∉ S) = (Finset.univ : Finset (Fin n)) \ S := by ext; simp
    simp only [he, Finset.sum_boole, hc, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, ht, Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat]
    norm_num
  · have h3 : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show 3 ≤ S.card by omega)
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split <;> norm_num
      _ = n := by simp
      _ ≤ _ := by nlinarith [mul_nonneg (show (0:ℝ) ≤ (n:ℝ)-2 by linarith)
                          (show (0:ℝ) ≤ (S.card:ℝ)-3 by linarith)]

omit [MeasurableSpace X] in
private theorem real_depth (F : Fin n → Set X) (x : X) :
    ((hits F x).card : ℝ) = ∑ i, (F i).indicator (1 : X → ℝ) x := by
  simp [hits, Set.indicator_apply]

theorem measurable_success (F : Fin n → Set X) (hF : ∀ i, MeasurableSet (F i)) (i : Fin n) :
    MeasurableSet (success F i) := by
  let s := (univ : Finset (Fin n)).erase i
  have eq (x : X) : ((hits F x).erase i).card = ∑ j ∈ s, (F j).indicator (1 : X → ℕ) x := by
    have hh : (hits F x).erase i = s.filter (fun j => x ∈ F j) := by
      ext k; simp [hits, s]
    simp [hh, Set.indicator_apply]
  change MeasurableSet {x | 2 ≤ ((hits F x).erase i).card}
  simp_rw [eq]
  apply measurableSet_le measurable_const
  exact Finset.measurable_fun_sum _ fun j _ => measurable_one.indicator (hF j)

/-- A layout with no gap in a unit-measure space scores at most (n-2)(w-1/n).
The hypothesis on r means exactly that every single deletion guarantees length r. -/
theorem bound (μ : Measure X) [IsProbabilityMeasure μ] (F : Fin n → Set X)
    (hn : 4 ≤ n) (hF : ∀ i, MeasurableSet (F i)) (w r : ℝ)
    (width : ∀ i, μ.real (F i) = w)
    (noGap : ∀ᵐ x ∂μ, 1 ≤ (hits F x).card)
    (guarantee : ∀ i, r ≤ μ.real (success F i)) :
    r ≤ ((n : ℝ) - 2) * (w - 1 / n) := by
  classical
  let U (i : Fin n) := (F i).indicator (1 : X → ℝ)
  let V (i : Fin n) := (success F i).indicator (1 : X → ℝ)
  have hu (i : Fin n) : Integrable (U i) μ :=
    (integrable_const (1 : ℝ)).indicator (hF i)
  have hv (i : Fin n) : Integrable (V i) μ :=
    (integrable_const (1 : ℝ)).indicator (measurable_success F hF i)
  have hmono : ∀ᵐ x ∂μ, (∑ i, V i x) ≤ ((n : ℝ)-2)*((∑ i, U i x)-1) := by
    filter_upwards [noGap] with x hx
    convert tally (hits F x) hn hx using 1
    · simp [V, success, Set.indicator_apply]
    · rw [real_depth]
  have h := integral_mono_ae (integrable_finsetSum _ (fun i _ => hv i))
    (((integrable_finsetSum _ (fun i _ => hu i)).sub (integrable_const (1:ℝ))).const_mul
       ((n : ℝ)-2)) hmono
  have hU (i : Fin n) : ∫ x, U i x ∂μ = w := (integral_indicator_one (hF i)).trans (width i)
  have hV (i : Fin n) : r ≤ ∫ x, V i x ∂μ := by
    simpa only [V, integral_indicator_one (measurable_success F hF i)] using guarantee i
  change (∫ x, ∑ i, V i x ∂μ) ≤ ∫ x, ((n : ℝ) - 2) * ((∑ i, U i x) - 1) ∂μ at h
  rw [integral_finsetSum _ (fun i _ => hv i), integral_const_mul,
    integral_sub (integrable_finsetSum _ fun i _ => hu i) (integrable_const (1:ℝ)),
    integral_finsetSum _ (fun i _ => hu i)] at h
  simp only [hU, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_const, probReal_univ, one_smul] at h
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hV i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (mul_le_mul_iff_right₀ hn').mp
  calc
    _ ≤ _ := hsum.trans h
    _ = _ := by field_simp

end
end RealNoGap

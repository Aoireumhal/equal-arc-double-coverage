import CircleBranch

/-! Uniform upper bounds for single deletion and double coverage. -/
open MeasureTheory Set Finset
open scoped BigOperators

namespace RealNoGap
noncomputable section
open Classical
attribute [local instance] propDecidable

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

def tallyAt (S : Finset (Fin n)) : ℝ :=
  ∑ i : Fin n, if 2 ≤ (S.erase i).card then (1 : ℝ) else 0

lemma tally_small (S : Finset (Fin n)) (hs : S.card ≤ 1) : tallyAt S = 0 := by
  have hh (i : Fin n) : ¬2 ≤ (S.erase i).card := by
    have := Finset.card_le_card (Finset.erase_subset i S)
    omega
  simp [tallyAt, hh]

lemma tally_two (S : Finset (Fin n)) (hs : S.card = 2) : tallyAt S = (n : ℝ)-2 := by
  have hn : 2 ≤ n := by simpa [hs] using Finset.card_le_univ S
  have he (i : Fin n) : 2 ≤ (S.erase i).card ↔ i ∉ S := by
    by_cases hi : i ∈ S <;> simp [hi, Finset.card_erase_of_mem, hs]
  have hc : (univ.filter fun i : Fin n => i ∉ S) = (univ : Finset (Fin n)) \ S := by
    ext
    simp
  simp only [tallyAt, he, Finset.sum_boole, hc, Finset.card_sdiff_of_subset (subset_univ S),
    card_univ, Fintype.card_fin, hs, Nat.cast_sub hn, Nat.cast_ofNat]

lemma tally_le (S : Finset (Fin n)) : tallyAt S ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp

/-- Any affine upper bound on the pointwise number of successful deletions integrates. -/
theorem affine_bound (μ : Measure X) [IsProbabilityMeasure μ] (F : Fin n → Set X)
    (hn : 0 < n) (hF : ∀ i, MeasurableSet (F i)) {w r A B : ℝ}
    (width : ∀ i, μ.real (F i) = w) (hg : ∀ i, r ≤ μ.real (success F i))
    (majorant : ∀ᵐ x ∂μ,
      (∑ i : Fin n, if 2 ≤ ((hits F x).erase i).card then (1:ℝ) else 0)
        ≤ A * (hits F x).card + B) :
    r ≤ A*w + B/n := by
  classical
  let U (i : Fin n) := (F i).indicator (1 : X → ℝ)
  let V (i : Fin n) := (success F i).indicator (1 : X → ℝ)
  have hu (i : Fin n) : Integrable (U i) μ :=
    (integrable_const (1 : ℝ)).indicator (hF i)
  have hv (i : Fin n) : Integrable (V i) μ :=
    (integrable_const (1 : ℝ)).indicator (measurable_success F hF i)
  have hm : ∀ᵐ x ∂μ, ∑ i, V i x ≤ A * (∑ i, U i x) + B := by
    filter_upwards [majorant] with x hx
    convert hx using 1
    · simp [V, success, Set.indicator_apply]
    · simp [U, hits, Set.indicator_apply]
  have h := integral_mono_ae (integrable_finsetSum _ fun i _ => hv i)
      (((integrable_finsetSum _ fun i _ => hu i).const_mul A).add (integrable_const B)) hm
  have hU (i : Fin n) : ∫ x, U i x ∂μ = w := (integral_indicator_one (hF i)).trans (width i)
  have hV (i : Fin n) : r ≤ ∫ x, V i x ∂μ := by
    simpa only [V, integral_indicator_one (measurable_success F hF i)] using hg i
  change (∫ x, ∑ i, V i x ∂μ) ≤ ∫ x, A * (∑ i, U i x) + B ∂μ at h
  rw [integral_finsetSum _ (fun i _ => hv i),
    integral_add ((integrable_finsetSum _ fun i _ => hu i).const_mul A) (integrable_const B),
    integral_const_mul, integral_finsetSum _ (fun i _ => hu i)] at h
  simp only [hU, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_const, probReal_univ, one_smul] at h
  have hs := Finset.sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => hV i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ hn').mp
  calc
    _ ≤ _ := hs.trans h
    _ = _ := by field_simp

/-- No coverage assumption is needed when at least six labels are present. -/
theorem first_affine (μ : Measure X) [IsProbabilityMeasure μ] (F : Fin n → Set X)
    (hn : 6 ≤ n) (hF : ∀ i, MeasurableSet (F i)) {w r : ℝ}
    (width : ∀ i, μ.real (F i) = w) (hg : ∀ i, r ≤ μ.real (success F i)) :
    r ≤ ((n:ℝ)/2-1)*w := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  have h := affine_bound μ F (by omega) hF (A := (n:ℝ)/2-1) (B := 0) width hg (by
    apply Filter.Eventually.of_forall
    intro x
    let S := hits F x
    change tallyAt S ≤ ((n:ℝ)/2-1) * (S.card:ℝ) + 0
    by_cases h1 : S.card ≤ 1
    · rw [tally_small S h1, add_zero]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    by_cases h2 : S.card = 2
    · rw [tally_two S h2, h2]
      push_cast
      ring_nf
      rfl
    have h3 : (3:ℝ) ≤ S.card := by exact_mod_cast (show 3 ≤ S.card by omega)
    nlinarith [tally_le S, mul_nonneg (show (0:ℝ) ≤ (n:ℝ)/2-1 by linarith)
                                   (show (0:ℝ) ≤ (S.card:ℝ)-3 by linarith)])
  simpa using h

/-- The third affine bound holds at depth zero for n ≥ 6 and at positive depth for n ≥ 4. -/
theorem third_affine (μ : Measure X) [IsProbabilityMeasure μ] (F : Fin n → Set X)
    (hn : 4 ≤ n) (hF : ∀ i, MeasurableSet (F i)) {w r : ℝ}
    (width : ∀ i, μ.real (F i) = w) (hg : ∀ i, r ≤ μ.real (success F i))
    (enough : 6 ≤ n ∨ ∀ᵐ x ∂μ, 1 ≤ (hits F x).card) :
    r ≤ 2*w+1-6/n := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have point : ∀ᵐ x ∂μ, 6 ≤ n ∨ 1 ≤ (hits F x).card := by
    rcases enough with h | h
    · exact Filter.Eventually.of_forall fun _ => Or.inl h
    · exact h.mono fun _ hx => Or.inr hx
  have h := affine_bound μ F (by omega) hF (A := 2) (B := (n:ℝ)-6) width hg (by
    filter_upwards [point] with x hx
    let S := hits F x
    change 6 ≤ n ∨ 1 ≤ S.card at hx
    change tallyAt S ≤ 2*(S.card:ℝ) + ((n:ℝ)-6)
    by_cases h1 : S.card ≤ 1
    · rw [tally_small S h1]
      rcases hx with h | h
      · have : (6:ℝ) ≤ n := by exact_mod_cast h
        linarith [Nat.cast_nonneg (α:=ℝ) S.card]
      · have : (1:ℝ) ≤ S.card := by exact_mod_cast h
        linarith
    by_cases h2 : S.card = 2
    · rw [tally_two S h2, h2]
      push_cast
      linarith
    have : (3:ℝ) ≤ S.card := by exact_mod_cast (show 3 ≤ S.card by omega)
    linarith [tally_le S])
  refine h.trans_eq ?_
  field_simp [show (n:ℝ) ≠ 0 by linarith]
  ring

end
end RealNoGap

namespace DoubleHits.RealLine
open Set MeasureTheory

/-- Delete the rightmost of four sorted visits. Any point hit by two of the
three remaining visits lies in the middle window. -/
theorem four_gap_line {a : ℕ → ℝ} {w r : ℝ} (ha : Monotone a) (hw : 0 ≤ w)
    (h : ∀ i<4, r ≤ volume.real (survives 4 a w i)) : r ≤ w := by
  have subset : survives 4 a w 3 ⊆ Ico (a 1) (a 1 + w) := by
    intro y hy
    change 1 < ((hits 4 a w y).erase 3).card at hy
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hy
    obtain ⟨hi3,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hj3,hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨hi4,hil,hir⟩ := mem_hits.mp hi
    obtain ⟨hj4,hjl,hjr⟩ := mem_hits.mp hj
    constructor
    · rcases (show 1 ≤ i ∨ 1 ≤ j by omega) with h|h
      · exact (ha h).trans hil
      · exact (ha h).trans hjl
    · rcases (show i ≤ 1 ∨ j ≤ 1 by omega) with h|h
      · exact hir.trans_le (add_le_add_left (ha h) w)
      · exact hjr.trans_le (add_le_add_left (ha h) w)
  have bound := (h 3 (by decide)).trans (measureReal_mono subset measure_Ico_lt_top.ne)
  rw [Real.volume_real_Ico_of_le (by linarith)] at bound
  linarith

end DoubleHits.RealLine

namespace DoubleHits.RealCircle
noncomputable section
open Classical
attribute [local instance] propDecidable

variable {n : ℕ} {a : ℕ → ℝ} {w r : ℝ}

private instance chartProbability : IsProbabilityMeasure (volume.restrict chart) :=
  ⟨by simp [chart, Real.volume_Ico]⟩

private lemma chart_guarantee (ha : ∀ i<n, a i ∈ chart)
    (hg : ∀ i<n, r ≤ volume.real (survives n a w i)) (i : Fin n) :
    r ≤ (volume.restrict chart).real (RealNoGap.success (family a w) i) := by
  rw [deletion_length ha]
  exact hg i i.isLt

/-- Every layout of six or more circular windows satisfies both affine bounds. -/
theorem all_general (hn : 6 ≤ n) (ha : ∀ i<n, a i ∈ chart)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hg : ∀ i<n, r ≤ volume.real (survives n a w i)) :
    r ≤ ((n:ℝ)/2-1)*w ∧ r ≤ 2*w+1-6/n :=
  ⟨RealNoGap.first_affine _ _ hn (arc_measurable a w) (arc_length ha hw hw1)
      (chart_guarantee ha hg),
   RealNoGap.third_affine _ _ (by omega) (arc_measurable a w) (arc_length ha hw hw1)
      (chart_guarantee ha hg) (Or.inl hn)⟩

/-- The no-gap assumption yields the second and third affine bounds from four windows on. -/
theorem all_nogap (hn : 4 ≤ n) (ha : ∀ i<n, a i ∈ chart)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hfull : ∀ y ∈ chart, 0 < (hits n a w y).card)
    (hg : ∀ i<n, r ≤ volume.real (survives n a w i)) :
    r ≤ ((n:ℝ)-2)*(w-1/n) ∧ r ≤ 2*w+1-6/n := by
  have hng : ∀ᵐ y ∂volume.restrict chart, 1 ≤ (RealNoGap.hits (family (n:=n) a w) y).card := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=chart) measurableSet_Ico] with y hy
    have h := congrArg Finset.card (map_hits (w:=w) ha hy)
    rw [Finset.card_map] at h
    rw [h]
    exact hfull y hy
  exact ⟨RealNoGap.bound _ _ hn (arc_measurable a w) w r (arc_length ha hw hw1)
      hng (chart_guarantee ha hg),
    RealNoGap.third_affine _ _ hn (arc_measurable a w) (arc_length ha hw hw1)
      (chart_guarantee ha hg) (Or.inr hng)⟩

theorem all_unit (hn : 1 ≤ n) (hg : ∀ i<n, r ≤ volume.real (survives n a w i)) :
    r ≤ 1 := by
  have hs : survives n a w 0 ⊆ chart := inter_subset_left
  have h := (hg 0 hn).trans (measureReal_mono hs (show volume chart ≠ ⊤ from measure_Ico_lt_top.ne))
  simpa [chart,Real.volume_real_Ico_of_le] using h

theorem small_survives_empty {i : ℕ} (hn : n ≤ 2) (hi : i<n) :
    survives n a w i = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have sub : hits n a w y ⊆ range n := fun j hj => mem_range.mpr (mem_hits.mp hj).1
  have h := Finset.card_le_card (Finset.erase_subset_erase i sub)
  rw [card_erase_of_mem (mem_range.mpr hi), card_range] at h
  have h2 : 2 ≤ ((hits n a w y).erase i).card := hy.2
  omega

theorem all_small (hn : 1 ≤ n) (hn2 : n ≤ 2) (hg : ∀ i<n, r ≤ volume.real (survives n a w i)) :
    r ≤ 0 := by
  simpa only [small_survives_empty hn2 hn, measureReal_empty] using hg 0 hn

/-- With three labels, deleting label 2 leaves simultaneous coverage by labels 0 and 1. -/
theorem all_three (ha : ∀ i<3, a i ∈ chart) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hg : ∀ i<3, r ≤ volume.real (survives 3 a w i)) : r ≤ w := by
  let F : Fin 3 → Set ℝ := family a w
  have hsub : RealNoGap.success F 2 ⊆ F 0 := by
    intro x hx
    by_contra h0
    have sub : RealNoGap.hits F x ⊆ Finset.univ.erase 0 := by
      intro j hj
      have : j ≠ 0 := by
        rintro rfl
        exact h0 (mem_filter.mp hj).2
      simp [this]
    have hle := Finset.card_le_card (erase_subset_erase 2 sub)
    have hone : (((univ : Finset (Fin 3)).erase 0).erase 2).card = 1 := by decide
    rw [hone] at hle
    change 2 ≤ ((RealNoGap.hits F x).erase 2).card at hx
    omega
  have hh := (chart_guarantee ha hg (2 : Fin 3)).trans (measureReal_mono (μ:=volume.restrict chart) hsub)
  exact hh.trans_eq (arc_length ha hw hw1 (0 : Fin 3))

/-- A genuine gap gives a linear ordering of the four windows. -/
theorem all_four_gap (ha : ∀ i<4, a i ∈ chart) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hcut : ∃ c ∈ chart, hits 4 a w c = ∅)
    (hg : ∀ i<4, r ≤ volume.real (survives 4 a w i)) : r ≤ w := by
  obtain ⟨c,hc,hcut⟩ := hcut
  obtain ⟨b,e,hb,he,_,_,hs⟩ := sorted_cut ha hc hw1 hcut
  apply RealLine.four_gap_line hb hw
  intro i hi
  rw [← hs i]
  exact hg _ ((he i).2 hi)

end
end DoubleHits.RealCircle

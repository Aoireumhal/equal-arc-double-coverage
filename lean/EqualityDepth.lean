import RealAllBounds
import RealLoss

/-! Equality in the two affine single-deletion bounds. -/
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

namespace RealNoGap
open Classical
attribute [local instance] propDecidable
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

theorem tally_large (S : Finset (Fin n)) (hs : 3 ≤ S.card) : tallyAt S = n := by
  have good (i : Fin n) : 2 ≤ (S.erase i).card := by
    by_cases hi : i ∈ S
    · rw [card_erase_of_mem hi]
      omega
    · simpa [hi] using (show 2 ≤ S.card by omega)
  simp [tallyAt,good]

/-- A sharp integrated affine bound forces both pointwise saturation almost everywhere
and equality of the individual success measures. These two conditions also suffice. -/
theorem affine_equality (μ : Measure X) [IsProbabilityMeasure μ] (F : Fin n → Set X)
    (hn : 0 < n) (hF : ∀ i, MeasurableSet (F i)) {w r A B : ℝ}
    (width : ∀ i, μ.real (F i) = w) (hr : n*r = A*(n*w)+B)
    (major : ∀ᵐ x ∂μ, tallyAt (hits F x) ≤ A * (hits F x).card + B) :
    (∀ i, r ≤ μ.real (success F i)) ↔
      (∀ᵐ x ∂μ, tallyAt (hits F x) = A * (hits F x).card + B) ∧
      ∀ i j, μ.real (success F i) = μ.real (success F j) := by
  let U (i : Fin n) := (F i).indicator (1 : X → ℝ)
  let V (i : Fin n) := (success F i).indicator (1 : X → ℝ)
  have hu (i : Fin n) : Integrable (U i) μ := (integrable_const (1:ℝ)).indicator (hF i)
  have hv (i : Fin n) : Integrable (V i) μ :=
    (integrable_const (1:ℝ)).indicator (measurable_success F hF i)
  let f := fun x : X => ∑ i, V i x
  let g := fun x : X => A*(∑ i, U i x)+B
  have hf : Integrable f μ := integrable_finsetSum _ fun i _ => hv i
  have hgi : Integrable g μ :=
    ((integrable_finsetSum _ fun i _ => hu i).const_mul A).add (integrable_const B)
  have ef (x : X) : f x = tallyAt (hits F x) := by simp [f,V,success,Set.indicator_apply,tallyAt]
  have eg (x : X) : g x = A * (hits F x).card + B := by simp [g,U,hits,Set.indicator_apply]
  have hfg : f ≤ᵐ[μ] g := major.mono fun x hx => by simpa only [ef,eg] using hx
  have ifval : (∫ x, f x ∂μ) = ∑ i, μ.real (success F i) := by
    rw [show (∫ x, f x ∂μ) = ∑ i, ∫ x, V i x ∂μ from integral_finsetSum _ fun i _ => hv i]
    simp only [V,integral_indicator_one (measurable_success F hF _)]
  have igval : (∫ x, g x ∂μ) = n*r := by
    rw [hr]
    dsimp only [g]
    rw [integral_add ((integrable_finsetSum _ fun i _ => hu i).const_mul A) (integrable_const B),
      integral_const_mul,integral_finsetSum _ fun i _ => hu i]
    simp only [U,integral_indicator_one (hF _),width,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,integral_const,probReal_univ,one_smul]
  have sat := integral_eq_iff_of_ae_le hf hgi hfg
  rw [ifval,igval] at sat
  constructor
  · intro hg
    have hi := integral_mono_ae hf hgi hfg
    rw [ifval,igval] at hi
    have hlo := Finset.sum_le_sum (s:=univ) fun i _ => hg i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hlo
    have eqs := le_antisymm hi hlo
    have heach : ∀ i, r = μ.real (success F i) := by
      have h := Finset.sum_eq_sum_iff_of_le (s:=univ) (fun i _ => hg i)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
      exact fun i => h.mp eqs.symm i (mem_univ i)
    refine ⟨(sat.mp eqs).mono ?_,fun i j => (heach i).symm.trans (heach j)⟩
    intro x hx
    simpa only [ef,eg] using hx
  · rintro ⟨hpt,hall⟩ i
    have hpt' : f =ᵐ[μ] g := hpt.mono fun x hx => by simpa only [ef,eg] using hx
    have he := sat.mpr hpt'
    have e : (∑ j, μ.real (success F j)) = ∑ _j : Fin n, μ.real (success F i) :=
      Finset.sum_congr rfl fun j _ => hall j i
    rw [e] at he
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    exact ((mul_right_inj' hn'.ne').mp he).symm.le

/-- At n ≥ 5 the first change of slope is strict above depth two. -/
theorem tally_B {n : ℕ} (S : Finset (Fin n)) (hn : 5 ≤ n) (hs : 1 ≤ S.card) :
    tallyAt S ≤ ((n:ℝ)-2)*(S.card:ℝ) - ((n:ℝ)-2) ∧
      (tallyAt S = ((n:ℝ)-2)*(S.card:ℝ) - ((n:ℝ)-2) ↔ S.card=1 ∨ S.card=2) := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h1 : S.card = 1
  · rw [tally_small S (by omega),h1]
    simp
  by_cases h2 : S.card = 2
  · rw [tally_two S h2,h2]
    push_cast
    constructor
    · linarith
    · simp
      ring
  have h3 : 3 ≤ S.card := by omega
  have h3' : (3:ℝ) ≤ S.card := by exact_mod_cast h3
  have hlt : (n:ℝ) < ((n:ℝ)-2)*(S.card:ℝ) - ((n:ℝ)-2) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (n:ℝ)-2 by linarith) (sub_nonneg.mpr h3')]
  rw [tally_large S h3]
  exact ⟨hlt.le, by simp [h1,h2,hlt.ne]⟩

/-- At n ≥ 7 depth zero costs a strict amount. For n ≥ 5 positive depth suffices. -/
theorem tally_C {n : ℕ} (S : Finset (Fin n)) (hn : 5 ≤ n) (hs : 7 ≤ n ∨ 1 ≤ S.card) :
    tallyAt S ≤ 2*(S.card:ℝ) + ((n:ℝ)-6) ∧
      (tallyAt S = 2*(S.card:ℝ) + ((n:ℝ)-6) ↔ S.card=2 ∨ S.card=3) := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h1 : S.card ≤ 1
  · have strict : 0 < 2*(S.card:ℝ)+((n:ℝ)-6) := by
      rcases hs with h | h
      · have : (7:ℝ) ≤ n := by exact_mod_cast h
        linarith [Nat.cast_nonneg (α:=ℝ) S.card]
      · have : (1:ℝ) ≤ S.card := by exact_mod_cast h
        linarith
    rw [tally_small S h1]
    exact ⟨strict.le,by simp [strict.ne,show S.card ≠ 2 by omega,show S.card ≠ 3 by omega]⟩
  by_cases h2 : S.card = 2
  · rw [tally_two S h2,h2]
    push_cast
    constructor
    · linarith
    · simp
      ring
  have h3 : 3 ≤ S.card := by omega
  rw [tally_large S h3]
  by_cases h : S.card = 3
  · rw [h]
    push_cast
    constructor
    · linarith
    · simp
      ring
  have h4 : (4:ℝ) ≤ S.card := by exact_mod_cast (show 4 ≤ S.card by omega)
  have strict : (n:ℝ) < 2*(S.card:ℝ)+((n:ℝ)-6) := by linarith
  exact ⟨strict.le,by simp [strict.ne,h,h2]⟩
end RealNoGap

namespace DoubleHits.RealCircle
open Classical
attribute [local instance] propDecidable
variable {n : ℕ} {a : ℕ → ℝ} {w : ℝ}

/-- Lebesgue-almost every phase has either k or k+1 hits. -/
def depthBand (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (k : ℕ) : Prop :=
  ∀ᵐ y ∂volume.restrict chart, (hits n a w y).card = k ∨ (hits n a w y).card = k+1

/-- Deleted labels have the same loss of doubly covered length. -/
def equalLoss (n : ℕ) (a : ℕ → ℝ) (w : ℝ) : Prop :=
  ∀ i<n, ∀ j<n, volume.real (lossSet n a w i) = volume.real (lossSet n a w j)

private instance chartProbability : IsProbabilityMeasure (volume.restrict chart) :=
  ⟨by simp [chart,Real.volume_Ico]⟩

theorem equalLoss_iff_equal_survives :
    equalLoss n a w ↔ ∀ i<n, ∀ j<n,
      volume.real (survives n a w i) = volume.real (survives n a w j) := by
  simp only [equalLoss,volume_survives_eq_sub_loss,sub_right_inj]

theorem circle_affine_criterion (hn : 0<n) (ha : ∀ i<n, a i ∈ chart)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (P : ℕ → Prop) (A B r : ℝ) (hr : n*r = A*(n*w)+B)
    (point : ∀ᵐ y ∂volume.restrict chart,
      let S := RealNoGap.hits (family (n:=n) a w) y
      RealNoGap.tallyAt S ≤ A*(S.card:ℝ)+B ∧
        (RealNoGap.tallyAt S = A*(S.card:ℝ)+B ↔ P S.card)) :
    (∀ i<n, r ≤ volume.real (survives n a w i)) ↔ (∀ᵐ y ∂volume.restrict chart, P (hits n a w y).card) ∧ equalLoss n a w := by
  let μ : Measure ℝ := volume.restrict chart
  let F : Fin n → Set ℝ := family a w
  have gu : (∀ i<n, r ≤ volume.real (survives n a w i)) ↔
      ∀ i : Fin n, r ≤ μ.real (RealNoGap.success F i) := by
    simp only [μ,F,deletion_length ha]
    exact ⟨fun h i => h i i.isLt,fun h i hi => h ⟨i,hi⟩⟩
  have hh : (∀ i j : Fin n, μ.real (RealNoGap.success F i) = μ.real (RealNoGap.success F j)) ↔
      equalLoss n a w := by
    simp only [μ,F,deletion_length ha,equalLoss_iff_equal_survives]
    exact ⟨fun h i hi j hj => h ⟨i,hi⟩ ⟨j,hj⟩,fun h i j => h i i.isLt j j.isLt⟩
  have cardeq : ∀ᵐ y ∂μ, (RealNoGap.hits F y).card = (hits n a w y).card := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=chart) measurableSet_Ico] with y hy
    simpa only [Finset.card_map,F] using congrArg Finset.card (map_hits (w:=w) ha hy)
  have sat : (∀ᵐ y ∂μ, RealNoGap.tallyAt (RealNoGap.hits F y) =
                        A*((RealNoGap.hits F y).card:ℝ)+B) ↔ (∀ᵐ y ∂volume.restrict chart, P (hits n a w y).card) := by
    constructor
    · intro h
      filter_upwards [h,point,cardeq] with y he hp hc
      rw [← hc]
      exact hp.2.mp he
    · intro h
      filter_upwards [h,point,cardeq] with y he hp hc
      exact hp.2.mpr (hc ▸ he)
  have maj : ∀ᵐ y ∂μ, RealNoGap.tallyAt (RealNoGap.hits F y) ≤
      A*((RealNoGap.hits F y).card:ℝ)+B := point.mono fun _ h => h.1
  rw [gu,RealNoGap.affine_equality μ F hn (arc_measurable a w) (arc_length ha hw hw1) hr maj,
    sat,hh]

/-- Equality at B, for positive depth almost everywhere and at least five windows. -/
theorem equality_B_iff (hn : 5 ≤ n) (ha : ∀ i<n, a i ∈ chart) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (full : ∀ᵐ y ∂volume.restrict chart, 1 ≤ (hits n a w y).card) :
    (∀ i<n, ((n:ℝ)-2)*(w-1/n) ≤ volume.real (survives n a w i)) ↔
      depthBand n a w 1 ∧ equalLoss n a w := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  apply circle_affine_criterion (by omega) ha hw hw1 (fun d => d=1 ∨ d=2) ((n:ℝ)-2) (-((n:ℝ)-2))
  · field_simp
    ring
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=chart) measurableSet_Ico,full] with y hy h
  have hc := congrArg Finset.card (map_hits (w:=w) ha hy)
  rw [Finset.card_map] at hc
  exact RealNoGap.tally_B _ hn (hc ▸ h)

/-- Equality at C. Positive depth is only required for five and six windows. -/
theorem equality_C_iff (hn : 5 ≤ n) (ha : ∀ i<n, a i ∈ chart) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (enough : 7 ≤ n ∨ ∀ᵐ y ∂volume.restrict chart, 1 ≤ (hits n a w y).card) :
    (∀ i<n, 2*w+1-6/n ≤ volume.real (survives n a w i)) ↔
      depthBand n a w 2 ∧ equalLoss n a w := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  apply circle_affine_criterion (by omega) ha hw hw1 (fun d => d=2 ∨ d=3) 2 ((n:ℝ)-6)
  · field_simp
    ring
  have hh : ∀ᵐ y ∂volume.restrict chart, 7≤n ∨ 1 ≤ (hits n a w y).card := by
    rcases enough with h | h
    · exact Filter.Eventually.of_forall fun _ => Or.inl h
    · exact h.mono fun _ hx => Or.inr hx
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=chart) measurableSet_Ico,hh] with y hy h
  have hc := congrArg Finset.card (map_hits (w:=w) ha hy)
  rw [Finset.card_map] at hc
  exact RealNoGap.tally_C _ hn (hc ▸ h)

private lemma positive_lift (ha : ∀ i<n, a i ∈ chart)
    (full : ∀ᵐ y ∂volume.restrict chart, 1 ≤ (hits n a w y).card) :
    ∀ᵐ y ∂volume.restrict chart, 1 ≤ (RealNoGap.hits (family (n:=n) a w) y).card := by
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=chart) measurableSet_Ico,full] with y hy h
  have hc := congrArg Finset.card (map_hits (w:=w) ha hy)
  rw [Finset.card_map] at hc
  exact hc ▸ h

private lemma exact_of_equal_loss {r : ℝ} (ha : ∀ i<n, a i ∈ chart)
    (hg : ∀ i<n, r ≤ volume.real (survives n a w i)) (loss : equalLoss n a w)
    (upper : ∀ s : ℝ, (∀ i : Fin n, s ≤ (volume.restrict chart).real
                       (RealNoGap.success (family a w) i)) → s ≤ r) :
    ∀ i<n, volume.real (survives n a w i) = r := by
  intro i hi
  refine le_antisymm (upper _ ?_) (hg i hi)
  intro j
  rw [deletion_length ha]
  exact (equalLoss_iff_equal_survives.mp loss i hi j j.isLt).le

theorem equality_B_each (hn : 5 ≤ n) (ha : ∀ i<n, a i ∈ chart) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (full : ∀ᵐ y ∂volume.restrict chart, 1 ≤ (hits n a w y).card)
    (hg : ∀ i<n, ((n:ℝ)-2)*(w-1/n) ≤ volume.real (survives n a w i)) :
    ∀ i<n, volume.real (survives n a w i) = ((n:ℝ)-2)*(w-1/n) := by
  apply exact_of_equal_loss ha hg ((equality_B_iff hn ha hw hw1 full).mp hg).2
  intro s h
  exact RealNoGap.bound _ _ (by omega) (arc_measurable a w) w s
    (arc_length ha hw hw1) (positive_lift ha full) h

theorem equality_C_each (hn : 5 ≤ n) (ha : ∀ i<n, a i ∈ chart) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (enough : 7 ≤ n ∨ ∀ᵐ y ∂volume.restrict chart, 1 ≤ (hits n a w y).card)
    (hg : ∀ i<n, 2*w+1-6/n ≤ volume.real (survives n a w i)) :
    ∀ i<n, volume.real (survives n a w i) = 2*w+1-6/n := by
  apply exact_of_equal_loss ha hg ((equality_C_iff hn ha hw hw1 enough).mp hg).2
  intro s h
  exact RealNoGap.third_affine _ _ (by omega) (arc_measurable a w) (arc_length ha hw hw1) h
    (enough.imp (fun _ => by omega) (positive_lift ha))

end DoubleHits.RealCircle
end

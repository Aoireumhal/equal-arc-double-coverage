import EqualityDepth
import EqualityDepthSpacing
import EqualityPairs
import EvenNoSingle

/-! Equality in the short affine bound, including its exceptional six-label case. -/
open MeasureTheory Set Finset
noncomputable section

namespace RealNoGap
theorem tally_A {n : ℕ} (S : Finset (Fin n)) (hn : 6 ≤ n) :
    tallyAt S ≤ ((n:ℝ)/2-1)*(S.card:ℝ) ∧
      (tallyAt S = ((n:ℝ)/2-1)*(S.card:ℝ) ↔
        S.card = 0 ∨ S.card = 2 ∨ n = 6 ∧ S.card = 3) := by
  have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h0 : S.card=0
  · simp [tally_small S (by omega),h0]
  by_cases h1 : S.card=1
  · rw [tally_small S (by omega),h1]
    have := show (0:ℝ) < (n:ℝ)/2-1 by linarith
    simpa [this.ne] using this.le
  by_cases h2 : S.card=2
  · rw [tally_two S h2,h2]
    push_cast
    constructor
    · linarith
    · simp
      ring
  have hlarge : 3 ≤ S.card := by omega
  rw [tally_large S hlarge]
  by_cases h3 : S.card=3
  · rw [h3]
    push_cast
    constructor
    · linarith
    · simp only [false_or,and_true]
      constructor
      · intro h
        exact_mod_cast (show (n:ℝ)=6 by linarith)
      · rintro rfl
        norm_num
  have h4 : (4:ℝ) ≤ S.card := by exact_mod_cast (show 4 ≤ S.card by omega)
  have hlt : (n:ℝ) < ((n:ℝ)/2-1)*(S.card:ℝ) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (n:ℝ)/2-1 by linarith) (sub_nonneg.mpr h4)]
  exact ⟨hlt.le,by simp [hlt.ne,h0,h2,h3]⟩
end RealNoGap

namespace DoubleHits.RealCircle
open DoubleHits.RealSpacing
variable {n : ℕ} {a : ℕ → ℝ} {x : ℤ → ℝ} {w : ℝ}

/-- General measurable-depth characterization; the additional contact at depth three
occurs precisely for six labels. -/
theorem equality_A_iff (hn : 6 ≤ n) (ha : ∀ i<n, a i ∈ chart) (hw : 0≤w) (hw1 : w≤1) :
    (∀ i<n, ((n:ℝ)/2-1)*w ≤ volume.real (survives n a w i)) ↔
      (∀ᵐ y ∂volume.restrict chart,
        (hits n a w y).card=0 ∨ (hits n a w y).card=2 ∨ n=6 ∧ (hits n a w y).card=3) ∧
      equalLoss n a w := by
  apply circle_affine_criterion (by omega) ha hw hw1
    (fun d => d=0 ∨ d=2 ∨ n=6 ∧ d=3) ((n:ℝ)/2-1) 0
  · ring
  exact Filter.Eventually.of_forall fun y => by
    simpa only [add_zero] using RealNoGap.tally_A (RealNoGap.hits (family (n:=n) a w) y) hn

/-- If every covered phase has exactly two hits, deletion of a window loses
the entire width of that window. -/
theorem zero_two_loss (ha : ∀ i<n, a i ∈ chart) (hw : 0≤w) (hw1 : w≤1)
    (h : ∀ᵐ y ∂volume.restrict chart, (hits n a w y).card=0 ∨ (hits n a w y).card=2)
    {i : ℕ} (hi : i<n) : volume.real (lossSet n a w i) = w := by
  let j : Fin n := ⟨i,hi⟩
  have hf : volume.real (chart ∩ family a w j) = w := by
    have e := arc_length ha hw hw1 j
    unfold Measure.real at *
    rwa [Measure.restrict_apply' (show MeasurableSet chart from measurableSet_Ico),inter_comm] at e
  apply Eq.trans _ hf
  apply measureReal_congr
  rw [ae_restrict_iff' (show MeasurableSet chart from measurableSet_Ico)] at h
  filter_upwards [h] with y hy
  by_cases hc : y ∈ chart
  · have rot := (rotate_mem (ha i hi) hc).1
    have HH : (y ∈ family a w j) ↔ i ∈ hits n a w y := by
      simp [family,j,hi,rot]
    simp only [lossSet,phaseLevel,mem_inter_iff,mem_sdiff,Set.mem_ofPred_eq,hc,true_and,HH]
    constructor
    · exact fun hh => hh.2
    · intro hh
      rcases hy hc with hz | hd
      · have := card_pos.mpr ⟨i,hh⟩
        omega
      · exact ⟨⟨by omega,by omega⟩,hh⟩
  · simp [lossSet,phaseLevel,hc]

theorem large_zero_two_iff (hn : 7 ≤ n) (ha : ∀ i<n, a i ∈ chart) (hw : 0≤w) (hw1 : w≤1) :
    (∀ i<n, ((n:ℝ)/2-1)*w ≤ volume.real (survives n a w i)) ↔
      ∀ᵐ y ∂volume.restrict chart, (hits n a w y).card=0 ∨ (hits n a w y).card=2 := by
  rw [equality_A_iff (by omega) ha hw hw1]
  simp only [show n ≠ 6 by omega,false_and,or_false]
  constructor
  · exact And.left
  · intro h
    exact ⟨h,fun _ hi _ hj => (zero_two_loss ha hw hw1 h hi).trans (zero_two_loss ha hw hw1 h hj).symm⟩

theorem large_short_geometry (hn : 7≤n) (hx : Monotone x)
    (hp : ∀ i, x (i+n)=x i+1) (ha : ∀ i:ℕ, i<n → x i ∈ chart) (hw : 0≤w) (hw1 : w≤1) :
    (∀ i<n, ((n:ℝ)/2-1)*w ≤ volume.real (survives n (fun j : ℕ => x j) w i)) ↔
      (∀ i : ℤ, min (x i+w) (x (i+1)) ≤ max (x i) (x (i-1)+w)) ∧
      ∀ i : ℤ, w ≤ x (i+2)-x i := by
  rw [large_zero_two_iff hn ha hw hw1,← ae_circle_no_single_iff (by omega) hx hp ha hw1]
  have upper := ae_circle_cap_iff_spacing (by omega) hx hp ha 2 hw1
  norm_num only [Nat.cast_ofNat] at upper
  rw [← upper]
  constructor
  · intro h
    exact ⟨h.mono (fun _ h => by omega),h.mono (fun _ h => by omega)⟩
  · rintro ⟨lo,hi⟩
    filter_upwards [lo,hi] with y h1 h2
    omega

/-- A finite test in the sorted starts for six windows, valid over the whole width range. -/
theorem six_short_geometry (hx : Monotone x) (hp : ∀ i, x (i+6)=x i+1)
    (ha : ∀ i:ℕ, i<6 → x i ∈ chart) (hw : 0≤w) (hw1 : w≤1) :
    (∀ i<6, 2*w ≤ volume.real (survives 6 (fun j : ℕ => x j) w i)) ↔
      (∀ i : ℤ, min (x i+w) (x (i+1)) ≤ max (x i) (x (i-1)+w)) ∧
      (∀ i : ℤ, w ≤ x (i+3)-x i) ∧
      ∀ i : ℕ, i<6 → ∀ j : ℕ, j<6 → pairLength x w ((i:ℤ)-1)+pairLength x w i =
                         pairLength x w ((j:ℤ)-1)+pairLength x w j := by
  have crit := equality_A_iff (by decide : 6≤6) ha hw hw1
  norm_num only [Nat.cast_ofNat,show (6:ℝ)/2-1=2 by norm_num,true_and] at crit
  rw [crit,← ae_circle_no_single_iff (by decide : 0<6) hx hp ha hw1]
  have upper := ae_circle_cap_iff_spacing (by decide : 0<6) hx hp ha 3 hw1
  norm_num only [Nat.cast_ofNat] at upper
  rw [← upper]
  have losses : equalLoss 6 (fun j : ℕ => x j) w ↔
      ∀ i : ℕ, i<6 → ∀ j : ℕ, j<6 → pairLength x w ((i:ℤ)-1)+pairLength x w i =
                     pairLength x w ((j:ℤ)-1)+pairLength x w j := by
    have h (i : ℕ) (hi : i<6) := circle_loss_pair_sum (by decide : 0<6) hx hp ha hw1 hi
    unfold equalLoss
    constructor <;> intro h' i hi j hj
    · simpa only [h i hi,h j hj] using h' i hi j hj
    · rw [h i hi,h j hj]
      exact h' i hi j hj
  rw [losses]
  constructor
  · rintro ⟨h,hL⟩
    exact ⟨h.mono (fun _ h => by omega),h.mono (fun _ h => by omega),hL⟩
  · rintro ⟨lo,hi,hL⟩
    refine ⟨?_,hL⟩
    filter_upwards [lo,hi] with y h1 h2
    omega

end DoubleHits.RealCircle
end

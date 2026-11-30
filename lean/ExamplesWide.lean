import OrderedLayouts
import EqualityBands

/-! Concrete equality examples using the actual Lebesgue score, labelled
deletions, and arbitrary real competing circle layouts. -/
namespace DoubleHits.ExamplesWide
open MeasureTheory DoubleHits.RealCircle DoubleHits.RealSpacing
noncomputable section

/-- Units of 1/36. The successive differences are 3,4,5 repeating. -/
def nineTicks (j : ℤ) := 4*j - (if j%3=0 then 0 else 1)
def nineLift (j : ℤ) : ℝ := (nineTicks j : ℝ) / 36
def nineStart (i : ℕ) : ℝ := nineLift i

theorem nine_coordinates :
    (List.range 9).map (fun i => nineTicks i) = [0,3,7,12,15,19,24,27,31] := by decide

theorem tight_two_gap : nineStart 3 - nineStart 1 = 1/4 := by
  norm_num [nineStart,nineLift,nineTicks]

theorem unequal_single_gaps : nineStart 1 - nineStart 0 ≠ nineStart 2 - nineStart 1 := by
  norm_num [nineStart,nineLift,nineTicks]

private theorem tick3 (j : ℤ) : nineTicks (j+3) = nineTicks j+12 := by
  unfold nineTicks
  split_ifs <;> omega

private theorem nine_period (j : ℤ) : nineLift (j+9) = nineLift j+1 := by
  have e : nineTicks (j+9) = nineTicks j+36 := by
    have a := tick3 j
    have b := tick3 (j+3)
    have c := tick3 (j+6)
    simp only [show j+3+3=j+6 by omega] at b
    simp only [show j+6+3=j+9 by omega] at c
    omega
  unfold nineLift; rw [e]; push_cast; ring

private theorem nine_mono : Monotone nineLift := by
  intro j k hjk
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (show nineTicks j ≤ nineTicks k by
    unfold nineTicks; split_ifs <;> omega)

private theorem nine_chart (i : ℕ) (hi : i<9) : nineLift i ∈ chart := by
  have lo : 0 ≤ nineTicks i := by unfold nineTicks; split_ifs <;> omega
  have high : nineTicks i < 36 := by unfold nineTicks; split_ifs <;> omega
  constructor
  · exact div_nonneg (by exact_mod_cast lo) (by norm_num)
  · unfold nineLift
    apply (div_lt_iff₀ (by norm_num : (0:ℝ)<36)).mpr
    simpa using (show (nineTicks i:ℝ) < 36 by exact_mod_cast high)

private theorem nine_gap_period : Function.Periodic (gap nineLift) 3 := by
  intro j
  unfold gap nineLift
  rw [show j+3+1=j+1+3 by omega,tick3,tick3]
  push_cast
  ring

private theorem nine_two (j : ℤ) : nineLift (j+2)-nineLift j ≤ 1/4 := by
  have h : nineTicks (j+2)-nineTicks j ≤ 9 := by unfold nineTicks; split_ifs <;> omega
  have e : (nineTicks (j+2):ℝ)-(nineTicks j:ℝ) ≤ 9 := by exact_mod_cast h
  unfold nineLift
  linarith

theorem nine_each_deletion (i : ℕ) (hi : i<9) :
    volume.real (survives 9 nineStart (1/4) i) = 5/6 := by
  have low := C_of_periodic_gap (m:=4) (w:=(1:ℝ)/4) (by decide) nine_mono nine_period nine_chart
    (by norm_num) (by norm_num) (by norm_num) nine_gap_period nine_two
  have e := equality_C_each (n:=9) (by decide) nine_chart (by norm_num : 0 ≤ (1:ℝ)/4)
    (by norm_num) (Or.inl (by decide)) low i hi
  norm_num [nineStart] at e ⊢
  exact e

private theorem score_upper {m : ℕ} {w : ℝ} (hw : 0≤w) (h1 : w≤1) (p : ℕ → ℝ) :
    score m w p ≤ allWidthValue (2*m+1) w :=
  (exact_value_all_windows (n:=2*m+1) (by omega) hw h1).2
    ⟨p,le_score_iff.mp (le_refl (score m w p))⟩

private theorem normalize_survives {n : ℕ} (p : ℕ → ℝ) (hp : ∀i<n, p i ∈ chart)
    (w : ℝ) (i : ℕ) : survives n (phases p) w i = survives n p w i :=
  survives_relabel (a:=p) (b:=phases p) w (Equiv.refl _)
    (fun _ => Iff.rfl) (fun j hj => Int.fract_eq_self.mpr (hp j hj)) i

theorem nine_score : score 4 (1/4) nineStart = 5/6 := by
  apply le_antisymm
  · have e := score_upper (m:=4) (w:=1/4) (by norm_num) (by norm_num) nineStart
    norm_num [allWidthValue,lineC] at e
    exact e
  · apply le_score_iff.mpr
    intro i hi
    rw [normalize_survives nineStart nine_chart,nine_each_deletion i hi]

theorem nine_optimal : IsOptimal 4 (1/4) nineStart := by
  apply (optimal_iff_value_le nineStart (by norm_num) (by norm_num)).mpr
  rw [nine_score]
  norm_num [allWidthValue,lineC]

theorem five_switch : switchWidth 2 = 2/5 ∧ allWidthValue 5 (2/5) = 3/5 := by
  norm_num [switchWidth,allWidthValue,lineC]

theorem seven_switch : switchWidth 3 = 15/56 ∧ allWidthValue 7 (15/56) = 5/8 := by
  norm_num [switchWidth,allWidthValue,shortValue,lineB]

/-- Both the staggered and uniform schedules really have the switching
score, even for five labels where the next interval has empty interior. -/
private theorem switch_scores {m : ℕ} {w v : ℝ} (hm : 2≤m) (hw : 0<w) (h1 : w≤1)
    (fit : (m:ℝ)*w<1) (upper : allWidthValue (2*m+1) w = v)
    (row : shortValue m w = v) (low : 1≤((2*m+1:ℕ):ℝ)*w)
    (high : ((2*m+1:ℕ):ℝ)*w ≤ 2) (unif : (((2*m+1:ℕ):ℝ)-2)*(w-1/((2*m+1:ℕ):ℝ))=v) :
    score m w (RealLine.twoRowsStart m w)=v ∧ score m w (uniformStart (2*m+1))=v := by
  constructor
  · apply le_antisymm ((score_upper hw.le h1 _).trans upper.le)
    rw [← row]
    exact rows_lower_of_fit hm hw fit (self_rows_of_fit hm hw fit)
  · apply le_antisymm ((score_upper hw.le h1 _).trans upper.le)
    apply le_score_iff.mpr
    intro i hi
    rw [normalize_survives _ (fun _ hj => uniformStart_mem hj),uniform_short (by omega) low high hi,unif]

theorem five_switch_scores :
    score 2 (2/5) (RealLine.twoRowsStart 2 (2/5)) = 3/5 ∧
    score 2 (2/5) (uniformStart 5) = 3/5 := by
  apply switch_scores (m:=2) <;> norm_num [allWidthValue,shortValue,lineC]

theorem seven_switch_scores :
    score 3 (15/56) (RealLine.twoRowsStart 3 (15/56)) = 5/8 ∧
    score 3 (15/56) (uniformStart 7) = 5/8 := by
  apply switch_scores (m:=3) <;> norm_num [allWidthValue,shortValue,lineB]

#print axioms nine_each_deletion
#print axioms nine_optimal
#print axioms five_switch_scores
#print axioms seven_switch_scores
end
end DoubleHits.ExamplesWide

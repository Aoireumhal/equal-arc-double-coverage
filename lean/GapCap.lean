import RealShortBound
import RealScore
import CoverageValue

/-! Transport the improved finite-chart estimate to arbitrary real starting phases. -/
namespace DoubleHits.RealCircle
open MeasureTheory
noncomputable section

theorem gap_cap_real {m : ℕ} (hm : 3≤m) {p : ℕ → ℝ} {w r c : ℝ} (hw : 0≤w)
    (hw1 : w≤1) (hc : c∈chart) (cut : hits (2*m+1) (phases p) w c=∅)
    (h : ∀i<2*m+1, r≤volume.real (survives (2*m+1) (phases p) w i)) :
    r≤(((m:ℝ)-3)*min (m*w) 1+(2*(m:ℝ)+1)*w)/m := by
  obtain ⟨b,e,hb,he,_,fit,tr⟩ := sorted_cut (fun j _ => phases_mem p j) hc hw1 cut
  apply RealLine.gap_upper_capped hm hb hw fit
  intro j hj
  rw [←tr]; exact h _ ((he j).2 hj)

theorem five_gap_cap_real {p : ℕ → ℝ} {w r c : ℝ} (hw : 0≤w) (hw1 : w≤1)
    (hc : c∈chart) (cut : hits 5 (phases p) w c=∅)
    (h : ∀i<5, r≤volume.real (survives 5 (phases p) w i)) :
    r≤(min (2*w) 1+w)/2 := by
  obtain ⟨b,e,hb,he,_,fit,tr⟩ := sorted_cut (fun j _ => phases_mem p j) hc hw1 cut
  apply RealLine.five_gap_upper_capped hb hw fit
  intro j hj
  rw [←tr]; exact h _ ((he j).2 hj)

/-- The original comparison, the improved gapped bound, and the global value. -/
theorem nine_gap_comparison :
    shortValue 4 (3/10)=39/40 ∧
    (((4:ℝ)-3)*min (4*(3/10)) 1+(2*4+1)*(3/10))/4=37/40 ∧
    allWidthValue 9 (3/10)=14/15 ∧ (37/40:ℝ)<14/15 := by
  norm_num [shortValue, allWidthValue, lineC, min_def]

end
end DoubleHits.RealCircle

import CoverageValue
import RealSimpleRows
import RealAllBounds
import RealUniform

/-! Exact value, including the small sizes, for arbitrary real starts and widths. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
noncomputable section

private theorem zero_attainment (n : ℕ) (w : ℝ) :
    ∃ p : ℕ → ℝ, (∀ j<n, p j∈chart) ∧ ∀ i<n, 0 ≤ volume.real (survives n p w i) :=
  ⟨fun _ => 0, fun _ _ => ⟨le_rfl,zero_lt_one⟩, fun _ _ => measureReal_nonneg⟩

private theorem same_attainment {n : ℕ} {w : ℝ} (hn : 3≤n) (hw : 0≤w) (hw1 : w≤1) :
    ∃ p : ℕ → ℝ, (∀ j<n, p j∈chart) ∧ ∀ i<n, w ≤ volume.real (survives n p w i) :=
  ⟨fun _ => 0, fun _ _ => ⟨le_rfl,zero_lt_one⟩, fun i _ => (volume_survives_colocated hn hw hw1 i).ge⟩

private theorem middle_upper {n : ℕ} {a : ℕ → ℝ} {w r : ℝ} (hn : 4≤n)
    (ha : ∀ j<n, a j∈chart) (hw : 0≤w) (hw1 : w≤1) (hmid : 2≤(n:ℝ)*w)
    (hg : ∀ i<n, r ≤ volume.real (survives n a w i)) : r ≤ lineC n w := by
  by_cases h6 : 6≤n
  · exact (all_general h6 ha hw hw1 hg).2
  rcases full_or_cut n a w with hf | ⟨c,hc,hcut⟩
  · exact (all_nogap hn ha hw hw1 hf hg).2
  rcases (show n=4 ∨ n=5 by omega) with rfl | rfl
  · have b := all_four_gap ha hw hw1 ⟨c,hc,hcut⟩ hg
    norm_num [lineC] at hmid ⊢
    linarith
  · have b := odd_gap_bound (m:=2) (by decide) ha hw hw1 hc hcut hg
    norm_num [lineC,shortValue] at hmid b ⊢
    linarith

private theorem four_short {w : ℝ} (hw : 0≤w) (hw1 : w≤1) (hsmall : (4:ℝ)*w≤2) :
    IsGreatest (guarantees 4 w) w := by
  refine certifyValue ?_ (same_attainment (by decide) hw hw1)
  intro a r ha hg
  rcases full_or_cut 4 a w with hf | hc
  · have h := (all_nogap (by decide) ha hw hw1 hf hg).2
    norm_num at h
    linarith
  · exact all_four_gap ha hw hw1 hc hg

private theorem even_short {m : ℕ} {w : ℝ} (hm : 3≤m) (hw : 0≤w) (hw1 : w≤1)
    (hsmall : ((2*m:ℕ):ℝ)*w ≤ 2) :
    IsGreatest (guarantees (2*m) w) ((((2*m:ℕ):ℝ)/2-1)*w) := by
  have fit : (m:ℝ)*w ≤ 1 := by push_cast at hsmall; linarith
  refine certifyValue (fun _ _ ha hg => (all_general (by omega) ha hw hw1 hg).1) ?_
  refine ⟨pairedStart w,fun _ hi => pairedStart_mem hw fit hi,?_⟩
  intro i hi
  rw [volume_survives_paired hw fit hi]
  push_cast
  nlinarith

private theorem odd_short_or_uniform {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0≤w) (hw1 : w≤1)
    (hsmall : ((2*m+1:ℕ):ℝ)*w ≤ 2) :
    IsGreatest (guarantees (2*m+1) w) (max (shortValue m w) (lineB (2*m+1) w)) := by
  refine certifyValue ?_ ?_
  · intro a r ha hg
    rcases full_or_cut (2*m+1) a w with hf | ⟨c,hc,hcut⟩
    · exact ((all_nogap (by omega) ha hw hw1 hf hg).1).trans (le_max_right ..)
    · exact (odd_gap_bound hm ha hw hw1 hc hcut hg).trans (le_max_left ..)
  · by_cases hbranch : lineB (2*m+1) w ≤ shortValue m w
    · rw [max_eq_left hbranch]
      apply attain_rows_if_fits hm hw
      have hpos : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
      rcases hw.eq_or_lt with h | h
      · simp [← h]
      · push_cast at hsmall
        nlinarith
    · have hlow : 0≤shortValue m w := by
        have h2 : (2:ℝ)≤m := by exact_mod_cast hm
        unfold shortValue
        exact mul_nonneg (by have := one_div_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m); linarith) hw
      have hb := hlow.trans (le_of_not_ge hbranch)
      have hn2 : (2:ℝ)<((2*m+1:ℕ):ℝ) := by exact_mod_cast (show 2<2*m+1 by omega)
      have h0 : 0 < ((2*m+1:ℕ):ℝ) := by linarith
      have hwlo : 1/((2*m+1:ℕ):ℝ) ≤ w := by
        by_contra! hx
        exact (not_lt_of_ge hb) (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hx))
      have h1 := (div_le_iff₀ h0).mp hwlo
      rw [max_eq_right (le_of_not_ge hbranch)]
      refine ⟨uniformStart _, fun _ hi => uniformStart_mem hi,?_⟩
      intro i hi
      rw [uniform_short (by omega) (by linarith : 1≤((2*m+1:ℕ):ℝ)*w) hsmall hi]
      rfl

/-- The formula is the greatest achievable guarantee, hence the maximum is
attained. Inputs in guarantees are arbitrary real representatives of the starts. -/
theorem exact_value_all_windows {n : ℕ} (hn : 1≤n) {w : ℝ} (hw : 0≤w) (hw1 : w≤1) :
    IsGreatest (guarantees n w) (allWidthValue n w) := by
  unfold allWidthValue
  split_ifs with hsmall hthree hfull hmid hfour heven
  · exact certifyValue (fun _ _ _ hg => all_small hn hsmall hg) (zero_attainment n w)
  · subst n
    exact certifyValue (fun _ _ ha hg => all_three ha hw hw1 hg) (same_attainment le_rfl hw hw1)
  · refine certifyValue (fun _ _ _ hg => all_unit hn hg) ⟨uniformStart _,fun _ hi => uniformStart_mem hi,?_⟩
    intro i hi
    exact (uniform_full (by omega) hfull hw1 hi).ge
  · refine certifyValue (fun _ _ ha hg => middle_upper (by omega) ha hw hw1 hmid hg)
      ⟨uniformStart _,fun _ hi => uniformStart_mem hi,?_⟩
    intro i hi
    rw [uniform_middle (by omega) hmid (le_of_not_ge hfull) hi]
    unfold lineC
    linarith
  · subst n
    apply four_short hw hw1
    exact le_of_not_ge hmid
  · obtain ⟨m,rfl⟩ : ∃ m, n=2*m := ⟨n/2,by omega⟩
    exact even_short (by omega) hw hw1 (le_of_not_ge hmid)
  · obtain ⟨m,rfl⟩ : ∃ m, n=2*m+1 := ⟨n/2,by omega⟩
    rw [show (2*m+1)/2=m by omega]
    exact odd_short_or_uniform (by omega) hw hw1 (le_of_not_ge hmid)

#print axioms odd_short_envelope
#print axioms exact_value_all_windows
end
end DoubleHits.RealCircle

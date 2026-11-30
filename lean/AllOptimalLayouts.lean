import EqualityBranches
import EqualityBands
import EqualityFull

/-! Complete equality classification for all odd sizes n=2m+1≥5. The
conditions in 'optimalShape' are expressed using only the original real starts
and the cyclic gaps of their canonical sorted representatives. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
open DoubleHits.RealSpacing
open RealLine (twoRowsStart)
noncomputable section

private theorem npos (m : ℕ) : (0:ℝ)<((2*m+1:ℕ):ℝ) := by positivity

private theorem B_classification {m : ℕ} (hm : 2≤m) {w : ℝ} (hu : switchWidth m≤w)
    (h2 : ((2*m+1:ℕ):ℝ)*w≤2) (p : ℕ → ℝ) :
    IsOptimal m w p ↔ SameLayout (2*m+1) p (uniformStart (2*m+1)) ∨
      (w=switchWidth m ∧ SameLayout (2*m+1) p (twoRowsStart m w)) := by
  have hn : 0<2*m+1 := by omega
  have hP := npos m
  have h5 : (5:ℝ)≤((2*m+1:ℕ):ℝ) := by exact_mod_cast (show 5≤2*m+1 by omega)
  have hlow := (switch_bounds hm).1.trans_le (mul_le_mul_of_nonneg_left hu hP.le)
  have hw : 0<w := pos_of_mul_pos_right (by linarith : (0:ℝ)<((2*m+1:ℕ):ℝ)*w) hP.le
  have hw1 : w ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h5) hw.le]
  rw [optimal_iff_value_le p hw.le hw1, B_value hm hu h2]
  constructor
  · intro h
    rcases full_or_cut (2*m+1) (phases p) w with hf | ⟨c,hc,hcut⟩
    · left
      apply ordered_uniform_orbit hn p
      exact B_uniform_gap hm (ordered_mono hn p) (ordered_period hn p) (ordered_mem p) hw.le hw1
        (sorted_full_ae hf) (sorted_guarantee.mp h)
    · right
      have g := le_score_iff.mp h
      have lim := odd_gap_bound hm (fun j _ => phases_mem p j) hw.le hw1 hc hcut g
      have he : w=switchWidth m := le_antisymm (not_lt.mp (fun t =>
        (not_lt_of_ge lim) ((switch_comparison hm w).2.mpr t))) hu
      refine ⟨he, gap_target_same_rows hm hw hw1 hc hcut ?_⟩
      exact fun i hi => ((switch_comparison hm w).1.mpr hu).trans (g i hi)
  · rintro (h | ⟨he,h⟩)
    · exact orbit_guarantee h (fun i hi => (uniform_short (by omega) hlow.le h2 hi).ge)
    · have fit : (m:ℝ)*w<1 := by push_cast at h2; nlinarith
      have eqB : shortValue m w = lineB (2*m+1) w := he ▸ switch_equal hm
      rw [← eqB]
      exact rows_lower_of_fit hm hw fit h

/-- At the crossover the two distinct orbits both attain the optimum. -/
theorem odd_switch_layouts {m : ℕ} (hm : 2≤m) (p : ℕ → ℝ) :
    IsOptimal m (switchWidth m) p ↔
      SameLayout (2*m+1) p (twoRowsStart m (switchWidth m)) ∨
      SameLayout (2*m+1) p (uniformStart (2*m+1)) := by
  rw [B_classification hm le_rfl (switch_bounds hm).2]
  tauto

theorem switch_distinct_witnesses {m : ℕ} (hm : 2≤m) :
    IsOptimal m (switchWidth m) (twoRowsStart m (switchWidth m)) ∧
    IsOptimal m (switchWidth m) (uniformStart (2*m+1)) ∧
    ¬ SameLayout (2*m+1) (twoRowsStart m (switchWidth m)) (uniformStart (2*m+1)) := by
  have ⟨low,high⟩ := switch_bounds hm
  have pos := pos_of_mul_pos_right (by linarith : 0<((2*m+1:ℕ):ℝ)*switchWidth m) (npos m).le
  have fit : (m:ℝ)*switchWidth m < 1 := by push_cast at high; nlinarith
  have row := self_rows_of_fit hm pos fit
  refine ⟨(odd_switch_layouts hm _).mpr (Or.inl row), (odd_switch_layouts hm _).mpr (Or.inr ?_),
    rows_uniform_disjoint hm _ _ row⟩
  refine ⟨0,⟨le_rfl,zero_lt_one⟩,Equiv.refl _,fun _ => Iff.rfl,?_⟩
  intro j hj
  have mem := uniformStart_mem hj
  change rotate 0 (Int.fract (uniformStart _ j)) = _
  rw [Int.fract_eq_self.mpr mem]
  simp [rotate,not_lt.mpr mem.1]

/-- This includes w=2/n whenever it is strictly above the switch. -/
theorem odd_after_switch {m : ℕ} (hm : 2≤m) {w : ℝ} (hu : switchWidth m<w)
    (h2 : w≤2/((2*m+1:ℕ):ℝ)) (p : ℕ → ℝ) :
    IsOptimal m w p ↔ SameLayout (2*m+1) p (uniformStart (2*m+1)) := by
  have h := (le_div_iff₀ (npos m)).mp h2
  rw [B_classification hm hu.le (by linarith) p]
  simp [ne_of_gt hu]

/-- Interior middle branch: the gaps have period three and each adjacent pair fits. -/
theorem odd_middle_layouts {m : ℕ} (hm : 2≤m) {w : ℝ}
    (lo : 2/((2*m+1:ℕ):ℝ)<w) (hi : w<3/((2*m+1:ℕ):ℝ)) (p : ℕ → ℝ) :
    IsOptimal m w p ↔ Function.Periodic (gap (ordered (2*m+1) p)) 3 ∧
      ∀ i : ℤ, ordered (2*m+1) p (i+2)-ordered (2*m+1) p i ≤ w := by
  have hn : 0<2*m+1 := by omega
  have hP := npos m
  have h2 : 2<((2*m+1:ℕ):ℝ)*w := by linarith [(div_lt_iff₀ hP).mp lo]
  have h3 : ((2*m+1:ℕ):ℝ)*w<3 := by linarith [(lt_div_iff₀ hP).mp hi]
  have hw : 0≤w := (div_pos (by norm_num) hP).le.trans lo.le
  have h5 : (5:ℝ)≤((2*m+1:ℕ):ℝ) := by exact_mod_cast (show 5≤2*m+1 by omega)
  have hw1 : w≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h5) hw]
  rw [optimal_iff_value_le p hw hw1, C_value hm h2.le h3]
  constructor
  · intro h
    apply C_periodic_gap hm (ordered_mono hn p) (ordered_period hn p) (ordered_mem p) hw hw1
      (hg:=sorted_guarantee.mp h)
    by_cases h7 : 7≤2*m+1
    · exact Or.inl h7
    right
    rcases full_or_cut (2*m+1) (phases p) w with full | ⟨c,hc,cut⟩
    · exact sorted_full_ae full
    · have b := odd_gap_bound hm (fun j _ => phases_mem p j) hw hw1 hc cut (le_score_iff.mp h)
      have he : m=2 := by omega
      subst m
      norm_num [lineC,shortValue] at b h2
      linarith
  · rintro ⟨per,two⟩
    exact sorted_guarantee.mpr (C_of_periodic_gap hm (ordered_mono hn p) (ordered_period hn p)
      (ordered_mem p) hw hw1 h3.le per two)

/-- A three-periodic gap sequence on n cyclic indices is constant if n is
coprime to three. Uniform starts in turn attain the middle-branch value. -/
theorem odd_middle_coprime_unique {m : ℕ} (hm : 2≤m) (cop : Nat.Coprime (2*m+1) 3)
    {w : ℝ} (lo : 2/((2*m+1:ℕ):ℝ)<w) (hi : w<3/((2*m+1:ℕ):ℝ)) (p : ℕ → ℝ) :
    IsOptimal m w p ↔ SameLayout (2*m+1) p (uniformStart (2*m+1)) := by
  have hn : 0<2*m+1 := by omega
  have hP := npos m
  have h2 : 2 < ((2*m+1:ℕ):ℝ)*w := by linarith [(div_lt_iff₀ hP).mp lo]
  have h3 : ((2*m+1:ℕ):ℝ)*w < 3 := by linarith [(lt_div_iff₀ hP).mp hi]
  constructor
  · intro h
    have per := ((odd_middle_layouts hm lo hi p).mp h).1
    exact ordered_uniform_orbit hn p (one_period_value hn (ordered_period hn p) (k:=3) per cop)
  · intro h
    have hw : 0≤w := (div_pos (by norm_num) hP).le.trans lo.le
    have h5 : (5:ℝ)≤((2*m+1:ℕ):ℝ) := by exact_mod_cast (show 5≤2*m+1 by omega)
    have hw1 : w≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h5) hw]
    rw [optimal_iff_value_le p hw hw1,C_value hm h2.le h3]
    apply orbit_guarantee h
    intro i hi'
    rw [uniform_middle (by omega) h2.le h3.le hi']
    unfold lineC
    linarith

theorem odd_critical_layouts {m : ℕ} (hm : 2≤m) (p : ℕ → ℝ) :
    IsOptimal m (3/((2*m+1:ℕ):ℝ)) p ↔
      ∀ i : ℤ, ordered (2*m+1) p (i+3)-ordered (2*m+1) p i = 3/((2*m+1:ℕ):ℝ) := by
  have hn : 0<2*m+1 := by omega
  have hP := npos m
  have h5 : (5:ℝ)≤((2*m+1:ℕ):ℝ) := by exact_mod_cast (show 5≤2*m+1 by omega)
  have hx : 3≤((2*m+1:ℕ):ℝ)*(3/((2*m+1:ℕ):ℝ)) := by field_simp; norm_num
  have h1 : 3/((2*m+1:ℕ):ℝ) ≤ 1 := (div_le_iff₀ hP).mpr (by linarith)
  rw [optimal_iff_value_le p (by positivity) h1,saturated_value hm hx, sorted_guarantee]
  exact critical_full_iff (by omega) (ordered_mono hn p) (ordered_period hn p) (ordered_mem p)

theorem odd_above_critical_layouts {m : ℕ} (hm : 2≤m) {w : ℝ}
    (lo : 3/((2*m+1:ℕ):ℝ)<w) (hw1 : w≤1) (p : ℕ → ℝ) :
    IsOptimal m w p ↔ ∀ i : ℤ, ordered (2*m+1) p (i+3)-ordered (2*m+1) p i ≤ w := by
  have hn : 0<2*m+1 := by omega
  have hp := npos m
  have hw : 0≤w := (div_pos (by norm_num) hp).le.trans lo.le
  have h3 : 3 ≤ ((2*m+1:ℕ):ℝ)*w := by linarith [(div_lt_iff₀ hp).mp lo]
  rw [optimal_iff_value_le p hw hw1, saturated_value hm h3, sorted_guarantee, full_deletions_iff_triple hn]
  simpa only [Nat.cast_ofNat, show ∀ i:ℤ, i+2+1=i+3 by intro; ring] using ae_circle_iff_spacing hn (ordered_mono hn p) (ordered_period hn p) (ordered_mem p) 2 hw1

theorem odd_zero_layout {m : ℕ} (hm : 2≤m) (p : ℕ → ℝ) : IsOptimal m 0 p := by
  apply (optimal_iff_value_le p le_rfl zero_le_one).mpr
  have h5 : (5:ℝ)≤((2*m+1:ℕ):ℝ) := by exact_mod_cast (show 5≤2*m+1 by omega)
  have hb : lineB (2*m+1) 0 ≤ 0 := by
    unfold lineB
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by have := one_div_pos.mpr (npos m); linarith)
  have z : allWidthValue (2*m+1) 0=0 := by
    norm_num [allWidthValue, shortValue, show ¬2*m+1≤2 by omega, show ¬2*m+1=3 by omega,
      show ¬2*m=3 by omega, max_eq_left hb]
  rw [z]
  exact le_score_iff.mpr (fun _ _ => measureReal_nonneg)

/-- A condition on the positions alone for each row of the paper's classification table. -/
def optimalShape (m : ℕ) (w : ℝ) (p : ℕ → ℝ) : Prop :=
  let n := 2*m+1
  let x := ordered n p
  if w=0 then True else if w<switchWidth m then SameLayout n p (twoRowsStart m w)
  else if w=switchWidth m then SameLayout n p (twoRowsStart m w) ∨ SameLayout n p (uniformStart n)
  else if w≤2/(n:ℝ) then SameLayout n p (uniformStart n)
  else if w<3/(n:ℝ) then Function.Periodic (gap x) 3 ∧ ∀ i : ℤ, x (i+2)-x i≤w
  else if w=3/(n:ℝ) then ∀ i : ℤ, x (i+3)-x i=3/(n:ℝ)
  else ∀ i : ℤ, x (i+3)-x i≤w

/-- All and only the optimal layouts for all odd n≥5 and every real width. -/
theorem odd_all_optimal_layouts {m : ℕ} (hm : 2≤m) {w : ℝ} (hw : 0≤w) (hw1 : w≤1) (p : ℕ → ℝ) :
    IsOptimal m w p ↔ optimalShape m w p := by
  unfold optimalShape
  dsimp only
  split_ifs with h0 hshort hswitch h2 hmid hcrit
  · subst w; exact iff_true_intro (odd_zero_layout hm p)
  · exact odd_short_unique hm (lt_of_le_of_ne hw (Ne.symm h0)) hshort p
  · subst w; exact odd_switch_layouts hm p
  · exact odd_after_switch hm (lt_of_le_of_ne (not_lt.mp hshort) (Ne.symm hswitch)) h2 p
  · exact odd_middle_layouts hm (not_le.mp h2) hmid p
  · subst w; exact odd_critical_layouts hm p
  · exact odd_above_critical_layouts hm (lt_of_le_of_ne (not_lt.mp hmid) (Ne.symm hcrit)) hw1 p

#print axioms odd_all_optimal_layouts
#print axioms switch_distinct_witnesses
end
end DoubleHits.RealCircle

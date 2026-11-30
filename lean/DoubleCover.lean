import AllWindows

/-! The all-width value theorem is imported from AllWindows. Here we prove the
end-to-end odd short-window uniqueness theorem. All public extremal results take
arbitrary real representatives, use Lebesgue length and allow repeated labels. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
noncomputable section
open RealLine (twoRowsStart)

/-- Even labels form the row with m+1 entries; odd labels form the row with m entries. -/
private theorem rows_in_chart {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w)
    (fit : (m:ℝ)*w<1) (i : ℕ) (hi : i<2*m+1) :
    twoRowsStart m w i ∈ chart ∧ twoRowsStart m w i + w ≤ 1 := by
  have hs := RealLine.twoRows_mono hm hw
  have h0 := hs (Nat.zero_le i)
  have he := hs (show i≤2*m by omega)
  have hl := RealLine.twoRows_end (w:=w) hm
  have z : twoRowsStart m w 0 = 0 := by simp [twoRowsStart,RealLine.rowB]
  rw [z] at h0
  exact ⟨⟨h0,by linarith⟩,by linarith⟩

theorem self_rows_of_fit {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w) (fit : (m:ℝ)*w<1) :
    SameLayout (2*m+1) (twoRowsStart m w) (twoRowsStart m w) := by
  refine ⟨0, ⟨le_rfl,zero_lt_one⟩, Equiv.refl _,fun _ => Iff.rfl,?_⟩
  intro i hi
  have h := (rows_in_chart hm hw fit i hi).1
  change rotate 0 (Int.fract (twoRowsStart m w i)) = _
  rw [Int.fract_eq_self.mpr h]
  simp [rotate, not_lt.mpr h.1]

theorem rows_lower_of_fit {m : ℕ} {w : ℝ} {p : ℕ → ℝ}
    (hm : 2≤m) (hw : 0<w) (fit : (m:ℝ)*w<1)
    (hrow : SameLayout (2*m+1) p (twoRowsStart m w)) : shortValue m w ≤ score m w p := by
  obtain ⟨c,hc,e,he,hstart⟩ := hrow
  apply le_score_iff.mpr
  intro i hi
  let j := e.symm i
  have eji : e j = i := e.apply_symm_apply i
  have hj : j < 2*m+1 := (he j).1 (eji ▸ hi)
  rw [← eji, volume_survives_rotate_relabel w (fun k _ => phases_mem p k) hc e he
    (fun k hk => (hstart k hk).symm), survives_of_no_wrap
      (fun k hk => (rows_in_chart hm hw fit k hk).1) (fun k hk => (rows_in_chart hm hw fit k hk).2)]
  have h := RealLine.twoRows_survives_lower hm hw j hj
  convert h using 1
  unfold shortValue
  ring

/-- Sharp upper bound on the minimum deletion score for ALL real starts. -/
theorem odd_short_upper {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w)
    (hu : w<switchWidth m) (p : ℕ → ℝ) : score m w p ≤ shortValue m w := by
  by_contra! ht
  have hscore := le_score_iff.mp (le_refl (score m w p))
  have ha : ∀ j<2*m+1, phases p j ∈ chart := fun j _ => phases_mem p j
  obtain ⟨c,hc,hcut⟩ := exists_cut hm hw hu ha (fun i hi => ht.le.trans (hscore i hi))
  obtain ⟨b,e,hs,he,_,_,hlen⟩ := sorted_cut ha hc (short_width_le_one hm hw hu) hcut
  have hb := RealLine.gap_upper hm hs hw.le (X:=score m w p)
    (fun i hi => (hlen i) ▸ hscore (e i) ((he i).2 hi))
  exact (not_lt_of_ge hb) ht

/-- The staggered rows attain the upper bound at every real width in the
open short-window range, for every odd size at least five. -/
theorem odd_short_attained {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w)
    (hu : w<switchWidth m) : score m w (twoRowsStart m w) = shortValue m w :=
  le_antisymm (odd_short_upper hm hw hu _) (rows_lower_of_fit hm hw (support_fits hm hu) (self_rows_of_fit hm hw (support_fits hm hu)))

/-- Rigidity for an uncovered layout reaching the short affine bound, including
the switch width. The cut is an actual phase of the original real circle. -/
theorem gap_target_same_rows {m : ℕ} {w c : ℝ} {p : ℕ → ℝ} (hm : 2≤m) (hw : 0<w)
    (h1 : w≤1) (hc : c∈chart) (hcut : hits (2*m+1) (phases p) w c = ∅)
    (hg : ∀ i<2*m+1, shortValue m w ≤ volume.real (survives (2*m+1) (phases p) w i)) :
    SameLayout (2*m+1) p (twoRowsStart m w) := by
  obtain ⟨b,e,hs,he,hstart,_,hlen⟩ := sorted_cut (fun j _ => phases_mem p j) hc h1 hcut
  have hline (i : ℕ) (hi : i<2*m+1) :
      shortValue m w ≤ volume.real (RealLine.survives (2*m+1) b w i) :=
    (hlen i) ▸ hg (e i) ((he i).2 hi)
  obtain ⟨bev,bod⟩ := RealLine.gap_rigidity hm hs hw hline
  apply translated_rows_to_sameLayout (by omega) hc e he hs hstart
  intro j hj
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have hj' : j = 2*(j/2) := by omega
    conv => lhs; rw [hj']
    conv => rhs; arg 2; rw [hj']
    rw [RealLine.twoRows_even w (by omega)]
    exact bev _ (by omega)
  · have hj' : j = 2*(j/2)+1 := by omega
    conv => lhs; rw [hj']
    conv => rhs; arg 2; rw [hj']
    rw [RealLine.twoRows_odd w (by omega)]
    exact bod _ (by omega)

/-- Exact equality classification in terms of a single rotation and a single
label permutation. No order, gap, multiplicity, or rationality conditions are
assumed on the input configuration. -/
theorem odd_short_score_iff {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w)
    (hu : w<switchWidth m) (p : ℕ → ℝ) :
    score m w p = shortValue m w ↔ SameLayout (2*m+1) p (twoRowsStart m w) := by
  constructor
  · intro hv
    have hg := le_score_iff.mp hv.ge
    have ha : ∀ j<2*m+1, phases p j ∈ chart := fun j _ => phases_mem p j
    obtain ⟨c,hc,hcut⟩ := exists_cut hm hw hu ha hg
    exact gap_target_same_rows hm hw (short_width_le_one hm hw hu) hc hcut hg
  · intro h
    exact le_antisymm (odd_short_upper hm hw hu p) (rows_lower_of_fit hm hw (support_fits hm hu) h)

/-- The unique maximizing orbit for arbitrary real placements on the unit circle. -/
theorem odd_short_unique {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w)
    (hu : w<switchWidth m) (p : ℕ → ℝ) :
    IsOptimal m w p ↔ SameLayout (2*m+1) p (twoRowsStart m w) := by
  rw [← odd_short_score_iff hm hw hu p]
  constructor
  · intro h
    exact le_antisymm (odd_short_upper hm hw hu p)
      ((odd_short_attained hm hw hu) ▸ h (twoRowsStart m w))
  · intro hv q
    rw [hv]
    exact odd_short_upper hm hw hu q

#print axioms odd_short_upper
#print axioms odd_short_attained
#print axioms odd_short_score_iff
#print axioms odd_short_unique
end
end DoubleHits.RealCircle

import RealSpacing

/-! An upper bound on depth is also characterized by circular spacings.
A violation persists on an open interval even when starting phases coincide. -/
namespace DoubleHits.RealSpacing
open Set MeasureTheory
noncomputable section

theorem ae_circle_cap_iff_spacing {x : ℤ → ℝ} {n : ℕ} (hn : 0<n) (hx : Monotone x)
    (hp : ∀ i, x (i+n) = x i+1) (hc : ∀ i:ℕ, i<n → x (i:ℤ) ∈ RealCircle.chart)
    (k : ℕ) {w : ℝ} (hw : w ≤ 1) :
    (∀ᵐ y ∂(volume.restrict RealCircle.chart), (RealCircle.hits n (fun i => x i) w y).card ≤ k) ↔
      ∀ i, w ≤ x (i+k) - x i := by
  rw [ae_restrict_iff' (show MeasurableSet RealCircle.chart from measurableSet_Ico)]
  constructor
  · intro h i
    by_contra! hh
    let q : ℤ := ⌊x (i+k)⌋
    let L := x (i+k)-(q:ℝ)
    let U := min 1 (x i+w-(q:ℝ))
    have hL : 0 ≤ L := Int.fract_nonneg _
    have hL' : L < 1 := Int.fract_lt_one _
    have hU : L < U := lt_min hL' (by dsimp [L]; linarith)
    have fail : Ioo L U ⊆ {y | ¬(y ∈ RealCircle.chart →
        (RealCircle.hits n (fun j => x j) w y).card ≤ k)} := by
      rintro y ⟨hl,hr⟩ hgood
      have hy : y ∈ RealCircle.chart := ⟨hL.trans hl.le, hr.trans_le (min_le_left ..)⟩
      have B : block x w k y := by
        refine ⟨i+(-q)*n,?_⟩
        intro t ht
        rw [show i+(-q)*n+(t:ℤ) = (i+t)+(-q)*n by ring, shift_periods hp]
        have s := hx (show i+(t:ℤ) ≤ i+(k:ℤ) by omega)
        have e := hx (show i ≤ i+(t:ℤ) by omega)
        have hb := hr.trans_le (min_le_right ..)
        dsimp [L] at hl
        push_cast
        constructor <;> linarith
      have := (block_iff_circle_card hn hx hp hc hy hw k).mp B
      have := hgood hy
      omega
    have z := measure_mono_null fail (ae_iff.mp h)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at z
    linarith
  · intro dist
    refine Filter.Eventually.of_forall fun y hy => ?_
    by_contra! bad
    obtain ⟨j,hj⟩ := (block_iff_circle_card hn hx hp hc hy hw k).mpr bad
    have first := (hj 0 (Nat.zero_le _)).2
    have last := (hj k le_rfl).1
    simp only [Nat.cast_zero,add_zero] at first
    linarith [dist j]

end
end DoubleHits.RealSpacing

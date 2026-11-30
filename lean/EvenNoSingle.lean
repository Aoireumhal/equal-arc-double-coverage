import EqualityPairs

/-! A two-sided cyclic spacing test for the absence of single hits. -/
namespace DoubleHits.RealSpacing
open Set MeasureTheory
noncomputable section

private theorem isolated_iff {x : ℤ → ℝ} (hx : Monotone x) (w y : ℝ) :
    (block x w 0 y ∧ ¬block x w 1 y) ↔
    ∃ i : ℤ, y ∈ Ico (max (x i) (x (i-1)+w)) (min (x i+w) (x (i+1))) := by
  simp only [block_ends hx,Nat.cast_zero,Nat.cast_one,add_zero,mem_Ico,max_le_iff,lt_min_iff]
  constructor
  · rintro ⟨⟨i,hlo,hhi⟩,no⟩
    refine ⟨i,⟨hlo,?_⟩,hhi,?_⟩
    · by_contra! h
      exact no ⟨i-1,by simpa using hlo,h⟩
    · by_contra! h
      exact no ⟨i,h,hhi⟩
  · rintro ⟨i,⟨hl,pl⟩,hr,pr⟩
    refine ⟨⟨i,hl,hr⟩,?_⟩
    rintro ⟨j,hl',hr'⟩
    by_cases h : j ≤ i-1
    · linarith [hx h]
    · linarith [hx (show i+1≤j+1 by omega)]

/-- Absence of singleton depth has a finite local interpretation even with gaps
and repeated starts. A nonempty singleton cell projects to a positive-length
open interval inside the chart. -/
theorem ae_circle_no_single_iff {x : ℤ → ℝ} {n : ℕ} (hn : 0<n) (hx : Monotone x)
    (hp : ∀i,x (i+n)=x i+1) (ha : ∀i:ℕ,i<n → x i∈RealCircle.chart) {w : ℝ} (hw : w≤1) :
    (∀ᵐ y ∂volume.restrict RealCircle.chart, (RealCircle.hits n (fun i:ℕ => x i) w y).card ≠ 1) ↔
    ∀i:ℤ, min (x i+w) (x (i+1)) ≤ max (x i) (x (i-1)+w) := by
  have point (y : ℝ) (hy : y∈RealCircle.chart) :
      (RealCircle.hits n (fun i:ℕ => x i) w y).card=1 ↔
      ∃ i:ℤ, y∈Ico (max (x i) (x (i-1)+w)) (min (x i+w) (x (i+1))) := by
    rw [←isolated_iff hx,block_iff_circle_card hn hx hp ha hy hw 0,
      block_iff_circle_card hn hx hp ha hy hw 1]
    omega
  rw [ae_restrict_iff' (show MeasurableSet RealCircle.chart from measurableSet_Ico)]
  constructor
  · intro ae i
    by_contra! fail
    let A := max (x i) (x (i-1)+w)
    let B := min (x i+w) (x (i+1))
    let q : ℤ := ⌊A⌋
    let l := A-(q:ℝ)
    let u := min 1 (B-(q:ℝ))
    have lo : 0≤l := Int.fract_nonneg A
    have top : l<1 := Int.fract_lt_one A
    have pos : l<u := lt_min top (by change A-(q:ℝ)<B-q; linarith)
    have bad : Ioo l u ⊆ {y | ¬(y∈RealCircle.chart →
        (RealCircle.hits n (fun i:ℕ => x i) w y).card ≠ 1)} := by
      rintro y ⟨hl,hu⟩ h
      have hy : y∈RealCircle.chart := ⟨lo.trans hl.le,hu.trans_le (min_le_left ..)⟩
      apply h hy ((point y hy).mpr ?_)
      refine ⟨i+(-q)*(n:ℤ),?_⟩
      have e0 := shift_periods hp i (-q)
      have e1 := shift_periods hp (i+1) (-q)
      have ep := shift_periods hp (i-1) (-q)
      rw [show i+-q*(n:ℤ)+1=i+1+-q*n by ring,
        show i+-q*(n:ℤ)-1=i-1+-q*n by ring,e0,e1,ep]
      push_cast
      have h₁ := le_max_left (x i) (x (i-1)+w)
      have h₂ := le_max_right (x i) (x (i-1)+w)
      have h₃ := min_le_left (x i+w) (x (i+1))
      have h₄ := min_le_right (x i+w) (x (i+1))
      have hhigh := hu.trans_le (min_le_right ..)
      change max (x i) (x (i-1)+w) - (q:ℝ) < y at hl
      change y < min (x i+w) (x (i+1)) - (q:ℝ) at hhigh
      simp only [mem_Ico,max_le_iff,lt_min_iff]
      constructor <;> constructor <;> linarith
    have hz := measure_mono_null bad (ae_iff.mp ae)
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz
    linarith
  · intro h
    exact Filter.Eventually.of_forall fun y hy eq => by
      obtain ⟨i,lo,hi⟩ := (point y hy).mp eq
      exact (not_lt_of_ge (h i)) (lo.trans_lt hi)

#print axioms ae_circle_no_single_iff
end
end DoubleHits.RealSpacing

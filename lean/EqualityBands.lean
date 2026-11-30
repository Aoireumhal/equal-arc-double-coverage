import EqualityDepth
import EqualityDepthSpacing
import EqualityGaps

/-! The two strict-slope equality cases for odd labelled circle layouts. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
open DoubleHits.RealSpacing
noncomputable section

theorem depthBand_spacings {n : ℕ} {x : ℤ → ℝ} {w : ℝ}
    (hn : 0<n) (hx : Monotone x) (hp : ∀ i, x (i+n)=x i+1)
    (ha : ∀ i:ℕ, i<n → x i ∈ chart) (hw1 : w ≤ 1) (k : ℕ) :
    depthBand n (fun i : ℕ => x i) w (k+1) ↔
      (∀ i, x (i+k+1)-x i ≤ w) ∧ (∀ i, w ≤ x (i+(k+2:ℕ))-x i) := by
  rw [← ae_circle_iff_spacing hn hx hp ha k hw1, ← ae_circle_cap_iff_spacing hn hx hp ha (k+2) hw1]
  constructor
  · intro h
    exact ⟨h.mono (fun _ hh => by rcases hh with h|h <;> omega),
           h.mono (fun _ hh => by rcases hh with h|h <;> omega)⟩
  · rintro ⟨lo,hi⟩
    filter_upwards [lo,hi] with y hy hz
    omega

variable {m : ℕ} {x : ℤ → ℝ} {w : ℝ}

theorem B_uniform_gap (hm : 2 ≤ m) (hx : Monotone x)
    (hp : ∀ i, x (i+((2*m+1:ℕ):ℤ))=x i+1)
    (ha : ∀ i:ℕ, i<2*m+1 → x i ∈ chart) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (full : ∀ᵐ y ∂volume.restrict chart, 1 ≤ (hits (2*m+1) (fun i : ℕ => x i) w y).card)
    (hg : ∀ i<2*m+1, (((2*m+1:ℕ):ℝ)-2)*(w-1/((2*m+1:ℕ):ℝ)) ≤
                       volume.real (survives (2*m+1) (fun j : ℕ => x j) w i)) :
    ∀ i, gap x i = 1/((2*m+1:ℕ):ℝ) := by
  obtain ⟨band,loss⟩ := (equality_B_iff (by omega) ha hw hw1 full).mp hg
  obtain ⟨one,two⟩ := (depthBand_spacings (by omega) hx hp ha hw1 0).mp band
  apply (short_equalLoss_iff hx hp ha hw1 ?_ ?_).mp loss
  · simpa using one
  · simpa using two

theorem C_periodic_gap (hm : 2 ≤ m) (hx : Monotone x)
    (hp : ∀ i, x (i+((2*m+1:ℕ):ℤ))=x i+1)
    (ha : ∀ i:ℕ, i<2*m+1 → x i ∈ chart) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (enough : 7 ≤ 2*m+1 ∨ ∀ᵐ y ∂volume.restrict chart, 1 ≤ (hits (2*m+1) (fun i : ℕ => x i) w y).card)
    (hg : ∀ i<2*m+1, 2*w+1-6/((2*m+1:ℕ):ℝ) ≤
                       volume.real (survives (2*m+1) (fun j : ℕ => x j) w i)) :
    Function.Periodic (gap x) 3 ∧ ∀ i, x (i+2)-x i ≤ w := by
  obtain ⟨band,loss⟩ := (equality_C_iff (by omega) ha hw hw1 enough).mp hg
  obtain ⟨two,three⟩ := (depthBand_spacings (by omega) hx hp ha hw1 1).mp band
  have two' (i : ℤ) : x (i+2)-x i ≤ w := by
    simpa only [Nat.cast_one,show i+1+1=i+2 by ring] using two i
  have three' (i : ℤ) : w ≤ x (i+3)-x i := by simpa using three i
  exact ⟨(middle_equalLoss_iff hx hp ha hw1 two' three').mp loss,two'⟩

theorem C_of_periodic_gap (hm : 2 ≤ m) (hx : Monotone x)
    (hp : ∀ i, x (i+((2*m+1:ℕ):ℤ))=x i+1)
    (ha : ∀ i:ℕ, i<2*m+1 → x i ∈ chart) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (h3w : ((2*m+1:ℕ):ℝ)*w ≤ 3) (hper : Function.Periodic (gap x) 3)
    (htwo : ∀ i, x (i+2)-x i ≤ w) :
    ∀ i<2*m+1, 2*w+1-6/((2*m+1:ℕ):ℝ) ≤
                       volume.real (survives (2*m+1) (fun j : ℕ => x j) w i) := by
  have hpos : (0:ℝ) < ((2*m+1:ℕ):ℝ) := by positivity
  have three (i : ℤ) : w ≤ x (i+3)-x i := by
    rw [(three_period_iff (by omega) hp).mp hper i]
    apply (le_div_iff₀ hpos).mpr
    linarith [mul_comm w ((2*m+1:ℕ):ℝ)]
  have band : depthBand (2*m+1) (fun i : ℕ => x i) w 2 := by
    apply (depthBand_spacings (by omega) hx hp ha hw1 1).mpr
    refine ⟨fun i => ?_,?_⟩
    · simpa only [Nat.cast_one,show i+1+1=i+2 by ring] using htwo i
    · simpa using three
  have full : ∀ᵐ y ∂volume.restrict chart, 1 ≤ (hits (2*m+1) (fun i : ℕ => x i) w y).card :=
    band.mono fun _ h => by rcases h with h|h <;> omega
  exact (equality_C_iff (by omega) ha hw hw1 (Or.inr full)).mpr
    ⟨band,(middle_equalLoss_iff hx hp ha hw1 htwo three).mpr hper⟩

end
end DoubleHits.RealCircle

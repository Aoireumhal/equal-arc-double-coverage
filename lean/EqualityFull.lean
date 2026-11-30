import RealLoss
import EqualityGaps

/-! Full guaranteed circle coverage and its critical three-spacing criterion. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
noncomputable section

private theorem level_le_one (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (k : ℕ) :
    volume.real (phaseLevel n a w k) ≤ 1 := by
  have h := measureReal_mono (μ:=volume) (show phaseLevel n a w k ⊆ chart from inter_subset_left)
    (show volume chart≠⊤ from measure_Ico_lt_top.ne)
  simpa [chart,Real.volume_real_Ico_of_le] using h

private theorem full_level_iff {n : ℕ} {a : ℕ → ℝ} {w : ℝ} (k : ℕ) :
    volume.real (phaseLevel n a w k)=1 ↔
      ∀ᵐ y ∂volume.restrict chart, k≤(hits n a w y).card := by
  rw [ae_restrict_iff' (show MeasurableSet chart from measurableSet_Ico),ae_iff]
  have eq : {y | ¬(y∈chart → k≤(hits n a w y).card)} =
      chart \ phaseLevel n a w k := by ext y; simp [phaseLevel]
  have fin : volume (chart \ phaseLevel n a w k)≠⊤ :=
    measure_ne_top_of_subset sdiff_subset (measure_Ico_lt_top.ne : volume chart ≠ ⊤)
  rw [eq,← measureReal_eq_zero_iff fin,measureReal_sdiff (show phaseLevel n a w k ⊆ chart from
    inter_subset_left) (measurable_phaseLevel n a w k) (measure_Ico_lt_top.ne : volume chart ≠ ⊤)]
  have one : volume.real chart=1 := by simp [chart]
  rw [one]
  constructor <;> intro h <;> linarith

/-- A single missed observation may be selected adversarially. Full success
under every deletion is equivalent to triple coverage a.e. on the circle. -/
theorem full_deletions_iff_triple {n : ℕ} {a : ℕ → ℝ} {w : ℝ} (hn : 0<n) :
    (∀ i<n, 1 ≤ volume.real (survives n a w i)) ↔
      ∀ᵐ y ∂volume.restrict chart, 3≤(hits n a w y).card := by
  rw [← full_level_iff]
  let D := volume.real (phaseLevel n a w 2)
  let T := volume.real (phaseLevel n a w 3)
  let L (i : ℕ) := volume.real (lossSet n a w i)
  have hd : D≤1 := level_le_one n a w 2
  have dl (i : ℕ) : volume.real (survives n a w i)=D-L i :=
    volume_survives_eq_sub_loss n a w i
  constructor
  · intro h
    have lower (i : ℕ) (hi : i<n) : 1≤D-L i := by simpa only [←dl i] using h i hi
    have pos (i : ℕ) : 0≤L i := ENNReal.toReal_nonneg
    have d : D=1 := by linarith [lower 0 hn,pos 0]
    have zero (i : ℕ) (hi : i<n) : L i=0 := by linarith [lower i hi,pos i]
    have total := sum_volume_loss n a w
    change (∑ i ∈ Finset.range n, L i) = 2*(D-T) at total
    rw [Finset.sum_eq_zero (fun i hi => zero i (Finset.mem_range.mp hi))] at total
    change T=1
    linarith
  · intro ht i _
    have sub : phaseLevel n a w 3 ⊆ survives n a w i := by
      rintro y ⟨hy,h3⟩
      have pred := Finset.pred_card_le_card_erase (s:=hits n a w y) (a:=i)
      change 3≤(hits n a w y).card at h3
      exact ⟨hy,by change 2≤((hits n a w y).erase i).card; omega⟩
    rw [←ht]
    exact measureReal_mono sub (measure_ne_top_of_subset inter_subset_left
      (measure_Ico_lt_top.ne : volume chart ≠ ⊤))

/-- A finite certificate for every sorted chart representative, including
coincident phases and the wrap from the last phase back to the first. -/
theorem full_deletions_iff_spacings {n : ℕ} (hn : 0<n) {a : ℕ → ℝ}
    (ha : ∀i<n,a i∈chart) (hs : ∀i j, i≤j → j<n → a i≤a j) {w : ℝ} (hw : w≤1) :
    (∀i<n, 1≤volume.real (survives n a w i)) ↔
      ∀ i:ℕ, i<n → RealSpacing.periodicStart n a ((i:ℤ)+3)-a i ≤ w := by
  rw [full_deletions_iff_triple hn,RealSpacing.ae_circle_iff_finite_spacings hn ha hs 2 hw]
  simp only [Nat.cast_ofNat,show ∀i:ℤ,i+2+1=i+3 by intro;ring]

/-- At w=3/n the mean of the three-step spacings equals their upper bound,
so each of them must equal w. -/
theorem critical_full_iff {n : ℕ} (hn : 3≤n) {x : ℤ → ℝ} (hx : Monotone x)
    (hp : ∀i,x (i+n)=x i+1) (hc : ∀i:ℕ,i<n → x (i:ℤ)∈chart) :
    (∀i<n, 1≤volume.real (survives n (fun j => x j) (3/(n:ℝ)) i)) ↔
      ∀ i:ℤ, x (i+3)-x i=3/(n:ℝ) := by
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hw : 3/(n:ℝ)≤1 := by apply (div_le_iff₀ npos).2; simpa using (show (3:ℝ)≤n by exact_mod_cast hn)
  rw [full_deletions_iff_triple (by omega),RealSpacing.ae_circle_iff_spacing (by omega) hx hp hc 2 hw]
  simp only [Nat.cast_ofNat,show ∀i:ℤ,i+2+1=i+3 by intro;ring]
  constructor
  · intro h
    apply RealSpacing.span_eq_of_upper_at_mean (by omega) hp 3 _ h
    push_cast
    field_simp
  · exact fun h i => (h i).le

#print axioms full_deletions_iff_triple
#print axioms full_deletions_iff_spacings
#print axioms critical_full_iff
end
end DoubleHits.RealCircle

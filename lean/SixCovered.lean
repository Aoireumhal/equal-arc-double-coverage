import EvenMany

/-! A covered six-arc maximizer has the usual middle-band geometry. At its
lower endpoint it is a two-fold tiling. Six arcs can also have gapped maximizers. -/
namespace DoubleHits.RealCircle
open MeasureTheory DoubleHits.RealSpacing Function
noncomputable section

theorem six_covered_layouts {w : ℝ} (hw : 0≤w) (hw1 : w≤1) (lo : 6*w<3)
    (p : ℕ → ℝ) (cover : ∀i, gap (ordered 6 p) i≤w) :
    LayoutOptimal 6 w p ↔ middleShape (ordered 6 p) w := by
  let x := ordered 6 p
  have hx := ordered_mono (n:=6) (by decide) p
  have hp := ordered_period (n:=6) (by decide) p
  have ha := ordered_mem (n:=6) p
  have hf : ∀ᵐ y ∂volume.restrict chart, 1≤(hits 6 (fun j:ℕ => x j) w y).card :=
    (ae_circle_iff_spacing (by decide) hx hp ha 0 hw1).mpr (by simpa [gap,x] using cover)
  have val : allWidthValue 6 w=2*w+1-6/((6:ℕ):ℝ) := by
    unfold allWidthValue lineC; norm_num [show ¬(3:ℝ)≤6*w by linarith]
  rw [layoutOptimal_sorted (by decide) hw hw1,val]
  unfold sortedGuarantee middleShape
  rw [equality_C_iff (by decide) ha hw hw1 (Or.inr hf),depthBand_spacings (by decide) hx hp ha hw1 1,
    equalLoss_iff_pair_periodic (by decide) hx hp ha hw1]
  simp only [Nat.cast_one,show ∀i:ℤ,i+1+1=i+2 by intro;ring]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩; exact ⟨a,b,(middle_pair_iff a b).mp h⟩
  · rintro ⟨a,b,h⟩; exact ⟨⟨a,b⟩,(middle_pair_iff a b).mpr h⟩

theorem six_covered_boundary (p : ℕ → ℝ) (cover : ∀i, gap (ordered 6 p) i≤1/3) :
    LayoutOptimal 6 (1/3) p ↔ ∀i:ℤ, ordered 6 p (i+2)-ordered 6 p i=1/3 := by
  let x := ordered 6 p
  have hp := ordered_period (n:=6) (by decide) p
  have hx := ordered_mono (n:=6) (by decide) p
  rw [six_covered_layouts (by norm_num) (by norm_num) (by norm_num) p cover]
  constructor
  · intro h
    exact span_eq_of_upper_at_mean (by decide) hp 2 (by norm_num) h.1
  · intro eq
    refine ⟨fun i => (eq i).le,fun i => ?_,fun i => ?_⟩
    · have h := hx (show i+2 ≤ i+3 by omega); linarith [eq i]
    · have a := eq i; have b := eq (i+3)
      dsimp [threeSpan]; rw [show i+2+3=i+3+2 by ring]; linarith

theorem six_covered_min_width {w : ℝ} (hw : 0≤w) (hw1 : w≤1) (lo : 6*w<3)
    (p : ℕ → ℝ) (cover : ∀i, gap (ordered 6 p) i≤w) (opt : LayoutOptimal 6 w p) : 1/3≤w := by
  by_contra! small
  have h := ((six_covered_layouts hw hw1 lo p cover).mp opt).1
  have eq := span_eq_of_upper_at_mean (by decide) (ordered_period (n:=6) (by decide) p) 2
    (c:=1/3) (by norm_num) (fun i => (h i).trans small.le) 0
  exact (not_lt_of_ge (eq ▸ h 0)) small

end
end DoubleHits.RealCircle

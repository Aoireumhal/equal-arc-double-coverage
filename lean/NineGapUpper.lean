import RealShortBound
import RealScore

/-! A quantitative improvement of the odd-window bound when a known arc is uncovered. -/
namespace DoubleHits.RealLine
open Set MeasureTheory
noncomputable section

/-- The containing segment competes with the total length of the odd-index windows
as an upper bound for the doubly covered set. There are 2m+1 labelled windows. -/
theorem span_ledger_bound {m : ℕ} {a : ℕ → ℝ} {L U w r : ℝ} (hm : 3 ≤ m)
    (ha : Monotone a) (hw : 0 ≤ w) (fit : ∀ i<2*m+1, L≤a i ∧ a i+w≤U)
    (hg : ∀ i<2*m+1, r≤volume.real (survives (2*m+1) a w i)) :
    (m:ℝ)*r ≤ ((m:ℝ)-3)*min ((m:ℝ)*w) (U-L)+(2*(m:ℝ)+1)*w := by
  let D := volume.real (level (2*m+1) a w 2)
  have sub : level (2*m+1) a w 2 ⊆ Ico L U := by
    intro y hy
    change 2 ≤ (hits (2*m+1) a w y).card at hy
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (hits (2*m+1) a w y).card by omega)
    obtain ⟨hin,hlo,hhi⟩ := mem_hits.mp hi
    exact ⟨(fit i hin).1.trans hlo,hhi.trans_le (fit i hin).2⟩
  have hlu : L ≤ U := by
    obtain ⟨hl,hu⟩ := fit 0 (by omega)
    linarith
  have cap : D ≤ U-L := by
    simpa only [D,Real.volume_real_Ico_of_le hlu] using
      (measureReal_mono (μ:=volume) sub measure_Ico_lt_top.ne)
  obtain ⟨odds,mass,deletions⟩ := depth_ledger ha hw hg
  have hn : (3:ℝ) ≤ m := by exact_mod_cast hm
  have limit := mul_le_mul_of_nonneg_left (le_min odds cap) (sub_nonneg.mpr hn)
  nlinarith only [mass,deletions,limit]

end
end DoubleHits.RealLine

namespace DoubleHits.RealCircle
open Set MeasureTheory
noncomputable section

/-- The clockwise half-open arc of length δ from c contains no covered phase. -/
def gapAfter (n : ℕ) (a : ℕ → ℝ) (w c δ : ℝ) : Prop :=
  ∀ y ∈ chart, rotate c y < δ → hits n a w y = ∅

/-- For 2m+1 arcs on the unit circle, an actual gap of length δ confines all
unwrapped windows to a segment of length 1-δ. -/
theorem gap_width_upper {m : ℕ} {a : ℕ → ℝ} {w r c δ : ℝ}
    (hm : 3≤m) (ha : ∀ i<2*m+1, a i∈chart) (hw : 0<w) (hw1 : w≤1)
    (hc : c∈chart) (hδ : 0<δ) (gap : gapAfter (2*m+1) a w c δ)
    (hg : ∀ i<2*m+1, r≤volume.real (survives (2*m+1) a w i)) :
    (m:ℝ)*r ≤ ((m:ℝ)-3)*min ((m:ℝ)*w) (1-δ)+(2*(m:ℝ)+1)*w := by
  have cut : hits (2*m+1) a w c=∅ := gap c hc (by simpa [rotate] using hδ)
  obtain ⟨b,e,hb,he,coords,fit,transport⟩ := sorted_cut ha hc hw1 cut
  apply RealLine.span_ledger_bound hm hb hw.le
  · intro i hi
    refine ⟨?_,(fit i hi).2⟩
    rw [coords i hi]
    by_contra! bad
    have active := (he i).2 hi
    have empty := gap (a (e i)) (ha _ active) bad
    have own : e i ∈ hits (2*m+1) a w (a (e i)) := mem_hits.mpr ⟨active,by simpa [rotate] using hw⟩
    simp [empty] at own
  · intro i hi
    rw [←transport i]
    exact hg _ ((he i).2 hi)

/-- When the containing span is the active constraint, its contribution is linear in δ. -/
theorem gap_width_linear {m : ℕ} {a : ℕ → ℝ} {w r c δ : ℝ}
    (hm : 3≤m) (ha : ∀ i<2*m+1, a i∈chart) (hw : 0<w) (hw1 : w≤1)
    (hc : c∈chart) (hδ : 0<δ) (gap : gapAfter (2*m+1) a w c δ) (wide : 1-δ≤(m:ℝ)*w)
    (hg : ∀ i<2*m+1, r≤volume.real (survives (2*m+1) a w i)) :
    r ≤ (((m:ℝ)-3)+(2*(m:ℝ)+1)*w-((m:ℝ)-3)*δ)/m := by
  have h := gap_width_upper hm ha hw hw1 hc hδ gap hg
  rw [min_eq_right wide] at h
  apply (le_div_iff₀ (show 0<(m:ℝ) by exact_mod_cast (show 0<m by omega))).2
  linarith [mul_comm r (m:ℝ)]

/-- A positive gap yields a strict improvement over the unit-span bound for m > 3. -/
theorem gap_width_strict {m : ℕ} {a : ℕ → ℝ} {w r c δ : ℝ}
    (hm : 3<m) (ha : ∀ i<2*m+1, a i∈chart) (hw : 0<w) (hw1 : w≤1)
    (hc : c∈chart) (hδ : 0<δ) (gap : gapAfter (2*m+1) a w c δ) (wide : 1≤(m:ℝ)*w)
    (hg : ∀ i<2*m+1, r≤volume.real (survives (2*m+1) a w i)) :
    r < (((m:ℝ)-3)+(2*(m:ℝ)+1)*w)/m := by
  have h := gap_width_linear hm.le ha hw hw1 hc hδ gap (by linarith) hg
  have hm' : (3:ℝ)<m := by exact_mod_cast hm
  apply lt_of_le_of_lt h
  exact (div_lt_div_iff_of_pos_right (by linarith)).mpr
    (sub_lt_self _ (mul_pos (sub_pos.mpr hm') hδ))

/-- For nine windows of width 3/10 the loss from an uncovered arc is δ/4. -/
theorem nine_gap_width_upper {a : ℕ → ℝ} {r c δ : ℝ} (ha : ∀ i<9, a i∈chart)
    (hc : c∈chart) (hδ : 0<δ) (gap : gapAfter 9 a (3/10) c δ)
    (hg : ∀ i<9, r≤volume.real (survives 9 a (3/10) i)) : r≤37/40-δ/4 := by
  have h := gap_width_linear (m:=4) (by decide) ha (by norm_num : 0<(3:ℝ)/10)
    (by norm_num) hc hδ gap (by norm_num; linarith) hg
  norm_num at h
  linarith

end
end DoubleHits.RealCircle

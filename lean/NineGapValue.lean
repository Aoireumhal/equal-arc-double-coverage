import NineGapFixed

/-! Exact supremum over layouts with a genuine uncovered arc. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
noncomputable section

/-- Actual scores of layouts with a missing phase; at positive widths a missing
phase belongs to a nontrivial half-open gap, as the shorter-span theorem shows. -/
def nineGappedScores (w : ℝ) : Set ℝ :=
  {r | ∃ p : ℕ → ℝ, HasUncoveredPhase 9 p w ∧ score 4 w p=r}

theorem fitsSpan_iff_gapAfter {n : ℕ} {p : ℕ → ℝ} {w δ : ℝ}
    (hw : 0<w) (hw1 : w≤1) (hd : 0<δ) (hd1 : δ<1) :
    FitsSpan n p w (1-δ) ↔ ∃ c∈chart, gapAfter n (phases p) w c δ := by
  constructor
  · intro hf
    obtain ⟨c,hc,tail⟩ := fitsSpan_tail hw.le hf
    obtain ⟨z,hz,hz'⟩ := rotate_surjective_on_chart hc
      (show 1-δ∈chart from ⟨by linarith,by linarith⟩)
    refine ⟨z,hz,fun y hy small => tail y hy ?_⟩
    rw [←rotate_rotate hc hz hy,hz'] at small
    by_contra! lt
    rw [rotate,ite_eq_left lt] at small
    linarith [(rotate_mem hc hy).1]
  · rintro ⟨c,hc,gap⟩
    obtain ⟨z,hz,hz'⟩ := rotate_surjective_on_chart hc (show δ∈chart from ⟨hd.le,hd1⟩)
    refine ⟨z,hz,?_⟩
    intro i hi
    have ha := phases_mem p i
    have cut := gap c hc (by simpa [rotate] using hd)
    have nohit : ¬rotate (phases p i) c<w := by
      intro h; have H : i∈hits n (phases p) w c := mem_hits.mpr ⟨hi,h⟩; rw [cut] at H; exact Finset.notMem_empty _ H
    have bound := cut_end_le_one hc ha hw1 nohit
    have arr : δ≤rotate c (phases p i) := by
      by_contra! h
      have nil := gap _ ha h
      have H : i∈hits n (phases p) w (phases p i) := mem_hits.mpr
        ⟨hi,by simpa [rotate] using hw⟩
      rw [nil] at H; exact Finset.notMem_empty _ H
    rw [←rotate_rotate hc hz ha,hz',rotate,ite_eq_right (not_lt.mpr arr)]
    linarith

private theorem value_drop (w : ℝ) {S : ℝ} (hS : S≤1) :
    nineSpanValue w 1-(1-S)≤nineSpanValue w S := by
  have h1 : nineSpanValue w 1≤1 := min_le_left ..
  have h2 : nineSpanValue w 1≤(1+9*w)/4 := (min_le_right ..).trans (min_le_left ..)
  have h3 : nineSpanValue w 1≤13*w/4 := (min_le_right ..).trans (min_le_right ..)
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

/-- On the open-gap class the closure value is a least upper bound, including w=0. -/
theorem nine_gapped_isLUB {w : ℝ} (hw : 0≤w) (hw1 : w<1) :
    IsLUB (nineGappedScores w) (nineSpanValue w 1) := by
  have attain (L : ℝ) (hL : w≤L) (hL1 : L<1) : nineSpanValue w L ∈ nineGappedScores w := by
    obtain ⟨p,hp,val⟩ := (nine_fixed_span_max hw hL hL1.le).1
    exact ⟨p,gapped_of_fitsSpan (by decide) hw hL1 hp,val⟩
  constructor
  · rintro _ ⟨p,gap,rfl⟩
    rcases hw.eq_or_lt with e|pos
    · subst w
      have H := (exact_value_all_windows (n:=9) (by decide) (w:=0) le_rfl zero_le_one).2
        (show score 4 0 p ∈ guarantees 9 0 from ⟨p,(le_score_iff (m:=4) (w:=0) (p:=p)).mp le_rfl⟩)
      norm_num [allWidthValue,shortValue,lineB] at H
      simpa [nineSpanValue] using H
    · obtain ⟨L,hL,hfit⟩ := (gapped_iff_shorter_span (by decide) pos hw1.le).mp gap
      obtain ⟨c,hc,e⟩ := hfit
      exact nine_span_upper hw hw1.le le_rfl ⟨c,hc,fun i hi => (e i hi).trans hL.le⟩
  · intro b ub
    by_contra! small
    let L := (1+max w (1-(nineSpanValue w 1-b)))/2
    have mx : max w (1-(nineSpanValue w 1-b))<1 := max_lt hw1 (by linarith)
    have hL : L<1 := by dsimp [L]; linarith
    have wL : w≤L := by dsimp [L]; linarith [le_max_left w (1-(nineSpanValue w 1-b))]
    have low := value_drop w hL.le
    have high := ub (attain L wL hL)
    dsimp [L] at high low
    linarith [le_max_right w (1-(nineSpanValue w 1-b))]

theorem nine_gapped_attained_iff {w : ℝ} (hw : 0≤w) (hw1 : w<1) :
    nineSpanValue w 1 ∈ nineGappedScores w ↔ 4*w<1 := by
  constructor
  · rintro ⟨p,hg,eq⟩
    by_contra! big
    have pos : 0<w := by linarith
    obtain ⟨L,hL,fit⟩ := (gapped_iff_shorter_span (by decide) pos hw1.le).mp hg
    obtain ⟨c,hc,ends⟩ := fit
    have wl : w≤L := by linarith [ends 0 (by decide), (rotate_mem hc (phases_mem p 0)).1]
    have h := nine_span_upper hw wl hL.le (p:=p) ⟨c,hc,ends⟩
    rw [eq] at h
    have left : nineSpanValue w L≤L := min_le_left ..
    have mid : nineSpanValue w L≤(L+9*w)/4 := (min_le_right ..).trans (min_le_left ..)
    unfold nineSpanValue at h
    simp only [min_def] at h
    split_ifs at h <;> linarith
  · intro h
    obtain ⟨p,hp,eq⟩ := (nine_fixed_span_max (L:=4*w) hw (by linarith) h.le).1
    refine ⟨p,gapped_of_fitsSpan (by decide) hw h hp,eq.trans ?_⟩
    unfold nineSpanValue; simp only [min_def]; split_ifs <;> linarith

/-- The requested numerical supremum, and its nonattainment. -/
theorem nine_three_tenths_supremum :
    IsLUB (nineGappedScores (3/10)) (37/40) ∧ (37/40:ℝ)∉nineGappedScores (3/10) := by
  have val : nineSpanValue (3/10) 1=37/40 := by norm_num [nineSpanValue,min_def]
  rw [←val]
  exact ⟨nine_gapped_isLUB (by norm_num) (by norm_num),
    fun h => by have := (nine_gapped_attained_iff (by norm_num : (0:ℝ)≤3/10) (by norm_num)).mp h; norm_num at this⟩

/-- Prescribing a positive empty arc of length δ gives an actual maximum. -/
theorem nine_three_tenths_gap_tradeoff {δ : ℝ} (hd : 0<δ) (hfeas : δ≤7/10) :
    IsGreatest {r | ∃ p : ℕ → ℝ, (∃ c∈chart, gapAfter 9 (phases p) (3/10) c δ) ∧ score 4 (3/10) p=r}
      (if δ≤1/10 then 37/40-δ/4 else 1-δ) := by
  have iff' (p : ℕ → ℝ) := fitsSpan_iff_gapAfter (n:=9) (p:=p) (by norm_num : (0:ℝ)<3/10)
    (by norm_num) hd (by linarith)
  have seteq : {r | ∃ p : ℕ → ℝ, (∃ c∈chart, gapAfter 9 (phases p) (3/10) c δ) ∧ score 4 (3/10) p=r} =
      nineSpanScores (3/10) (1-δ) := by
    ext r; simp only [nineSpanScores,Set.mem_ofPred_eq,←iff']
  rw [seteq,show (if δ≤1/10 then 37/40-δ/4 else 1-δ)=nineSpanValue (3/10) (1-δ) by
    unfold nineSpanValue; simp only [min_def]; split_ifs <;> linarith]
  exact nine_fixed_span_max (by norm_num) (by linarith) (by linarith)

theorem nine_width_one_no_gap : nineGappedScores 1=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨p,⟨c,hc,cut⟩,_⟩
  have h : 0 ∈ hits 9 (phases p) 1 c := mem_hits.mpr ⟨by decide,(rotate_mem (phases_mem p 0) hc).2⟩
  simp [cut] at h

#print axioms nine_three_tenths_supremum
#print axioms nine_three_tenths_gap_tradeoff
end
end DoubleHits.RealCircle

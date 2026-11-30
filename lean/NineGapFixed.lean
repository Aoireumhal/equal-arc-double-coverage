import NineGapSupport
import NineGapUpper
import NineGapWitness

/-! Nine equal windows constrained to a cut-open arc of length L. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
noncomputable section

def nineSpanValue (w L : ℝ) := min L (min ((L+9*w)/4) (13*w/4))

def nineSpanScores (w L : ℝ) : Set ℝ :=
  {r | ∃ p : ℕ → ℝ, FitsSpan 9 p w L ∧ score 4 w p=r}

theorem nine_span_upper {w L : ℝ} (hw : 0≤w) (hwL : w≤L) (h1 : L≤1)
    {p : ℕ → ℝ} (hf : FitsSpan 9 p w L) : score 4 w p≤nineSpanValue w L := by
  obtain ⟨b,e,mono,act,fit,tr⟩ := sorted_inside_span (by decide) h1 hf
  have all (i : ℕ) (hi : i<9) : score 4 w p ≤ volume.real (RealLine.survives 9 b w i) := by
    rw [←tr i]
    exact (le_score_iff.mp le_rfl) _ ((act i).mpr hi)
  have bound := RealLine.span_ledger_bound (m:=4) (L:=0) (U:=L) (by decide) mono hw fit all
  norm_num at bound
  have sub : RealLine.survives 9 b w 0 ⊆ Ico 0 L := by
    intro y hy
    change 2≤((RealLine.hits 9 b w y).erase 0).card at hy
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<((RealLine.hits 9 b w y).erase 0).card by omega)
    obtain ⟨hin,hl,hr⟩ := RealLine.mem_hits.mp (Finset.mem_erase.mp hi).2
    exact ⟨(fit i hin).1.trans hl,hr.trans_le (fit i hin).2⟩
  have cap := measureReal_mono (μ:=volume) sub measure_Ico_lt_top.ne
  rw [Real.volume_real_Ico_of_le (hw.trans hwL),sub_zero] at cap
  exact le_min ((all 0 (by decide)).trans cap) (le_min
    (by linarith [min_le_right (4*w) L]) (by linarith [min_le_left (4*w) L]))

private def tripleStart (w L : ℝ) (j : ℕ) : ℝ :=
  if j<3 then 0 else if j<6 then (L-w)/2 else L-w

private theorem dense_witness {w L : ℝ} (hw : 0<w) (hwL : w≤L) (h1 : L≤1) (hd : L≤3*w) :
    ∃ p : ℕ → ℝ, FitsSpan 9 p w L ∧ L≤score 4 w p := by
  let p := tripleStart w L
  have bounds (i : ℕ) : 0≤p i ∧ p i+w≤L := by
    dsimp [p,tripleStart]; split_ifs <;> constructor <;> linarith
  have ha (i : ℕ) (_ : i<9) : p i∈chart := ⟨(bounds i).1,by linarith [(bounds i).2]⟩
  refine ⟨p,fitsSpan_of_chart ha (fun j _ => (bounds j).2),le_score_iff.mpr ?_⟩
  intro i hi
  have tr := survives_relabel (a:=p) (b:=phases p) w (Equiv.refl ℕ) (fun _ => Iff.rfl)
    (fun j hj => Int.fract_eq_self.mpr (ha j hj)) i
  rw [tr,survives_of_no_wrap ha (fun j _ => (bounds j).2.trans h1)]
  have sub : Ico 0 L ⊆ RealLine.survives 9 p w i := by
    intro y hy
    let H := RealLine.hits 9 p w y
    have three (j : ℕ) (_ : j+2<9) (hm : ∀ k∈({j,j+1,j+2}:Finset ℕ), k∈H) : 3≤H.card := by
      have c := Finset.card_le_card hm
      simpa [show j+1≠j+2 by omega,show j≠j+1 by omega,show j≠j+2 by omega] using c
    have h3 : 3≤H.card := by
      by_cases l : y<w
      · apply three 0 (by decide)
        intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        apply RealLine.mem_hits.mpr
        rcases hk with rfl|rfl|rfl <;> simpa [p,tripleStart] using And.intro hy.1 l
      by_cases m : y<(L-w)/2+w
      · apply three 3 (by decide)
        intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        apply RealLine.mem_hits.mpr
        have lo : (L-w)/2≤y := by linarith
        rcases hk with rfl|rfl|rfl <;> simpa [p,tripleStart] using And.intro lo m
      · apply three 6 (by decide)
        intro k hk; simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        apply RealLine.mem_hits.mpr
        have lo : L-w≤y := by linarith
        have hr : y<L-w+w := by linarith [hy.2]
        rcases hk with rfl|rfl|rfl <;> simpa [p,tripleStart] using And.intro lo hr
    change 2≤(H.erase i).card
    have := Finset.pred_card_le_card_erase (s:=H) (a:=i)
    omega
  have fin : RealLine.survives 9 p w i ⊆ chart :=
    (survives_of_no_wrap ha (fun j _ => (bounds j).2.trans h1) i) ▸ inter_subset_left
  have m := measureReal_mono (μ:=volume) sub (measure_ne_top_of_subset fin measure_Ico_lt_top.ne)
  simpa [Real.volume_real_Ico_of_le (hw.le.trans hwL)] using m

private theorem sparse_witness {w L t : ℝ} (hw : 0<w) (ht : 0≤t) (htw : t≤w)
    (fit : 3*w+t≤L) (h1 : L≤1) :
    ∃ p : ℕ → ℝ, FitsSpan 9 p w L ∧ 3*w+t/4 ≤ score 4 w p := by
  let p := DoubleHits.NineGap.start w t
  have bd (j : ℕ) (hj : j<9) := DoubleHits.NineGap.start_bounds ht htw hj
  have ha (j : ℕ) (hj : j<9) : p j∈chart := ⟨(bd j hj).1, by dsimp [p]; linarith [(bd j hj).2]⟩
  refine ⟨p,fitsSpan_of_chart ha (fun j hj => (bd j hj).2.trans fit),le_score_iff.mpr ?_⟩
  intro i hi
  have tr := survives_relabel (a:=p) (b:=phases p) w (Equiv.refl ℕ) (fun _ => Iff.rfl)
    (fun j hj => Int.fract_eq_self.mpr (ha j hj)) i
  rw [tr]
  change 3*w+t/4 ≤ volume.real (survives 9 (DoubleHits.NineGap.start w t) w i)
  rw [DoubleHits.NineGap.circle_each ht htw (fit.trans h1) i hi]
  split <;> linarith

/-- Exact constrained maximum, allowing any rotation, coincident phases, and any 0≤w≤L≤1. -/
theorem nine_fixed_span_max {w L : ℝ} (hw : 0≤w) (hwL : w≤L) (h1 : L≤1) :
    IsGreatest (nineSpanScores w L) (nineSpanValue w L) := by
  have upper : ∀ p : ℕ → ℝ, FitsSpan 9 p w L → score 4 w p ≤ nineSpanValue w L :=
    fun _ h => nine_span_upper hw hwL h1 h
  refine ⟨?_,fun _ ⟨p,h,eq⟩ => eq ▸ upper p h⟩
  suffices h : ∃ p : ℕ → ℝ, FitsSpan 9 p w L ∧ nineSpanValue w L≤score 4 w p by
    obtain ⟨p,hp,low⟩ := h; exact ⟨p,hp,le_antisymm (upper p hp) low⟩
  rcases hw.eq_or_lt with hz|pos
  · subst w
    refine ⟨fun _ => 0,fitsSpan_of_chart (fun _ _ => ⟨le_rfl,zero_lt_one⟩) (fun _ _ => by simpa using hwL),?_⟩
    apply le_score_iff.mpr
    intro i hi
    exact le_trans (by unfold nineSpanValue; exact (min_le_right ..).trans ((min_le_right ..).trans (by norm_num))) measureReal_nonneg
  by_cases dense : L≤3*w
  · obtain ⟨p,h,lo⟩ := dense_witness pos hwL h1 dense
    exact ⟨p,h, (min_le_left ..).trans lo⟩
  by_cases middle : L≤4*w
  · obtain ⟨p,h,lo⟩ := sparse_witness pos (t:=L-3*w) (by linarith) (by linarith) (by linarith : 3*w+(L-3*w)≤L) h1
    exact ⟨p,h,le_trans ((min_le_right ..).trans (min_le_left ..)) (by linarith)⟩
  · obtain ⟨p,h,lo⟩ := sparse_witness pos (t:=w) pos.le le_rfl (by linarith : 3*w+w≤L) h1
    exact ⟨p,h,le_trans ((min_le_right ..).trans (min_le_right ..)) (by linarith)⟩

end
end DoubleHits.RealCircle

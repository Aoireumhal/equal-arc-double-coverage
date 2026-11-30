import EvenShort

/-! The three possible six-window patterns after cutting an optimal layout at a gap. -/
namespace DoubleHits.RealCircle
open MeasureTheory
noncomputable section

/-- The first and last two starts coincide. The middle two are either another separated
pair, the inner members of two triples, or the two starts of a bridge. -/
def sixGapShape (x : ℤ → ℝ) (k : ℤ) (w : ℝ) : Prop :=
  x (k+1)=x k ∧ x (k+4)=x (k+5) ∧
  ((x (k+2)=x (k+3) ∧ x k+w ≤ x (k+2) ∧ x (k+2)+w ≤ x (k+5)) ∨
   (x (k+2)=x k ∧ x (k+3)=x (k+5) ∧ x k+w ≤ x (k+5)) ∨
   (x k < x (k+2) ∧ x (k+2)<x k+w ∧
    x (k+3)=x k+w ∧ x (k+5)=x (k+2)+w))

theorem six_gap_shape_of_geometry {x : ℤ → ℝ} {k : ℤ} {w : ℝ}
    (hx : Monotone x) (hp : ∀ i, x (i+6)=x i+1) (hw : 0<w)
    (cut : x (k-1)+w ≤ x k)
    (sing : ∀ i : ℤ, min (x i+w) (x (i+1)) ≤ max (x i) (x (i-1)+w))
    (cap : ∀ i : ℤ, w ≤ x (i+3)-x i) : sixGapShape x k w := by
  have first : x (k+1)=x k := by
    apply le_antisymm _ (hx (by omega))
    by_contra! h
    have H := sing k
    rw [max_eq_left cut] at H
    exact (not_lt_of_ge H) (lt_min (by linarith) h)
  have cut' : x (k+5)+w ≤ x (k+6) := by
    have h := hp (k-1)
    rw [show k-1+6=k+5 by ring] at h
    rw [h,hp k]
    linarith
  have last : x (k+4)=x (k+5) := by
    apply le_antisymm (hx (by omega))
    by_contra! h
    have H := sing (k+5)
    rw [show k+5+1=k+6 by ring,show k+5-1=k+4 by ring,min_eq_left cut'] at H
    exact (not_lt_of_ge H) (max_lt (by linarith) (by linarith))
  refine ⟨first,last,?_⟩
  have cw : x k+w ≤ x (k+3) := by linarith [cap k]
  have bw : x (k+2)+w ≤ x (k+5) := by
    have h := cap (k+2)
    rw [show k+2+3=k+5 by ring] at h
    linarith
  by_cases mid : x (k+2) = x (k+3)
  · exact Or.inl ⟨mid,mid ▸ cw,bw⟩
  have midlt := lt_of_le_of_ne (hx (show k+2≤k+3 by omega)) mid
  have mleft := sing (k+2)
  rw [show k+2+1=k+3 by ring,show k+2-1=k+1 by ring,first] at mleft
  have mright := sing (k+3)
  rw [show k+3+1=k+4 by ring,show k+3-1=k+2 by ring,last] at mright
  have plt : x (k+2) < x k+w := by
    by_contra! ng
    rw [max_eq_left ng] at mleft
    exact (not_lt_of_ge mleft) (lt_min (by linarith) midlt)
  have right : x (k+3)=x (k+5) ∨ x (k+5)=x (k+2)+w := by
    by_cases h : x (k+3)=x (k+5)
    · exact Or.inl h
    refine Or.inr (le_antisymm ?_ bw)
    by_contra! gt
    have a : x (k+3) < x (k+5) := lt_of_le_of_ne (hx (by omega)) h
    exact (not_lt_of_ge mright)
      (lt_min (max_lt (by linarith) (by linarith)) (max_lt a gt))
  rw [max_eq_right plt.le] at mleft
  by_cases pz : x (k+2)=x k
  · apply Or.inr ∘ Or.inl
    rcases right with h | h
    · exact ⟨pz,h,h ▸ cw⟩
    · rw [pz] at h
      have qz : x (k+3)=x (k+5) := le_antisymm (hx (by omega)) (by linarith)
      exact ⟨pz,qz,h.ge⟩
  · apply Or.inr ∘ Or.inr
    have ppos : x k < x (k+2) := lt_of_le_of_ne (hx (by omega)) (Ne.symm pz)
    have q : x (k+3)=x k+w := by
      apply le_antisymm _ cw
      by_contra! gt
      exact (not_lt_of_ge mleft) (lt_min (by linarith) gt)
    refine ⟨ppos,plt,q,?_⟩
    rcases right with h | h
    · linarith
    · exact h

theorem six_gap_shape_of_guarantee {x : ℤ → ℝ} {k : ℤ} {w : ℝ}
    (hx : Monotone x) (hp : ∀ i, x (i+6)=x i+1)
    (ha : ∀ i:ℕ, i<6 → x i ∈ chart) (hw : 0<w) (hw1 : w≤1)
    (cut : x (k-1)+w ≤ x k)
    (hg : ∀ i<6, 2*w ≤ volume.real (survives 6 (fun j : ℕ => x j) w i)) :
    sixGapShape x k w := by
  obtain ⟨sing,cap,_⟩ := (six_short_geometry hx hp ha hw.le hw1).mp hg
  exact six_gap_shape_of_geometry hx hp hw cut sing cap

private def sixCell (x : ℤ → ℝ) (w l : ℝ) (i : ℤ) : Prop :=
  min (x i+w) (x (i+1)) ≤ max (x i) (x (i-1)+w) ∧ w ≤ x (i+3)-x i ∧
    RealSpacing.pairLength x w i = if i%2=0 then l else 0

private lemma cell_period {x : ℤ → ℝ} (hp : ∀i, x (i+6) = x i+1) (w l : ℝ) :
    Function.Periodic (sixCell x w l) 6 := by
  intro i
  simp only [sixCell,RealSpacing.pairLength,show i+6+1=i+1+6 by ring,
    show i+6-1=i-1+6 by ring,show i+6+2=i+2+6 by ring,show i+6+3=i+3+6 by ring,hp,
    show (i+6)%2=i%2 by omega,show x i+1+w=x i+w+1 by ring,
    show x (i-1)+1+w=x (i-1)+w+1 by ring,min_add_add_right,max_add_add_right,
    add_sub_add_right_eq_sub,add_le_add_iff_right]

private lemma all_six {P : ℤ → Prop} (hp : Function.Periodic P 6)
    (h : ∀ i : ℤ, 0 ≤ i → i < 6 → P i) (i : ℤ) : P i := by
  have per := hp.int_mul (i/6) (i%6)
  change P (i%6 + i/6*6) = P (i%6) at per
  rw [show i%6+i/6*6=i by omega] at per
  exact per.mpr (h _ (by omega) (by omega))

set_option maxHeartbeats 900000 in
private lemma shape_cells_zero {x : ℤ → ℝ} {w : ℝ} (hp : ∀i, x (i+6) = x i+1)
    (hw : 0<w) (cut : x (-1)+w ≤ x 0) (sh : sixGapShape x 0 w) :
    ∃ l, ∀ i : ℤ, sixCell x w l i := by
  have h6 := hp 0
  have h7 := hp 1
  have h8 := hp 2
  have hm1 := hp (-1)
  norm_num at h6 h7 h8 hm1
  change x 1=x 0 ∧ x 4=x 5 ∧ _ at sh
  obtain ⟨h1,h4,cases⟩ := sh
  norm_num at cases
  rcases cases with A | B | C
  · obtain ⟨h23,h02,h25⟩ := A
    refine ⟨w,all_six (cell_period hp w w) ?_⟩
    intro i lo hi
    interval_cases i <;> norm_num [sixCell,RealSpacing.pairLength,h6,h7,h8,h1,h4,h23] at * <;>
      (repeat' apply And.intro) <;>
      first | linarith | (simp only [min_def,max_def]; split_ifs <;> linarith)
  · obtain ⟨h20,h35,hs⟩ := B
    refine ⟨0,all_six (cell_period hp w 0) ?_⟩
    intro i lo hi
    interval_cases i <;> norm_num [sixCell,RealSpacing.pairLength,h6,h7,h8,h1,h4,h20,h35] at * <;>
      linarith
  · obtain ⟨h02,h2w,h3,h5⟩ := C
    have end_le : x 2+w+w ≤ x 0+1 := by linarith
    have left_end : x (-1)+1=x 2+w := by linarith
    refine ⟨x 2-x 0,all_six (cell_period hp w (x 2-x 0)) ?_⟩
    intro i lo hi
    interval_cases i <;> norm_num [sixCell,RealSpacing.pairLength,h6,h7,h8,h1,h4,h3,h5] at * <;>
      (repeat' apply And.intro) <;>
      first | linarith | (simp only [min_def,max_def]; split_ifs <;> linarith)

/-- Each of the three cut patterns attains the six-window bound. -/
theorem six_guarantee_of_gap_shape {x : ℤ → ℝ} {k : ℤ} {w : ℝ}
    (hx : Monotone x) (hp : ∀ i, x (i+6)=x i+1)
    (ha : ∀ i:ℕ, i<6 → x i ∈ chart) (hw : 0<w) (hw1 : w≤1)
    (cut : x (k-1)+w ≤ x k) (sh : sixGapShape x k w) :
    ∀ i<6, 2*w ≤ volume.real (survives 6 (fun j : ℕ => x j) w i) := by
  let y (i : ℤ) := x (k+i)
  have per (i : ℤ) : y (i+6)=y i+1 := by simp only [y,← add_assoc,hp]
  have cut' : y (-1)+w ≤ y 0 := by simpa [y,sub_eq_add_neg] using cut
  have sh' : sixGapShape y 0 w := by simpa [sixGapShape,y] using sh
  obtain ⟨l,h⟩ := shape_cells_zero per hw cut' sh'
  have cells (i : ℤ) :
      min (x i+w) (x (i+1)) ≤ max (x i) (x (i-1)+w) ∧ w ≤ x (i+3)-x i ∧
      RealSpacing.pairLength x w i = if (i-k)%2=0 then l else 0 := by
    have t := h (i-k)
    simpa only [sixCell,y,RealSpacing.pairLength,show k+(i-k)=i by ring,
      show k+(i-k+1)=i+1 by ring,show k+(i-k-1)=i-1 by ring,
      show k+(i-k+3)=i+3 by ring,show k+(i-k+2)=i+2 by ring] using t
  have common (i : ℤ) : RealSpacing.pairLength x w (i-1)+RealSpacing.pairLength x w i=l := by
    rw [(cells (i-1)).2.2,(cells i).2.2]
    split_ifs <;> first | omega | ring
  exact (six_short_geometry hx hp ha hw.le hw1).mpr
    ⟨fun i => (cells i).1,fun i => (cells i).2.1,
      fun i _ j _ => (common i).trans (common j).symm⟩

end
end DoubleHits.RealCircle

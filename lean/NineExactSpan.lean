import RealCircle
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Nine real-line intervals with prescribed outer span, including its declining
branch. The constraint is a fixed distance from the first start to the last end. -/
namespace DoubleHits.NineExactSpan
open Set MeasureTheory
noncomputable section

private theorem window_between {p : ℕ → ℝ} (hs : Monotone p) {a b i : ℕ} {y w : ℝ}
    (ha : y ∈ Ico (p a) (p a+w)) (hb : y ∈ Ico (p b) (p b+w)) (lo : a ≤ i) (hi : i≤b) :
    y∈Ico (p i) (p i+w) := ⟨(hs hi).trans hb.1,ha.2.trans_le (by linarith [hs lo])⟩

/-- Delete the odd label between starts 2j and 2j+2. Outside the three other
odd windows, a surviving double hit must use exactly those two even neighbors. -/
theorem alternating_upper {p : ℕ → ℝ} (hs : Monotone p) {w : ℝ} (hw : 0≤w) {j : ℕ}
    (hj : j<4) : volume.real (RealLine.survives 9 p w (2*j+1)) ≤
      3*w+max (w-(p (2*j+2)-p (2*j))) 0 := by
  classical
  let W (i : ℕ) := Ico (p i) (p i+w)
  let J := (Finset.range 4).erase j
  let U := ⋃ l ∈ J, W (2*l+1)
  let V := Ico (p (2*j+2)) (p (2*j)+w)
  have sub : RealLine.survives 9 p w (2*j+1) ⊆ U ∪ V := by
    intro y hy
    by_cases hU : y∈U
    · exact Or.inl hU
    right
    have absent (l : ℕ) (hl : l<4) (h : y∈W (2*l+1)) : l=j := by
      by_contra q
      apply hU
      exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨q,Finset.mem_range.mpr hl⟩,h⟩⟩
    change 1<((RealLine.hits 9 p w y).erase (2*j+1)).card at hy
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hy
    have even (a : ℕ) (h : a∈(RealLine.hits 9 p w y).erase (2*j+1)) : a%2=0 := by
      obtain ⟨hne,hh⟩ := Finset.mem_erase.mp h
      obtain ⟨hn,hw⟩ := RealLine.mem_hits.mp hh
      by_contra odd
      have eq : 2*(a/2)+1=a := by omega
      have same := absent (a/2) (by omega) (by rw [eq]; exact hw)
      omega
    have ea := even a ha
    have eb := even b hb
    obtain ⟨an,aw⟩ := RealLine.mem_hits.mp (Finset.mem_of_mem_erase ha)
    obtain ⟨bn,bw⟩ := RealLine.mem_hits.mp (Finset.mem_of_mem_erase hb)
    have order (a b : ℕ) (an : a<9) (bn : b<9) (ea : a%2=0) (eb : b%2=0)
        (ab : a<b) (aw : y∈W a) (bw : y∈W b) : y∈V := by
      have l := absent (a/2) (by omega) (window_between hs aw bw (by omega) (by omega))
      have r := absent (b/2-1) (by omega) (window_between hs aw bw (by omega) (by omega))
      have e : a=2*j := by omega
      have f : b=2*j+2 := by omega
      subst a
      subst b
      exact ⟨bw.1,aw.2⟩
    rcases lt_or_gt_of_ne hab with ab|ba
    · exact order a b an bn ea eb ab aw bw
    · exact order b a bn an eb ea ba bw aw
  have Ufin : volume U≠⊤ := (measure_biUnion_lt_top J.finite_toSet fun _ _ => measure_Ico_lt_top).ne
  have vfin : volume V≠⊤ := measure_Ico_lt_top.ne
  have contain := measureReal_mono (μ:=volume) sub (measure_union_lt_top Ufin.lt_top vfin.lt_top).ne
  have uni := measureReal_union_le (μ:=volume) U V
  have bound := measureReal_biUnion_finset_le (μ:=volume) J (fun l => W (2*l+1))
  have len (i : ℕ) : volume.real (W i)=w := by
    dsimp [W]; rw [Real.volume_real_Ico_of_le (by linarith)]; ring
  change volume.real U ≤ _ at bound
  simp only [len,Finset.sum_const,nsmul_eq_mul] at bound
  have jc : J.card=3 := by simp [J,Finset.card_erase_of_mem (Finset.mem_range.mpr hj)]
  rw [jc] at bound
  norm_num only [Nat.cast_ofNat] at bound
  have vl : volume.real V=max (w-(p (2*j+2)-p (2*j))) 0 := by
    rw [Real.volume_real_Ico]
    congr 1; ring
  rw [vl] at uni
  linarith

theorem span_upper {p : ℕ → ℝ} (hs : Monotone p) {w r L : ℝ} (hw : 0≤w)
    (he : p 8+w-p 0=L) (hg : ∀i<9,r≤volume.real (RealLine.survives 9 p w i)) :
    r≤3*w+max (w-(L-w)/4) 0 := by
  have big : ∃j:ℕ,j<4 ∧ (L-w)/4≤p (2*j+2)-p (2*j) := by
    by_contra! h
    have a := h 0 (by decide)
    have b := h 1 (by decide)
    have c := h 2 (by decide)
    have d := h 3 (by decide)
    norm_num at a b c d
    linarith
  obtain ⟨j,hj,hbig⟩ := big
  exact ((hg (2*j+1) (by omega)).trans (alternating_upper hs hw hj)).trans
    (by gcongr)

private def good (first last : ℕ → ℕ) (i k : ℕ) : Prop :=
  2 ≤ (((Finset.range 9).filter fun j => first j≤k ∧ k<last j).erase i).card
private instance (first last : ℕ → ℕ) (i k : ℕ) : Decidable (good first last i k) := by
  unfold good; infer_instance

/-- A monotone endpoint table certifies a lower bound by adding the disjoint
half-open cells whose surviving label count is at least two. -/
private theorem table_lower (edge : ℕ → ℝ) (first last : ℕ → ℕ) (K : ℕ) (w : ℝ)
    (mono : Monotone edge) (ends : ∀j<9,edge (first j)+w=edge (last j))
    (bound : ∀j<9,last j≤K) (i : ℕ) :
    (∑k∈Finset.range K, if good first last i k then edge (k+1)-edge k else 0) ≤
      volume.real (RealLine.survives 9 (fun j => edge (first j)) w i) := by
  classical
  let C (k:ℕ) := Ico (edge k) (edge (k+1))
  let J := (Finset.range K).filter (good first last i)
  let U := ⋃ k∈J, C k
  let S := RealLine.survives 9 (fun j => edge (first j)) w i
  have sup : S ⊆ Ico (edge 0) (edge K) := by
    intro y hy
    change 2≤((RealLine.hits 9 (fun j => edge (first j)) w y).erase i).card at hy
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) hy)
    obtain ⟨hn,hl,hr⟩ := RealLine.mem_hits.mp (Finset.mem_of_mem_erase hj)
    rw [ends j hn] at hr
    exact ⟨(mono (Nat.zero_le _)).trans hl,hr.trans_le (mono (bound j hn))⟩
  have dis : Set.PairwiseDisjoint (↑J) C := by
    intro k _ l _ ne
    rw [Function.onFun,Set.disjoint_left]
    rintro y hy hz
    rcases lt_or_gt_of_ne ne with h|h
    · exact (hy.2.trans_le (mono (show k+1≤l by omega))).not_ge hz.1
    · exact (hz.2.trans_le (mono (show l+1≤k by omega))).not_ge hy.1
  have sub : U ⊆ S := by
    intro y hy
    obtain ⟨k,h⟩ := mem_iUnion.mp hy
    obtain ⟨hj,hc⟩ := mem_iUnion.mp h
    have tick := (Finset.mem_filter.mp hj).2
    have active : (Finset.range 9).filter (fun j => first j≤k ∧ k<last j) ⊆
        RealLine.hits 9 (fun j => edge (first j)) w y := by
      intro j hj
      obtain ⟨hn,lo,hi⟩ := Finset.mem_filter.mp hj
      have hn := Finset.mem_range.mp hn
      apply RealLine.mem_hits.mpr
      rw [ends j hn]
      exact ⟨hn,(mono lo).trans hc.1,hc.2.trans_le (mono (by omega))⟩
    exact tick.trans (Finset.card_le_card (Finset.erase_subset_erase i active))
  have lower := measureReal_mono (μ:=volume) sub (measure_ne_top_of_subset sup measure_Ico_lt_top.ne)
  change volume.real (⋃ k∈J, C k) ≤ _ at lower
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ico)
    (fun _ _ => measure_Ico_lt_top.ne)] at lower
  have len (k:ℕ) : volume.real (C k)=edge (k+1)-edge k :=
    Real.volume_real_Ico_of_le (mono (Nat.le_succ _))
  simpa only [len,J,Finset.sum_filter] using lower

private def downEdge (w t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (3*w+t)/4
  | 2 => w
  | 3 => (3*w+t)/2
  | 4 => (7*w+t)/4
  | 5 => 2*w
  | 6 => (9*w+3*t)/4
  | 7 => (5*w+t)/2
  | 8 => 3*w
  | 9 => 3*w+t
  | 10 => (13*w+3*t)/4
  | 11 => 4*w
  | _ => 4*w+t

private def downFirst : ℕ → ℕ
  | 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 5 | 6 => 6 | 7 => 8 | _ => 9
private def downLast : ℕ → ℕ
  | 0 | 1 => 2 | 2 => 4 | 3 => 5 | 4 => 7 | 5 => 8 | 6 => 10 | 7 => 11 | _ => 12

/-- Interleave four starts jw with the five starts j(3w+t)/4. -/
def descending (w t : ℝ) (i:ℕ) := downEdge w t (downFirst i)

private theorem down_mono {w t : ℝ} (ht : 0≤t) (hw : t≤w) : Monotone (downEdge w t) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k<12
  · interval_cases k <;> simp only [downEdge] <;> linarith
  · obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 12≤k by omega)
    rw [hl,Nat.add_comm 12]; exact le_rfl

private theorem Dfirst : Monotone downFirst := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i<8
  · interval_cases i <;> decide
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 8 ≤ i by omega)
    rw [hz,Nat.add_comm 8]; exact le_rfl

set_option maxRecDepth 8000 in
theorem descending_lower {w t : ℝ} (ht : 0≤t) (hw : t≤w) (i : ℕ) (hi : i<9) :
    (13*w-t)/4 ≤ volume.real (RealLine.survives 9 (descending w t) w i) := by
  have lower := table_lower (downEdge w t) downFirst downLast 12 w (down_mono ht hw)
    (by intro j hj; interval_cases j <;> simp only [downFirst,downLast,downEdge] <;> ring)
    (by intro j hj; interval_cases j <;> decide) i
  apply le_trans _ lower
  interval_cases i <;> simp (config := {decide := true}) only
    [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,downEdge,ite_true,ite_false] <;> linarith

private def flatEdge (w L : ℝ) : ℕ → ℝ
  | 0 => 0 | 1 => w | 2 => 2*w | 3 => L-w | _ => L
private def flatFirst (j : ℕ) : ℕ := if j<3 then 0 else if j<6 then 1 else 3
private def flatLast (j : ℕ) : ℕ := if j<3 then 1 else if j<6 then 2 else 4

/-- The plateau witness consists of three separated triples. -/
def plateau (w L : ℝ) (j : ℕ) := flatEdge w L (flatFirst j)

private theorem flat_mono {w L : ℝ} (hw : 0≤w) (hL : 3*w≤L) : Monotone (flatEdge w L) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k<4
  · interval_cases k <;> simp only [flatEdge] <;> linarith
  · obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 4≤k by omega)
    rw [hl,Nat.add_comm 4]; exact le_rfl

private theorem Ffirst : Monotone flatFirst := by
  intro a b hab
  simp only [flatFirst]
  split_ifs <;> omega

set_option maxRecDepth 8000 in
theorem plateau_lower {w L : ℝ} (hw : 0≤w) (hL : 3*w≤L) (i : ℕ) (hi : i<9) :
    3*w ≤ volume.real (RealLine.survives 9 (plateau w L) w i) := by
  have lower := table_lower (flatEdge w L) flatFirst flatLast 4 w (flat_mono hw hL)
    (by intro j hj; interval_cases j <;> norm_num [flatFirst,flatLast,flatEdge] <;> ring)
    (by intro j hj; interval_cases j <;> decide) i
  apply le_trans _ lower
  interval_cases i <;> simp (config := {decide := true}) only
    [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,flatEdge,ite_true,ite_false] <;> linarith

/-- Exact span is imposed on the actual first and last active labels. -/
def scores (w L : ℝ) : Set ℝ :=
  {r | ∃p : ℕ → ℝ, Monotone p ∧ p 8+w-p 0=L ∧
      ∀i<9,r ≤ volume.real (RealLine.survives 9 p w i)}

theorem descending_max {w L : ℝ} (hw : 0≤w) (lo : 4*w≤L) (hi : L≤5*w) :
    IsGreatest (scores w L) ((17*w-L)/4) := by
  let t := L-4*w
  have ht : 0≤t := by dsimp [t];linarith
  have htw : t≤w := by dsimp [t];linarith
  constructor
  · refine ⟨descending w t,(down_mono ht htw).comp Dfirst,?_,?_⟩
    · change 3*w+(L-4*w)+w-0=L
      ring
    · intro i h
      have l := descending_lower ht htw i h
      dsimp [t] at l ⊢;linarith
  · rintro r ⟨p,mono,eq,all⟩
    have h := span_upper mono hw eq all
    rw [max_eq_left (by linarith)] at h
    linarith

theorem plateau_max {w L : ℝ} (hw : 0≤w) (lo : 5*w≤L) :
    IsGreatest (scores w L) (3*w) := by
  have hL : 3*w≤L := by linarith
  constructor
  · refine ⟨plateau w L,(flat_mono hw hL).comp Ffirst,?_,?_⟩
    · norm_num [plateau,flatFirst,flatEdge]
    · exact plateau_lower hw hL
  · rintro r ⟨p,mono,eq,all⟩
    have h := span_upper mono hw eq all
    rw [max_eq_right (by linarith),add_zero] at h
    exact h

#print axioms descending_max
#print axioms plateau_max
end
end DoubleHits.NineExactSpan

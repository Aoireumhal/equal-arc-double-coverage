import RealCircle
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The nine labelled windows on a line of length 3w+t. After the deletion of
any one of the nine windows, their double coverage is computed by eleven
consecutive half-open cells. Repeated endpoints give cells of measure zero. -/
namespace DoubleHits.NineGap
open Set MeasureTheory
noncomputable section

private def edge (w t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 3*t/4
  | 2 => w
  | 3 => w+t/2
  | 4 => w+3*t/4
  | 5 => w+t
  | 6 => 2*w
  | 7 => 2*w+t/4
  | 8 => 2*w+t/2
  | 9 => 2*w+t
  | 10 => 3*w+t/4
  | _ => 3*w+t

private def first : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 5
  | 6 => 7
  | _ => 9

private def last : ℕ → ℕ
  | 0 | 1 => 2
  | 2 => 4
  | 3 => 6
  | 4 => 8
  | 5 => 9
  | 6 => 10
  | _ => 11

/-- The nine starts are (0,0,3t/4,w,w+t/2,w+t,2w+t/4,2w+t,2w+t). -/
def start (w t : ℝ) (i : ℕ) := edge w t (first i)

private theorem mono_edge {w t : ℝ} (ht : 0≤t) (hw : t≤w) : Monotone (edge w t) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k<11
  · interval_cases k <;> simp only [edge] <;> linarith
  · have hl : 11≤k := by omega
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hl
    rw [hu,Nat.add_comm 11]; exact le_rfl

private theorem end_edge (w t : ℝ) {j : ℕ} (hj : j<9) :
    start w t j + w = edge w t (last j) := by
  interval_cases j <;> simp only [start,first,last,edge] <;> ring

private def labels (k : ℕ) :=
  (Finset.range 9).filter (fun j => first j ≤ k ∧ k < last j)

private theorem hits_on_cell {w t y : ℝ} (ht : 0≤t) (hw : t≤w) (k : ℕ)
    (hy : y∈Ico (edge w t k) (edge w t (k+1))) :
    RealLine.hits 9 (start w t) w y = labels k := by
  ext j
  simp only [RealLine.mem_hits,labels,Finset.mem_filter,Finset.mem_range]
  apply and_congr_right
  intro hj
  rw [end_edge w t hj]
  have mono := mono_edge ht hw
  change edge w t (first j) ≤ y ∧ y < edge w t (last j) ↔ first j≤k ∧ k<last j
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · by_contra! H
      exact (lt_of_lt_of_le hy.2 (mono (show k+1 ≤ first j by omega))).not_ge hl
    · by_contra! H
      exact hr.not_ge ((mono H).trans hy.1)
  · rintro ⟨hl,hr⟩
    exact ⟨(mono hl).trans hy.1,hy.2.trans_le (mono hr)⟩

private def slice (s : Set ℝ) (l r : ℝ) := volume.real (Ico l r ∩ s)

private theorem split_slice (s : Set ℝ) {l c r : ℝ} (h : l≤c) (g : c≤r) :
    slice s l r = slice s l c + slice s c r := by
  have L : (Ico l r ∩ s) ∩ Iio c = Ico l c ∩ s := by
    ext z; simp only [mem_inter_iff,mem_Ico,mem_Iio]; grind
  have R : (Ico l r ∩ s) \ Iio c = Ico c r ∩ s := by
    ext z; simp only [mem_inter_iff,mem_sdiff,mem_Ico,mem_Iio]; grind
  unfold slice
  rw [← L,← R,measureReal_inter_add_sdiff measurableSet_Iio
    (measure_ne_top_of_subset inter_subset_left measure_Ico_lt_top.ne)]

private def gain (w t : ℝ) (i k : ℕ) :=
  if 2 ≤ ((labels k).erase i).card then edge w t (k+1)-edge w t k else 0

private theorem partial_sum {w t : ℝ} (ht : 0≤t) (hw : t≤w) (i m : ℕ) :
    slice (RealLine.survives 9 (start w t) w i) (edge w t 0) (edge w t m) =
    ∑ k ∈ Finset.range m, gain w t i k := by
  induction m with
  | zero => simp [slice]
  | succ m ih =>
    have mono := mono_edge ht hw
    rw [Finset.sum_range_succ,split_slice _ (mono (Nat.zero_le m)) (mono (Nat.le_succ m)),ih]
    congr 1
    unfold slice gain
    let core := Ico (edge w t m) (edge w t (m+1))
    have loc (y : ℝ) (hy : y∈core) :
        y∈RealLine.survives 9 (start w t) w i ↔ 2 ≤ ((labels m).erase i).card := by
      change 2 ≤ ((RealLine.hits 9 (start w t) w y).erase i).card ↔ _
      rw [hits_on_cell ht hw m hy]
    split_ifs with h
    · rw [inter_eq_left.mpr (fun y hy => (loc y hy).mpr h),
        Real.volume_real_Ico_of_le (mono (Nat.le_succ m))]
    · have dis : Disjoint core (RealLine.survives 9 (start w t) w i) :=
        Set.disjoint_left.mpr (fun _ hy hS => h ((loc _ hy).mp hS))
      rw [Set.disjoint_iff_inter_eq_empty.mp dis,measureReal_empty]

theorem start_bounds {w t : ℝ} (ht : 0≤t) (hw : t≤w) {j : ℕ} (hj : j<9) :
    0 ≤ start w t j ∧ start w t j+w ≤ 3*w+t := by
  interval_cases j <;> simp only [start,edge,first] <;> constructor <;> linarith

set_option maxRecDepth 8000 in
/-- Exact double coverage for every deletion of the two-parameter family. -/
theorem line_each {w t : ℝ} (ht : 0≤t) (htw : t≤w) (i : ℕ) (hi : i<9) :
    volume.real (RealLine.survives 9 (start w t) w i) =
      3*w+t - (if i=2 ∨ i=4 ∨ i=6 then t/2 else 3*t/4) := by
  have supp : RealLine.survives 9 (start w t) w i ⊆ Ico (edge w t 0) (edge w t 11) := by
    intro y hy
    change 2 ≤ ((RealLine.hits 9 (start w t) w y).erase i).card at hy
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) hy)
    obtain ⟨hj,hl,hr⟩ := RealLine.mem_hits.mp (Finset.mem_erase.mp hj).2
    have h := start_bounds ht htw hj
    exact ⟨h.1.trans hl,hr.trans_le h.2⟩
  have eq := partial_sum ht htw i 11
  rw [slice,inter_eq_right.mpr supp] at eq
  rw [eq]
  interval_cases i <;> simp (config := {decide := true}) only
    [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,gain,edge,ite_true,ite_false] <;> ring

/-- If the family fits in the phase chart, the circle has the same scores. -/
theorem circle_each {w t : ℝ} (ht : 0≤t) (htw : t≤w) (hf : 3*w+t≤1)
    (i : ℕ) (hi : i<9) :
    volume.real (RealCircle.survives 9 (start w t) w i) =
      3*w+t - (if i=2 ∨ i=4 ∨ i=6 then t/2 else 3*t/4) := by
  have ha (j : ℕ) (hj : j<9) : start w t j ∈ RealCircle.chart := by
    obtain ⟨A,B⟩ := start_bounds ht htw hj
    rcases (ht.trans htw).eq_or_lt with h|h
    · have he : t=0 := by linarith
      subst t; subst w
      interval_cases j <;> norm_num [start,edge,first,RealCircle.chart]
    · exact ⟨A,by linarith⟩
  rw [RealCircle.survives_of_no_wrap ha (fun j hj => (start_bounds ht htw hj).2.trans hf)]
  exact line_each ht htw i hi

/-- The entire final segment, of length 1-3w-t, is uncovered. -/
theorem empty_tail {w t y : ℝ} (ht : 0≤t) (htw : t≤w) (hy : 3*w+t≤y) (_hy1 : y<1) :
    RealCircle.hits 9 (start w t) w y = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hj,H⟩ := RealCircle.mem_hits.mp hj
  obtain ⟨A,B⟩ := start_bounds ht htw hj
  have le : start w t j≤y := by linarith
  rw [RealCircle.rotate,ite_eq_right (not_lt.mpr le)] at H
  linarith

end
end DoubleHits.NineGap

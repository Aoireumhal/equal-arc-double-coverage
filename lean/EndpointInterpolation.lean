import RealLineModel
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Inside a common ordering of all starts and ends, the length of each
deletion scenario varies affinely with the endpoint coordinates. Weak
inequalities allow repeated starts and zero-length cells in either template. -/
namespace DoubleHits.RealLine
open Set MeasureTheory
noncomputable section

/-- Coordinatewise straight-line interpolation. -/
def blend (z : ℝ) (a b : ℕ → ℝ) (j : ℕ) := (1-z)*a j+z*b j

/-- Labels in a cell, determined entirely by their first and last ranks. -/
private def cellLabels (n : ℕ) (lo hi : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j => lo j≤k ∧ k<hi j)

private def keep (n : ℕ) (lo hi : ℕ → ℕ) (i k : ℕ) : Prop :=
  2 ≤ ((cellLabels n lo hi k).erase i).card

private instance (n : ℕ) (lo hi : ℕ → ℕ) (i k : ℕ) : Decidable (keep n lo hi i k) :=
  inferInstanceAs (Decidable (2 ≤ ((cellLabels n lo hi k).erase i).card))

private def piece (n : ℕ) (lo hi : ℕ → ℕ) (i : ℕ) (c : ℕ → ℝ) (k : ℕ) :=
  if keep n lo hi i k then c (k+1)-c k else 0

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

private theorem sum_cells {n N : ℕ} {c a : ℕ → ℝ} {lo hi : ℕ → ℕ} {w : ℝ}
    (hc : Monotone c) (hlo : ∀j<n, a j=c (lo j)) (hhi : ∀j<n, a j+w=c (hi j))
    (bound : ∀j<n, hi j≤N) (i : ℕ) :
    volume.real (survives n a w i) = ∑ k ∈ Finset.range N, piece n lo hi i c k := by
  have hits_eq {k : ℕ} {y : ℝ} (hy : y∈Ico (c k) (c (k+1))) :
      hits n a w y = cellLabels n lo hi k := by
    ext j
    simp only [mem_hits,cellLabels,Finset.mem_filter,Finset.mem_range]
    apply and_congr_right
    intro hj
    rw [hhi j hj,hlo j hj]
    constructor
    · rintro ⟨hl,hr⟩
      constructor
      · by_contra! H
        exact (hy.2.trans_le (hc (show k+1 ≤ lo j by omega))).not_ge hl
      · by_contra! H
        exact hr.not_ge ((hc H).trans hy.1)
    · rintro ⟨hl,hr⟩
      exact ⟨(hc hl).trans hy.1,hy.2.trans_le (hc hr)⟩
  have partial_sum (m : ℕ) : slice (survives n a w i) (c 0) (c m) =
      ∑ k ∈ Finset.range m, piece n lo hi i c k := by
    induction m with
    | zero => simp [slice]
    | succ m ih =>
      rw [Finset.sum_range_succ,split_slice _ (hc (Nat.zero_le m)) (hc (Nat.le_succ m)),ih]
      congr 1
      unfold slice piece
      let cell := Ico (c m) (c (m+1))
      have loc (y : ℝ) (hy : y∈cell) : y∈survives n a w i ↔ keep n lo hi i m := by
        change 2 ≤ ((hits n a w y).erase i).card ↔ _
        rw [hits_eq hy]; rfl
      split_ifs with h
      · rw [inter_eq_left.mpr (fun y hy => (loc y hy).mpr h),
          Real.volume_real_Ico_of_le (hc (Nat.le_succ m))]
      · have dis : Disjoint cell (survives n a w i) :=
          Set.disjoint_left.mpr (fun y hy hS => h ((loc y hy).mp hS))
        rw [Set.disjoint_iff_inter_eq_empty.mp dis,measureReal_empty]
  have supp : survives n a w i ⊆ Ico (c 0) (c N) := by
    intro y hy
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) hy)
    obtain ⟨h,hl,hr⟩ := mem_hits.mp (Finset.mem_erase.mp hj).2
    rw [hlo j h] at hl
    rw [hhi j h] at hr
    exact ⟨(hc (Nat.zero_le (lo j))).trans hl,hr.trans_le (hc (bound j h))⟩
  have H := partial_sum N
  rwa [slice,inter_eq_right.mpr supp] at H

private theorem affine_with_ranks {n N : ℕ} {a b c d : ℕ → ℝ} {lo hi : ℕ → ℕ}
    {w z : ℝ} (hc : Monotone c) (hd : Monotone d)
    (al : ∀j<n, a j=c (lo j)) (ar : ∀j<n, a j+w=c (hi j))
    (bl : ∀j<n, b j=d (lo j)) (br : ∀j<n, b j+w=d (hi j))
    (bound : ∀j<n, hi j≤N) (hz : 0≤z) (hz1 : z≤1) (i : ℕ) :
    volume.real (survives n (blend z a b) w i) =
      (1-z)*volume.real (survives n a w i)+z*volume.real (survives n b w i) := by
  have M : Monotone (blend z c d) := fun j k h =>
    add_le_add (mul_le_mul_of_nonneg_left (hc h) (sub_nonneg.mpr hz1))
      (mul_le_mul_of_nonneg_left (hd h) hz)
  have L (j : ℕ) (hj : j<n) : blend z a b j = blend z c d (lo j) := by
    simp [blend,al j hj,bl j hj]
  have H (j : ℕ) (hj : j<n) : blend z a b j+w = blend z c d (hi j) := by
    simp only [blend,← ar j hj,← br j hj]; ring
  rw [sum_cells M L H bound,sum_cells hc al ar bound,sum_cells hd bl br bound]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold piece blend
  split_ifs <;> ring

/-- The complete list of starts and ends, in label order before sorting. -/
def endpoint (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (i : ℕ) : ℝ :=
  if i<n then a i else a (i-n)+w

/-- A common weak order for two finite lists allows ties to split in one list. -/
def CommonEndpointOrder (n : ℕ) (a b : ℕ → ℝ) (w : ℝ) : Prop :=
  ∀ i j : Fin (n+n),
    (endpoint n a w i ≤ endpoint n a w j ∧ endpoint n b w i ≤ endpoint n b w j) ∨
    (endpoint n a w j ≤ endpoint n a w i ∧ endpoint n b w j ≤ endpoint n b w i)

/-- A common weak order of labelled endpoints makes the actual surviving
double coverage affine for every fixed deletion. No depth-band or distinctness
assumption is needed. The sorting permutation is constructed within the proof. -/
theorem volume_survives_blend_common {n : ℕ} (hn : 0<n) {a b : ℕ → ℝ} {w z : ℝ}
    (hc : CommonEndpointOrder n a b w) (hz : 0≤z) (hz1 : z≤1) (i : ℕ) :
    volume.real (survives n (blend z a b) w i) =
      (1-z)*volume.real (survives n a w i)+z*volume.real (survives n b w i) := by
  let N := n+n-1
  let f := fun j : Fin (n+n) => endpoint n a w j + endpoint n b w j
  let σ := Tuple.sort f
  let idx := fun k : ℕ => (⟨min k N,by dsimp [N]; omega⟩ : Fin (n+n))
  let c := fun k : ℕ => endpoint n a w (σ (idx k))
  let d := fun k : ℕ => endpoint n b w (σ (idx k))
  have orient {k l : ℕ} (h : k≤l) : c k ≤ c l ∧ d k ≤ d l := by
    have ix : idx k ≤ idx l := min_le_min_right N h
    have tot := Tuple.monotone_sort f ix
    change c k + d k ≤ c l + d l at tot
    rcases hc (σ (idx k)) (σ (idx l)) with good|back
    · exact good
    · change c l≤c k ∧ d l≤d k at back
      exact ⟨by linarith [back.1,back.2],by linarith [back.1,back.2]⟩
  let rank := fun j : ℕ => (σ.symm (idx j)).val
  have pos (j : ℕ) : rank j ≤ N := by
    have h := (σ.symm (idx j)).isLt
    change (σ.symm (idx j)).val ≤ n+n-1
    omega
  have cancel (j : ℕ) : σ (idx (rank j)) = idx j := by
    have step : idx (rank j)=σ.symm (idx j) :=
      Fin.ext (min_eq_left (pos j))
    rw [step,Equiv.apply_symm_apply]
  have at_c (j : ℕ) (hj : j<n+n) : c (rank j)=endpoint n a w j := by
    dsimp only [c]; rw [cancel]
    change endpoint n a w (min j N)=_
    rw [min_eq_left (by dsimp [N]; omega)]
  have at_d (j : ℕ) (hj : j<n+n) : d (rank j)=endpoint n b w j := by
    dsimp only [d]; rw [cancel]
    change endpoint n b w (min j N)=_
    rw [min_eq_left (by dsimp [N]; omega)]
  apply affine_with_ranks (n:=n) (N:=N) (c:=c) (d:=d) (lo:=rank) (hi:=fun j => rank (j+n))
    (fun _ _ h => (orient h).1) (fun _ _ h => (orient h).2)
  · intro j hj; rw [at_c j (by omega)]; simp [endpoint,hj]
  · intro j hj; rw [at_c (j+n) (by omega)]; simp [endpoint]
  · intro j hj; rw [at_d j (by omega)]; simp [endpoint,hj]
  · intro j hj; rw [at_d (j+n) (by omega)]; simp [endpoint]
  · exact fun j _ => pos (j+n)
  · exact hz
  · exact hz1

/-- In the common order for double and triple coverage, a start with label
j precedes the end with label i precisely on the side j≤i+2, up to ties. -/
def StepOrder (n : ℕ) (a : ℕ → ℝ) (w : ℝ) : Prop :=
  (∀ i j : ℕ, i ≤ j → j < n → a i ≤ a j) ∧
  (∀ i j : ℕ, i < n → j < n → j ≤ i + 2 → a j ≤ a i + w) ∧
  (∀ i j : ℕ, j < n → i + 3 ≤ j → a i + w ≤ a j)

/-- It suffices to check the ordinary two- and three-step spans.
For the last adjacent pair the two-step check starts one label earlier. -/
theorem stepOrder_of_spans {n : ℕ} (hn : 3≤n) {a : ℕ→ℝ} {w : ℝ}
    (ha : Monotone a) (_hw : 0≤w)
    (h2 : ∀ i, i+2<n → a (i+2)≤a i+w)
    (h3 : ∀ i, i+3<n → a i+w≤a (i+3)) : StepOrder n a w := by
  refine ⟨fun _ _ h _ => ha h, ?_, ?_⟩
  · intro i j hi hj hij
    let k := min i (n-3)
    have K : k+2<n := by dsimp [k]; omega
    have J : j≤k+2 := by dsimp [k]; omega
    exact (ha J).trans ((h2 k K).trans (add_le_add_left (ha (min_le_left i (n-3))) w))
  · intro i j hj hij
    exact (h3 i (by omega)).trans (ha hij)

private theorem compatible_steps {n : ℕ} {a b : ℕ → ℝ} {w : ℝ}
    (ha : StepOrder n a w) (hb : StepOrder n b w) : CommonEndpointOrder n a b w := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  simp only [endpoint]
  split_ifs with I J J
  · rcases le_total i j with h|h
    · exact Or.inl ⟨ha.1 _ _ h J,hb.1 _ _ h J⟩
    · exact Or.inr ⟨ha.1 _ _ h I,hb.1 _ _ h I⟩
  · by_cases h : i≤(j-n)+2
    · exact Or.inl ⟨ha.2.1 _ _ (by omega) I h,hb.2.1 _ _ (by omega) I h⟩
    · exact Or.inr ⟨ha.2.2 _ _ I (by omega),hb.2.2 _ _ I (by omega)⟩
  · by_cases h : j≤(i-n)+2
    · exact Or.inr ⟨ha.2.1 _ _ (by omega) J h,hb.2.1 _ _ (by omega) J h⟩
    · exact Or.inl ⟨ha.2.2 _ _ J (by omega),hb.2.2 _ _ J (by omega)⟩
  · rcases le_total (i-n) (j-n) with h|h
    · exact Or.inl ⟨add_le_add_left (ha.1 _ _ h (by omega)) _,add_le_add_left (hb.1 _ _ h (by omega)) _⟩
    · exact Or.inr ⟨add_le_add_left (ha.1 _ _ h (by omega)) _,add_le_add_left (hb.1 _ _ h (by omega)) _⟩

/-- The fixed-deletion affine law under the two- and three-step conditions. -/
theorem volume_survives_blend {n : ℕ} (hn : 0<n) {a b : ℕ→ℝ} {w z : ℝ}
    (ha : StepOrder n a w) (hb : StepOrder n b w) (hz : 0≤z) (hz1 : z≤1) (i : ℕ) :
    volume.real (survives n (blend z a b) w i) =
      (1-z)*volume.real (survives n a w i)+z*volume.real (survives n b w i) :=
  volume_survives_blend_common hn (compatible_steps ha hb) hz hz1 i

end
end DoubleHits.RealLine

import RealLineModel
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DoubleHits.RealLine

open Set MeasureTheory
noncomputable section

def rowB (m : ℕ) (w : ℝ) (j : ℕ) : ℝ := (j:ℝ)*(w-w/(m:ℝ))
def rowA (w : ℝ) (j : ℕ) : ℝ := (j:ℝ)*w

/-- On labels 0,...,2m the two rows alternate. After the last actual
label the function stays constant, so it is monotone on all naturals. -/
def twoRowsStart (m : ℕ) (w : ℝ) (i : ℕ) : ℝ :=
  let k := min i (2*m)
  if k%2=0 then rowB m w (k/2) else rowA w (k/2)

theorem twoRows_even {m j : ℕ} (w : ℝ) (hj : j≤m) :
    twoRowsStart m w (2*j) = rowB m w j := by
  simp [twoRowsStart,min_eq_left (by omega : 2*j≤2*m)]

theorem twoRows_odd {m j : ℕ} (w : ℝ) (hj : j<m) :
    twoRowsStart m w (2*j+1) = rowA w j := by
  have h : (2*j+1)/2=j := by omega
  simp [twoRowsStart,min_eq_left (by omega : 2*j+1 ≤ 2*m),h]

private theorem ordered_cell {m j : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w) (hj : j<m) :
    rowB m w j ≤ rowA w j ∧
    rowA w j ≤ rowB m w (j+1) ∧
    rowB m w (j+1) ≤ rowB m w j+w ∧
    rowA w j+w ≤ rowB m w (j+1)+w := by
  have hm' : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hq := (div_pos hw hm').le
  have castJ : (j:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show j+1≤m by omega)
  have prod := mul_le_mul_of_nonneg_right castJ hq
  have hmul : (m:ℝ)*(w/(m:ℝ))=w := by rw [mul_comm,div_mul_cancel₀ _ hm'.ne']
  have hnon := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hq
  simp only [rowB,rowA,Nat.cast_succ]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem twoRows_mono {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w) :
    Monotone (twoRowsStart m w) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i<2*m
  · let j := i/2
    have hj : j<m := by dsimp [j]; omega
    obtain ⟨h1,h2,_,_⟩ := ordered_cell hm hw hj
    rcases (show i=2*j ∨ i=2*j+1 by dsimp [j]; omega) with hi|hi
    · nth_rw 1 [hi]
      rw [show i+1=2*j+1 by omega,twoRows_even w hj.le,twoRows_odd w hj]
      exact h1
    · nth_rw 1 [hi]
      rw [show i+1=2*(j+1) by omega,twoRows_odd w hj,twoRows_even w (by omega)]
      exact h2
  · have h1 : 2*m ≤ i := by omega
    have h2 : 2*m ≤ i+1 := by omega
    simp [twoRowsStart,min_eq_right h1,min_eq_right h2]

theorem twoRows_end {m : ℕ} {w : ℝ} (hm : 2≤m) :
    twoRowsStart m w (2*m)+w = (m:ℝ)*w := by
  rw [twoRows_even w (by omega)]
  have hm' : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  have cancel : (m:ℝ)*(w/(m:ℝ))=w := by rw [mul_comm,div_mul_cancel₀ _ hm']
  unfold rowB
  linarith

theorem twoRows_window_subset {m i : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w) (hi : i<2*m+1) :
    Ico (twoRowsStart m w i) (twoRowsStart m w i+w) ⊆ Ico 0 ((m:ℝ)*w) := by
  have hmono := twoRows_mono hm hw
  have lo := hmono (show 0 ≤ i by omega)
  have hi' := hmono (show i≤2*m by omega)
  have hz : twoRowsStart m w 0=0 := by simp [twoRowsStart,rowB]
  have he := twoRows_end (w:=w) hm
  rw [hz] at lo
  intro y hy
  exact ⟨lo.trans hy.1,by have := hy.2; linarith⟩

private theorem in_cell {w y : ℝ} (k : ℕ) (hy : y ∈ Ico 0 ((k:ℝ)*w)) :
    ∃ j<k, y ∈ Ico (rowA w j) (rowA w j+w) := by
  induction k with
  | zero => simp at hy
  | succ k ih =>
    by_cases h : y<(k:ℝ)*w
    · obtain ⟨j,hj,cell⟩ := ih ⟨hy.1,h⟩
      exact ⟨j,by omega,cell⟩
    · refine ⟨k,by omega,le_of_not_gt h,?_⟩
      have top := hy.2
      simp only [Nat.cast_succ,rowA,add_mul,one_mul] at *
      exact top

theorem twoRows_double {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w) :
    Ico 0 ((m:ℝ)*w) ⊆ level (2*m+1) (twoRowsStart m w) w 2 := by
  intro y hy
  obtain ⟨j,hj,c⟩ := in_cell m hy
  obtain ⟨ca,cb,cc,cd⟩ := ordered_cell hm hw hj
  let h := hits (2*m+1) (twoRowsStart m w) w y
  have reg : 2*j+1∈h := mem_hits.mpr ⟨by omega,by simpa [twoRows_odd w hj] using c.1,
    by simpa [twoRows_odd w hj] using c.2⟩
  change 2≤h.card
  apply Finset.one_lt_card.mpr
  by_cases left : y < rowB m w j+w
  · refine ⟨2*j+1,reg,2*j,?_,by omega⟩
    apply mem_hits.mpr
    rw [twoRows_even w hj.le]
    exact ⟨by omega,ca.trans c.1,left⟩
  · refine ⟨2*j+1,reg,2*(j+1),?_,by omega⟩
    apply mem_hits.mpr
    rw [twoRows_even w (by omega : j+1≤m)]
    exact ⟨by omega,cc.trans (le_of_not_gt left),lt_of_lt_of_le c.2 cd⟩

private theorem fresh_triple {m j : ℕ} {w y : ℝ} (hm : 2≤m) (hw : 0<w) (hj : j<m)
    (hy : y∈Ico (rowB m w (j+1)) (rowB m w j+w)) :
    {2*j,2*j+1,2*(j+1)} ⊆ hits (2*m+1) (twoRowsStart m w) w y := by
  obtain ⟨ca,cb,cc,cd⟩ := ordered_cell hm hw hj
  obtain ⟨hl,hr⟩ := hy
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · apply mem_hits.mpr
    rw [twoRows_even w hj.le]
    exact ⟨by omega,by linarith,hr⟩
  · apply mem_hits.mpr
    rw [twoRows_odd w hj]
    exact ⟨by omega,by linarith,by linarith⟩
  · apply mem_hits.mpr
    rw [twoRows_even w (by omega : j+1≤m)]
    exact ⟨by omega,hl,by linarith⟩

theorem twoRows_survives_lower {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w) (i : ℕ)
    (hi : i<2*m+1) :
    (m:ℝ)*w-w+w/(m:ℝ) ≤ volume.real (survives (2*m+1) (twoRowsStart m w) w i) := by
  let p := twoRowsStart m w
  let U := Ico 0 ((m:ℝ)*w)
  let W := Ico (p i) (p i+w)
  let S := survives (2*m+1) p w i
  let j := min (i/2) (m-1)
  have hj : j<m := by dsimp [j]; omega
  have idx : i∈({2*j,2*j+1,2*(j+1)} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]; dsimp [j]; omega
  let K := Ico (rowB m w (j+1)) (rowB m w j+w)
  have hK : K ⊆ S ∩ W := by
    intro y hy
    have sub := fresh_triple hm hw hj hy
    have count := Finset.card_le_card sub
    have hsize : ({2*j,2*j+1,2*(j+1)} : Finset ℕ).card=3 := by simp [Nat.mul_add]
    rw [hsize] at count
    change 3 ≤ (hits (2*m+1) p w y).card at count
    have del := Finset.pred_card_le_card_erase (a:=i) (s:=hits (2*m+1) p w y)
    have visit := mem_hits.mp (sub idx)
    exact ⟨by change 2≤((hits (2*m+1) p w y).erase i).card; omega,visit.2⟩
  have hU : U ⊆ S ∪ W := by
    intro y hy
    by_cases h : i ∈ hits (2*m+1) p w y
    · exact Or.inr (mem_hits.mp h).2
    · left
      change 2≤((hits (2*m+1) p w y).erase i).card
      rw [Finset.erase_eq_of_notMem h]
      exact twoRows_double hm hw hy
  have hS : S ⊆ U := by
    intro y hy
    change 2≤((hits (2*m+1) p w y).erase i).card at hy
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<((hits (2*m+1) p w y).erase i).card)
    obtain ⟨hvN,hvL,hvR⟩ := mem_hits.mp (Finset.mem_of_mem_erase hv)
    exact twoRows_window_subset hm hw hvN ⟨hvL,hvR⟩
  have finU : volume U ≠ ⊤ := by dsimp [U]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have finW : volume W ≠ ⊤ := by dsimp [W]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have finS := measure_ne_top_of_subset hS finU
  have full := measureReal_mono (μ:=volume) hU (measure_union_lt_top finS.lt_top finW.lt_top).ne
  have retained := measureReal_mono (μ:=volume) hK (measure_ne_top_of_subset inter_subset_left finS)
  have identity := measureReal_union_add_inter (μ:=volume) (s:=S) (t:=W) measurableSet_Ico finS finW
  have volU : volume.real U = (m:ℝ)*w := by
    rw [Real.volume_real_Ico_of_le (mul_nonneg (Nat.cast_nonneg m) hw.le),sub_zero]
  have volW : volume.real W = w := by
    dsimp [W]; rw [Real.volume_real_Ico_of_le (by linarith)]; ring
  have volK : volume.real K = w/(m:ℝ) := by
    have sep := (ordered_cell hm hw hj).2.2.1
    rw [Real.volume_real_Ico_of_le sep]
    unfold rowB
    rw [Nat.cast_succ]; ring
  rw [volU] at full
  rw [volK] at retained
  rw [volW] at identity
  change (m:ℝ)*w-w+w/(m:ℝ) ≤ volume.real S
  linarith

#print axioms twoRows_survives_lower

end
end DoubleHits.RealLine

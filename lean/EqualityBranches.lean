import OrderedLayouts

namespace DoubleHits.RealCircle
open Set MeasureTheory
noncomputable section

theorem switch_bounds {m : ℕ} (hm : 2≤m) :
    1 < ((2*m+1:ℕ):ℝ)*switchWidth m ∧ ((2*m+1:ℕ):ℝ)*switchWidth m ≤ 2 := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0:ℝ) < 2*m+1 := by linarith
  have hd : (0:ℝ) < (m:ℝ)^2-1 := by nlinarith [sq_nonneg ((m:ℝ)-2)]
  unfold switchWidth
  push_cast
  constructor <;> field_simp <;> nlinarith [sq_nonneg ((m:ℝ)-2)]

theorem switch_comparison {m : ℕ} (hm : 2≤m) (w : ℝ) :
    (shortValue m w ≤ lineB (2*m+1) w ↔ switchWidth m ≤ w) ∧
    (shortValue m w < lineB (2*m+1) w ↔ switchWidth m < w) := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ)<m := by linarith
  have hn0 : (0:ℝ)<2*m+1 := by linarith
  have hp : (0:ℝ)<(2*m+1)*((m:ℝ)^2-1) := mul_pos hn0 (by nlinarith [sq_nonneg ((m:ℝ)-2)])
  unfold shortValue lineB switchWidth
  rw [div_le_iff₀ hp, div_lt_iff₀ hp]
  push_cast
  field_simp [hm0, hn0]
  constructor <;> constructor <;> intro h <;> nlinarith

theorem switch_equal {m : ℕ} (hm : 2≤m) :
    shortValue m (switchWidth m) = lineB (2*m+1) (switchWidth m) := by
  have h := switch_comparison hm (switchWidth m)
  exact le_antisymm (h.1.mpr le_rfl) (not_lt.mp (fun hh => (lt_irrefl _) (h.2.mp hh)))

theorem B_value {m : ℕ} (hm : 2≤m) {w : ℝ} (hu : switchWidth m ≤ w)
    (h2 : ((2*m+1:ℕ):ℝ)*w ≤ 2) : allWidthValue (2*m+1) w = lineB (2*m+1) w := by
  have h5 : 5≤2*m+1 := by omega
  have hn : (0:ℝ)<((2*m+1:ℕ):ℝ) := by exact_mod_cast (show 0<2*m+1 by omega)
  unfold allWidthValue
  simp only [show ¬2*m+1≤2 by omega, show ¬2*m+1=3 by omega, show ¬3≤((2*m+1:ℕ):ℝ)*w by linarith,
    show ¬2*m+1=4 by omega, show ¬(2*m+1)%2=0 by omega, show (2*m+1)/2=m by omega,
    ite_false]
  split_ifs with hh
  · have h := h2.antisymm hh
    unfold lineB lineC
    field_simp
    nlinarith [congrArg (fun t : ℝ => ((2*m+1:ℕ):ℝ)*t) h]
  · exact max_eq_right ((switch_comparison hm w).1.mpr hu)

theorem C_value {m : ℕ} (hm : 2≤m) {w : ℝ}
    (h2 : 2 ≤ ((2*m+1:ℕ):ℝ)*w) (h3 : ((2*m+1:ℕ):ℝ)*w < 3) :
    allWidthValue (2*m+1) w = lineC (2*m+1) w := by
  simp only [allWidthValue, show ¬2*m+1≤2 by omega, show ¬2*m+1=3 by omega, not_le.mpr h3,h2, ite_false, ite_true]

theorem saturated_value {m : ℕ} (hm : 2≤m) {w : ℝ} (h3 : 3 ≤ ((2*m+1:ℕ):ℝ)*w) :
    allWidthValue (2*m+1) w = 1 := by
  simp only [allWidthValue, show ¬2*m+1≤2 by omega, show ¬2*m+1=3 by omega, h3, ite_false, ite_true]

/-- The two classes at the switch really are different: the staggered rows
have two distinct labels at their first start, whereas uniform starts are injective. -/
theorem rows_uniform_disjoint {m : ℕ} (hm : 2≤m) (w : ℝ) (p : ℕ → ℝ)
    (hrow : SameLayout (2*m+1) p (RealLine.twoRowsStart m w)) :
    ¬ SameLayout (2*m+1) p (uniformStart (2*m+1)) := by
  obtain ⟨c,hc,e,he,hr⟩ := hrow
  rintro ⟨d,_,f,hf,hu⟩
  let n := 2*m+1
  have hn : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by dsimp [n]; omega)
  have h0 := hr 0 (by omega)
  have h1 := hr 1 (by omega)
  simp [RealLine.twoRowsStart, RealLine.rowA, RealLine.rowB,
    min_eq_left (by omega : 1≤2*m)] at h0 h1
  have same : phases p (e 0) = phases p (e 1) := by
    have u := (phases_mem p (e 0))
    have v := (phases_mem p (e 1))
    rcases u with ⟨u1,u2⟩
    rcases v with ⟨v1,v2⟩
    unfold rotate at h0 h1
    split_ifs at h0 h1 <;> linarith
  let j := f.symm (e 0)
  let k := f.symm (e 1)
  have fj : f j=e 0 := f.apply_symm_apply _
  have fk : f k=e 1 := f.apply_symm_apply _
  have hj := hu j ((hf j).mp (fj ▸ (he 0).mpr (by omega)))
  have hk := hu k ((hf k).mp (fk ▸ (he 1).mpr (by omega)))
  rw [fj,same] at hj
  rw [fk] at hk
  have eq : (j:ℝ)/(n:ℝ)=(k:ℝ)/(n:ℝ) := hj.symm.trans hk
  have jk : j=k := by exact_mod_cast (div_left_inj₀ hn.ne').mp eq
  have en := e.injective (fj.symm.trans ((congrArg f jk).trans fk))
  exact Nat.zero_ne_one en

end
end DoubleHits.RealCircle

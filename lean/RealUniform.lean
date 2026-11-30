import RealSpacing
import RealLoss
import Mathlib.Tactic.FieldSimp

/-! Exact individual-deletion lengths for the ordinary equispaced real-circle layout. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
open scoped BigOperators
noncomputable section

def uniformStart (n i : ℕ) : ℝ := (i : ℝ) / n

theorem uniformStart_mem {n i : ℕ} (hi : i<n) : uniformStart n i ∈ chart := by
  have h : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) h.le
  · apply (div_lt_iff₀ h).2
    simpa using (show (i:ℝ)<n by exact_mod_cast hi)

private theorem uniform_depth {n : ℕ} (hn : 0<n) {y w : ℝ} (hy : y ∈ chart)
    (hw : w≤1) (k : ℕ) (lo : (k:ℝ) ≤ n*w) (hi : (n:ℝ)*w ≤ k+1) :
    k ≤ (hits n (uniformStart n) w y).card ∧ (hits n (uniformStart n) w y).card ≤ k+1 := by
  let x (j : ℤ) : ℝ := (j:ℝ) / n
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hx : Monotone x := fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) hn'.le
  have hp (j : ℤ) : x (j+n) = x j+1 := by
    dsimp [x]; push_cast; field_simp
  have hc (j : ℕ) (hj : j<n) : x (j:ℤ) ∈ chart := by
    simpa [x,uniformStart] using uniformStart_mem hj
  have b (r : ℕ) : RealSpacing.block x w r y ↔ r+1 ≤ (hits n (uniformStart n) w y).card := by
    change RealSpacing.block x w r y ↔ r+1 ≤ (hits n (fun i => (i:ℝ)/n) w y).card
    simpa [x] using RealSpacing.block_iff_circle_card hn hx hp hc hy hw r
  constructor
  · cases k with
    | zero => omega
    | succ r =>
      apply (b r).mp
      apply RealSpacing.all_of_spacing hx hp _ y
      intro j
      dsimp [x]; push_cast
      rw [← sub_div,div_le_iff₀ hn']
      push_cast at lo
      linarith
  · by_contra! h
    have hh : (k+1)+1 ≤ (hits n (uniformStart n) w y).card := by omega
    obtain ⟨j,hj⟩ := (b (k+1)).mpr hh
    have hfirst := (hj 0 (by omega)).2
    have hlast := (hj (k+1) le_rfl).1
    simp [x] at hfirst hlast
    have u : ((j:ℝ)+(k+1):ℝ)/n < (j:ℝ)/n+w := lt_of_le_of_lt (by simpa [add_assoc] using hlast) hfirst
    have gap : ((k:ℝ)+1)/n < w := by linarith [add_div (j:ℝ) ((k:ℝ)+1) (n:ℝ)]
    have := (div_lt_iff₀ hn').mp gap
    linarith

/-- Rotating by i/n and adding i to every label identifies deletion i with
deletion zero, on the actual Lebesgue circle. -/
theorem uniform_deletion_equal {n i : ℕ} (hi : i<n) (w : ℝ) :
    volume.real (survives n (uniformStart n) w i) =
      volume.real (survives n (uniformStart n) w 0) := by
  let : NeZero n := ⟨by omega⟩
  let v : Fin n := ⟨i,hi⟩
  let σ : Equiv.Perm (Fin n) := Equiv.addRight v
  let e : Equiv.Perm ℕ := σ.extendDomain Fin.equivSubtype
  have hin (j : ℕ) (hj : j<n) : e j = ((⟨j,hj⟩ : Fin n)+v).val :=
    Equiv.Perm.extendDomain_apply_subtype σ Fin.equivSubtype hj
  have he (j : ℕ) : e j < n ↔ j<n := by
    by_cases hj : j<n
    · simp [hj,hin j hj]
    · have h := Equiv.Perm.extendDomain_apply_not_subtype σ Fin.equivSubtype hj
      simp [e,h]
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hb (j : ℕ) (hj : j<n) : uniformStart n j = rotate (uniformStart n i) (uniformStart n (e j)) := by
    rw [hin j hj,Fin.val_add_eq_ite]
    change _ = rotate _ (uniformStart n (if n ≤ j+i then j+i-n else j+i))
    split <;> rename_i h
    · have h₁ : (j+i-n:ℕ) < i := by omega
      have h₂ : uniformStart n (j+i-n) < uniformStart n i := by
        exact (div_lt_div_iff_of_pos_right hn').mpr (by exact_mod_cast h₁)
      rw [rotate,ite_eq_left h₂]
      unfold uniformStart
      rw [Nat.cast_sub h,Nat.cast_add]
      field_simp
      ring
    · have h₂ : ¬ uniformStart n (j+i) < uniformStart n i := by
        apply not_lt.mpr
        exact (div_le_div_iff_of_pos_right hn').mpr (by exact_mod_cast (show i≤j+i by omega))
      rw [rotate,ite_eq_right h₂]
      unfold uniformStart
      push_cast
      ring
  have hz : e 0 = i := by
    rw [hin 0 (by omega)]
    change ((0:Fin n)+v).val=i
    simp [v]
  have e' := volume_survives_rotate_relabel w (fun j hj => uniformStart_mem hj)
    (uniformStart_mem hi) e he hb 0
  rwa [hz] at e'


private theorem chart_length : volume.real chart=1 := by
  rw [chart,Real.volume_real_Ico_of_le (by norm_num)]; norm_num

/-- In a layout with either k or k+1 hits at every phase, the extra layer
accounts for all of the total arc length above the first k layers. -/
private theorem layer_length {n k : ℕ} {a : ℕ → ℝ} {w : ℝ}
    (ha : ∀i<n, a i ∈ chart) (hw0 : 0≤w) (hw1 : w≤1)
    (hd : ∀y∈chart, k ≤ (hits n a w y).card ∧ (hits n a w y).card ≤ k+1) :
    volume.real (phaseLevel n a w (k+1)) = n*w-k := by
  classical
  let A (i : ℕ) : Set ℝ := chart ∩ {y | i∈hits n a w y}
  let E := phaseLevel n a w (k+1)
  have ma (i : ℕ) : MeasurableSet (A i) := measurableSet_Ico.inter
    ((MeasurableSet.of_discrete : MeasurableSet {s : Finset ℕ | i∈s}).preimage (measurable_phaseHits n a w))
  have ca (i : ℕ) : volume (A i) ≠ ⊤ :=
    measure_ne_top_of_subset (show A i ⊆ chart from inter_subset_left) measure_Ico_lt_top.ne
  have ia (i : ℕ) : Integrable ((A i).indicator (1 : ℝ → ℝ)) volume :=
    (integrableOn_const (ca i)).integrable_indicator (ma i)
  have len (i : ℕ) (hi : i<n) : volume.real (A i) = w := by
    have e : A i = chart ∩ rotate (a i) ⁻¹' Ico 0 w := by
      ext y
      by_cases hy : y ∈ chart
      · simp [A,hy,hi,mem_Ico,(rotate_mem (ha i hi) hy).1]
      · simp [A,hy]
    have sub : Ico (0:ℝ) w ⊆ chart := Ico_subset_Ico le_rfl hw1
    change (volume (A i)).toReal = w
    rw [e,volume_preimage_rotate _ (ha i hi),inter_eq_right.mpr sub]
    change volume.real (Ico 0 w) = w
    rw [Real.volume_real_Ico_of_le hw0,sub_zero]
  have im : Integrable (chart.indicator (1 : ℝ → ℝ)) volume :=
    (integrableOn_const (measure_Ico_lt_top.ne : volume chart ≠ ⊤)).integrable_indicator measurableSet_Ico
  have ie : Integrable (E.indicator (1 : ℝ → ℝ)) volume :=
    (integrableOn_const (measure_ne_top_of_subset (show E ⊆ chart from inter_subset_left)
      measure_Ico_lt_top.ne)).integrable_indicator (measurable_phaseLevel ..)
  have identity (y : ℝ) : (∑ i ∈ Finset.range n, (A i).indicator (1 : ℝ → ℝ) y) =
      k * chart.indicator (1 : ℝ → ℝ) y + E.indicator (1 : ℝ → ℝ) y := by
    by_cases hy : y∈chart
    · have f : (Finset.range n).filter (fun i => i ∈ hits n a w y) = hits n a w y := by
        ext i; simp only [Finset.mem_filter,Finset.mem_range]
        exact and_iff_right_of_imp fun hi => (mem_hits.mp hi).1
      have low := (hd y hy).1
      have high := (hd y hy).2
      simp only [A,E,phaseLevel,Set.indicator_apply,Set.mem_inter_iff,Set.mem_ofPred_eq,
        hy,true_and,ite_true,Pi.one_apply,Finset.sum_boole,f,mul_one]
      split_ifs with h
      · exact_mod_cast (show (hits n a w y).card=k+1 by omega)
      · simp; exact_mod_cast (show (hits n a w y).card=k by omega)
    · have out : y∉E := fun h => hy h.1
      simp [A,hy,out]
  have z := congrArg (fun f : ℝ → ℝ => ∫ y, f y) (funext identity)
  change (∫ y, ∑ i ∈ Finset.range n, (A i).indicator (1 : ℝ → ℝ) y) =
    ∫ y, (k:ℝ)*chart.indicator (1 : ℝ → ℝ) y + E.indicator (1 : ℝ → ℝ) y at z
  rw [integral_finsetSum _ (fun i _ => ia i),integral_add (im.const_mul _) ie,integral_const_mul,
    integral_indicator_one (show MeasurableSet chart from measurableSet_Ico),
    integral_indicator_one (show MeasurableSet E from measurable_phaseLevel ..),chart_length,mul_one] at z
  simp_rw [integral_indicator_one (ma _)] at z
  rw [Finset.sum_congr rfl (fun i hi => len i (Finset.mem_range.mp hi)), Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at z
  linarith

private theorem weighted_deletion {n i : ℕ} (hi : i<n) (w : ℝ) :
    (n:ℝ)*volume.real (survives n (uniformStart n) w i) =
      (n:ℝ)*volume.real (phaseLevel n (uniformStart n) w 2) -
      2*(volume.real (phaseLevel n (uniformStart n) w 2)-volume.real (phaseLevel n (uniformStart n) w 3)) := by
  have sumL := sum_volume_loss n (uniformStart n) w
  have eql (j : ℕ) (hj : j∈Finset.range n) :
      volume.real (lossSet n (uniformStart n) w j) =
        volume.real (phaseLevel n (uniformStart n) w 2)-volume.real (survives n (uniformStart n) w i) := by
    have z := volume_survives_eq_sub_loss n (uniformStart n) w j
    rw [uniform_deletion_equal (Finset.mem_range.mp hj) w,← uniform_deletion_equal hi w] at z
    linarith
  rw [Finset.sum_congr rfl eql,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sumL
  linarith


private theorem valid_width {n : ℕ} {w : ℝ} (hn : 4≤n) (low : 0≤(n:ℝ)*w)
    (high : (n:ℝ)*w≤3) : 0≤w ∧ w≤1 := by
  have h : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h4 : (4:ℝ)≤n := by exact_mod_cast hn
  constructor
  · exact nonneg_of_mul_nonneg_right low h
  · apply (mul_le_mul_iff_right₀ h).mp
    linarith

theorem uniform_short {n i : ℕ} {w : ℝ} (hn : 4≤n)
    (lo : 1≤(n:ℝ)*w) (hi : (n:ℝ)*w≤2) (idx : i<n) :
    volume.real (survives n (uniformStart n) w i) = ((n:ℝ)-2)*(w-1/(n:ℝ)) := by
  have h : 0<n := by omega
  have h' : (0:ℝ)<n := by exact_mod_cast h
  obtain ⟨hw0,hw1⟩ := valid_width hn (by linarith : 0≤(n:ℝ)*w) (by linarith)
  have d (y : ℝ) (hy : y∈chart) := uniform_depth h hy hw1 1 (by simpa using lo) (by norm_num; exact hi)
  have len := layer_length (k:=1) (fun _ h => uniformStart_mem h) hw0 hw1 d
  have no : phaseLevel n (uniformStart n) w 3 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have lo' := hy.2
    change 3 ≤ (hits n (uniformStart n) w y).card at lo'
    have := (d y hy.1).2
    omega
  have v := weighted_deletion idx w
  rw [no,measureReal_empty,len] at v
  push_cast at v
  field_simp
  nlinarith

theorem uniform_middle {n i : ℕ} {w : ℝ} (hn : 4≤n)
    (lo : 2≤(n:ℝ)*w) (hi : (n:ℝ)*w≤3) (idx : i<n) :
    volume.real (survives n (uniformStart n) w i) = 1-6/(n:ℝ)+2*w := by
  have h : 0<n := by omega
  have h' : (0:ℝ)<n := by exact_mod_cast h
  obtain ⟨hw0,hw1⟩ := valid_width hn (by linarith : 0≤(n:ℝ)*w) hi
  have d (y : ℝ) (hy : y∈chart) := uniform_depth h hy hw1 2 (by simpa using lo) (by norm_num; exact hi)
  have len := layer_length (k:=2) (fun _ h => uniformStart_mem h) hw0 hw1 d
  have full : phaseLevel n (uniformStart n) w 2 = chart :=
    Set.Subset.antisymm inter_subset_left (fun y hy => ⟨hy,(d y hy).1⟩)
  have v := weighted_deletion idx w
  rw [full,chart_length,len] at v
  push_cast at v
  field_simp
  nlinarith

theorem uniform_full {n i : ℕ} {w : ℝ} (hn : 4≤n)
    (lo : 3≤(n:ℝ)*w) (hw : w≤1) (idx : i<n) :
    volume.real (survives n (uniformStart n) w i) = 1 := by
  have h : 0<n := lt_of_le_of_lt (Nat.zero_le i) idx
  have h' : (0:ℝ)<n := by exact_mod_cast h
  have h4 : (4:ℝ)≤n := by exact_mod_cast hn
  let w' : ℝ := 3/n
  have hnw : (n:ℝ)*w' = 3 := by dsimp [w']; field_simp
  have hle : w'≤w := by apply (mul_le_mul_iff_right₀ h').mp; rwa [hnw]
  have fit : w'≤1 := hle.trans hw
  have yes : survives n (uniformStart n) w i = chart := by
    apply Set.Subset.antisymm inter_subset_left
    intro y hy
    have d := (uniform_depth h hy fit 3 (by rw [hnw]; norm_num) (by rw [hnw]; norm_num)).1
    have sub : hits n (uniformStart n) w' y ⊆ hits n (uniformStart n) w y := by
      intro j hj
      obtain ⟨hj,hv⟩ := mem_hits.mp hj
      exact mem_hits.mpr ⟨hj,hv.trans_le hle⟩
    have big := d.trans (Finset.card_le_card sub)
    refine ⟨hy,?_⟩
    change 2 ≤ ((hits n (uniformStart n) w y).erase i).card
    by_cases hi : i∈hits n (uniformStart n) w y
    · rw [Finset.card_erase_of_mem hi]; omega
    · rw [Finset.erase_eq_of_notMem hi]; omega
  rw [yes,chart_length]

#print axioms uniform_short
#print axioms uniform_middle
#print axioms uniform_full

end
end DoubleHits.RealCircle

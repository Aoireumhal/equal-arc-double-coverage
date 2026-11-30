import EndpointInterpolation
import RealRows
import NineGapUpper

/-! Interpolating triple clusters and the two-row layout when 3 divides the odd label count. -/
namespace DoubleHits.RealLine
open Set MeasureTheory
noncomputable section

/-- Three successive labels at the same start in each of the first g cells. -/
def triadsStart (w : ℝ) (i : ℕ) : ℝ := ((i/3:ℕ):ℝ)*w

theorem triads_mono {w : ℝ} (hw : 0≤w) : Monotone (triadsStart w) := by
  intro i j hij
  apply mul_le_mul_of_nonneg_right _ hw
  exact_mod_cast (show i/3 ≤ j/3 by omega)

/-- Moving consecutive triples closer than the window width covers the entire
containing segment, even after deletion of any label. -/
theorem triads_step_survives {k : ℕ} {w d : ℝ} (hd : 0≤d) (hdw : d≤w) (i : ℕ) :
    survives (3*(k+1)) (triadsStart d) w i = Ico 0 ((k:ℝ)*d+w) := by
  ext y
  constructor
  · intro h
    change 2 ≤ ((hits (3*(k+1)) (triadsStart d) w y).erase i).card at h
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < ((hits (3*(k+1)) (triadsStart d) w y).erase i).card by omega)
    obtain ⟨hj,lo,hi⟩ := mem_hits.mp (Finset.mem_erase.mp hj).2
    have low : 0 ≤ (((j/3:ℕ):ℝ)*d) := by positivity
    have cast : ((j/3:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast (show j/3≤k by omega)
    change ((j/3:ℕ):ℝ)*d ≤ y at lo
    change y < ((j/3:ℕ):ℝ)*d+w at hi
    exact ⟨low.trans lo,hi.trans_le (by linarith [mul_le_mul_of_nonneg_right cast hd])⟩
  · intro hy
    have cell {k : ℕ} (hy : y ∈ Ico 0 ((k:ℝ)*d+w)) :
        ∃ j≤k, (j:ℝ)*d≤y ∧ y<(j:ℝ)*d+w := by
      induction k with
      | zero => exact ⟨0,by omega,by simpa using hy⟩
      | succ k ih =>
        by_cases h : y<(k:ℝ)*d+w
        · obtain ⟨j,hj,h⟩ := ih ⟨hy.1,h⟩
          exact ⟨j,by omega,h⟩
        · exact ⟨k+1,by omega,by push_cast; linarith [show (k:ℝ)*d+w ≤ y by linarith],hy.2⟩
    obtain ⟨j,hj,lo,hi⟩ := cell hy
    let H := hits (3*(k+1)) (triadsStart d) w y
    have sub : ({3*j,3*j+1,3*j+2} : Finset ℕ) ⊆ H := by
      intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      have e : t/3=j := by omega
      apply mem_hits.mpr
      simpa only [triadsStart,e] using And.intro (show t<3*(k+1) by omega) (And.intro lo hi)
    have h3 := Finset.card_le_card sub
    simp [Finset.card_insert_of_notMem] at h3
    change 2 ≤ (H.erase i).card
    have := Finset.pred_card_le_card_erase (s:=H) (a:=i)
    omega

theorem triads_survives {g : ℕ} {w : ℝ} (hw : 0≤w) (i : ℕ) :
    survives (3*g) (triadsStart w) w i = Ico 0 ((g:ℝ)*w) := by
  cases g with
  | zero => simp [survives,hits]
  | succ k => simpa [add_mul] using triads_step_survives (k:=k) hw le_rfl i

theorem triads_two_step {w : ℝ} (hw : 0 ≤ w) (i : ℕ) :
    triadsStart w (i+2) ≤ triadsStart w i+w := by
  have hN : (i+2)/3 ≤ i/3+1 := by omega
  have h : (((i+2)/3:ℕ):ℝ) ≤ ((i/3:ℕ):ℝ)+1 := by exact_mod_cast hN
  simpa [triadsStart,add_mul] using mul_le_mul_of_nonneg_right h hw

theorem triads_three_step (w : ℝ) (i : ℕ) : triadsStart w (i+3) = triadsStart w i + w := by
  simp [triadsStart,show (i+3)/3=i/3+1 by omega,add_mul]

theorem twoRows_two_step {m i : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w) (hi : i+2<2*m+1) :
    twoRowsStart m w (i+2) ≤ twoRowsStart m w i+w := by
  let j := i/2
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  rcases (show i=2*j ∨ i=2*j+1 by dsimp [j]; omega) with h|h
  · rw [show i+2=2*(j+1) by omega,h,twoRows_even _ (by omega),twoRows_even _ (by omega)]
    simp only [rowB,Nat.cast_succ,add_mul,one_mul]
    linarith [div_pos hw pos]
  · rw [show i+2=2*(j+1)+1 by omega,h,twoRows_odd _ (by omega),twoRows_odd _ (by omega)]
    simp [rowA,add_mul]

theorem twoRows_three_step {m i : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w) (hi : i+3<2*m+1) :
    twoRowsStart m w i+w ≤ twoRowsStart m w (i+3) := by
  let j := i/2
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have cancel : (m:ℝ)*(w/(m:ℝ))=w := by rw [mul_comm,div_mul_cancel₀ _ pos.ne']
  rcases (show i=2*j ∨ i=2*j+1 by dsimp [j]; omega) with h|h
  · rw [show i+3=2*(j+1)+1 by omega,h,twoRows_even _ (by omega),twoRows_odd _ (by omega)]
    simp only [rowA,rowB,Nat.cast_succ,add_mul,one_mul,mul_sub]
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (div_pos hw pos).le]
  · rw [show i+3=2*(j+2) by omega,h,twoRows_odd _ (by omega),twoRows_even _ (by omega)]
    have hjm : (j:ℝ)+2≤(m:ℝ) := by exact_mod_cast (show j+2≤m by omega)
    have q := mul_le_mul_of_nonneg_right hjm (div_pos hw pos).le
    simp only [rowA,rowB,Nat.cast_add,Nat.cast_ofNat]
    nlinarith

/-- The two extreme templates share a single weak endpoint ordering. -/
theorem triads_row_steps {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w) :
    StepOrder (2*m+1) (triadsStart w) w ∧ StepOrder (2*m+1) (twoRowsStart m w) w :=
  ⟨stepOrder_of_spans (by omega) (triads_mono hw.le) hw.le (fun i _ => triads_two_step hw.le i)
     (fun i _ => (triads_three_step w i).symm.le),
   stepOrder_of_spans (by omega) (twoRows_mono hm hw) hw.le (fun _ h => twoRows_two_step hm hw h)
     (fun _ h => twoRows_three_step hm hw h)⟩

/-- The common endpoint order permits interpolation at each label independently
of which label is eventually removed. -/
def tripleRowsStart (m : ℕ) (w z : ℝ) : ℕ → ℝ :=
  blend z (triadsStart w) (twoRowsStart m w)

/-- Here the support endpoints are both attained. In particular this is a witness
for any containing-span constraint of length L. -/
theorem tripleRows_middle_attained {m g : ℕ} {w L : ℝ} (hm : 2≤m) (ng : 3*g=2*m+1)
    (hw : 0<w) (lo : (g:ℝ)*w ≤ L) (hi : L ≤ (m:ℝ)*w) :
    ∃ z : ℝ, 0≤z ∧ z≤1 ∧ Monotone (tripleRowsStart m w z) ∧
      tripleRowsStart m w z 0=0 ∧ tripleRowsStart m w z (2*m)+w=L ∧
      ∀ i<2*m+1, (((m:ℝ)-3)*L+(2*(m:ℝ)+1)*w)/m ≤
                 volume.real (survives (2*m+1) (tripleRowsStart m w z) w i) := by
  have less : (g:ℝ)<m := by exact_mod_cast (show g<m by omega)
  have mpos : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have spanpos : 0 < (m:ℝ)*w-(g:ℝ)*w := sub_pos.mpr (mul_lt_mul_of_pos_right less hw)
  let z := (L-(g:ℝ)*w)/((m:ℝ)*w-(g:ℝ)*w)
  have z0 : 0≤z := div_nonneg (sub_nonneg.mpr lo) spanpos.le
  have z1 : z≤1 := (div_le_one spanpos).mpr (by linarith)
  have span : (1-z)*(g*w)+z*(m*w)=L := by
    have e : z*((m:ℝ)*w-(g:ℝ)*w)=L-(g:ℝ)*w := div_mul_cancel₀ _ spanpos.ne'
    linarith
  have gcount : 3*(g:ℝ)=2*m+1 := by exact_mod_cast ng
  have mono : Monotone (tripleRowsStart m w z) := fun i j hij =>
    add_le_add (mul_le_mul_of_nonneg_left (triads_mono hw.le hij) (sub_nonneg.mpr z1))
      (mul_le_mul_of_nonneg_left (twoRows_mono hm hw hij) z0)
  have first : tripleRowsStart m w z 0=0 := by simp [tripleRowsStart,blend,triadsStart,twoRowsStart,rowB]
  have te : triadsStart w (2*m)+w=(g:ℝ)*w := by
    have h : ((2*m)/3:ℕ)+1=g := by omega
    have hc : (((2*m)/3:ℕ):ℝ)+1=(g:ℝ) := by exact_mod_cast h
    unfold triadsStart
    rw [← hc,add_mul,one_mul]
  have last : tripleRowsStart m w z (2*m)+w=L := by
    change (1-z)*triadsStart w (2*m)+z*twoRowsStart m w (2*m)+w=L
    have e := twoRows_end (w:=w) hm
    rw [show triadsStart w (2*m)=(g:ℝ)*w-w by linarith,
        show twoRowsStart m w (2*m)=(m:ℝ)*w-w by linarith]
    linarith
  refine ⟨z,z0,z1,mono,first,last,?_⟩
  intro i hi'
  obtain ⟨ta,tb⟩ := triads_row_steps hm hw
  have volume_tri : volume.real (survives (2*m+1) (triadsStart w) w i) = (g:ℝ)*w := by
    rw [← ng,triads_survives hw.le,Real.volume_real_Ico_of_le (by positivity),sub_zero]
  rw [tripleRowsStart,volume_survives_blend (by omega) ta tb z0 z1,volume_tri]
  have low := twoRows_survives_lower hm hw i hi'
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left low z0) ((1-z)*((g:ℝ)*w)))
  apply le_of_eq
  apply (div_eq_iff mpos.ne').mpr
  rw [← span,show (g:ℝ)=(2*m+1)/3 by linarith]
  field_simp
  ring

/-- Scores achievable by intervals contained in [0,L]; touching both endpoints
is not required. Coordinates outside the active label range are immaterial. -/
def spanGuarantees (n : ℕ) (w L : ℝ) : Set ℝ :=
  {r | ∃ a : ℕ → ℝ, Monotone a ∧ (∀ j<n, 0≤a j ∧ a j+w≤L) ∧
        ∀ i<n, r≤volume.real (survives n a w i)}

/-- The capacity for the odd multiples of three. -/
def tripleRowsValue (m : ℕ) (w L : ℝ) : ℝ :=
  min L (min ((((m:ℝ)-3)*L+(2*(m:ℝ)+1)*w)/m) (((m:ℝ)-1+1/m)*w))

/-- Shortening the spacing between successive triple clusters covers the whole
containing segment equally well under all deletions. -/
private theorem dense_triads_witness {m g : ℕ} {w L : ℝ} (hm : 3≤m) (ng : 3*g=2*m+1)
    (hw : 0≤w) (hwL : w≤L) (dense : L≤(g:ℝ)*w) :
    L ∈ spanGuarantees (2*m+1) w L := by
  let k := g-1
  have hg : k+1=g := by dsimp [k]; omega
  have kpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have cg : (k:ℝ)+1=g := by exact_mod_cast hg
  let d := (L-w)/(k:ℝ)
  have d0 : 0≤d := div_nonneg (sub_nonneg.mpr hwL) kpos.le
  have dw : d≤w := (div_le_iff₀ kpos).mpr (by rw [← cg] at dense; nlinarith)
  have left_width : (k:ℝ)*d+w=L := by
    have h : d*(k:ℝ)=L-w := div_mul_cancel₀ _ kpos.ne'
    linarith [mul_comm (k:ℝ) d]
  refine ⟨triadsStart d,triads_mono d0,?_,?_⟩
  · intro i hi
    have cast : ((i/3:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast (show i/3≤k by omega)
    unfold triadsStart
    exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_right cast d0]⟩
  · intro i _
    rw [← ng,← hg,triads_step_survives d0 dw,left_width,
        Real.volume_real_Ico_of_le (hw.trans hwL),sub_zero]

/-- If n=2m+1=3g with m≥3, this single formula gives the complete optimum
for every width and every valid containing-span budget, including zero width. -/
theorem tripleRows_capacity_max {m g : ℕ} {w L : ℝ} (hm : 3≤m) (ng : 3*g=2*m+1)
    (hw : 0≤w) (hwL : w≤L) :
    IsGreatest (spanGuarantees (2*m+1) w L) (tripleRowsValue m w L) := by
  have mpos : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have h3 : (3:ℝ)≤m := by exact_mod_cast hm
  let middle := (((m:ℝ)-3)*L+(2*(m:ℝ)+1)*w)/m
  let short := ((m:ℝ)-1+1/m)*w
  have vL : tripleRowsValue m w L ≤ L := min_le_left ..
  have vM : tripleRowsValue m w L ≤ middle := (min_le_right ..).trans (min_le_left ..)
  have vS : tripleRowsValue m w L ≤ short := (min_le_right ..).trans (min_le_right ..)
  constructor
  · rcases hw.eq_or_lt with zero | hw'
    · have v0 : tripleRowsValue m w L ≤ 0 := by simpa [short,←zero] using vS
      exact ⟨fun _ => 0,monotone_const,fun _ _ => ⟨le_rfl,by linarith⟩,
        fun _ _ => v0.trans measureReal_nonneg⟩
    by_cases dense : L≤(g:ℝ)*w
    · obtain ⟨a,mono,fit,h⟩ := dense_triads_witness hm ng hw hwL dense
      exact ⟨a,mono,fit,fun i hi => vL.trans (h i hi)⟩
    by_cases med : L≤(m:ℝ)*w
    · obtain ⟨z,_,_,mono,first,last,h⟩ :=
        tripleRows_middle_attained (by omega) ng hw' (le_of_not_ge dense) med
      refine ⟨tripleRowsStart m w z,mono,?_,fun i hi => vM.trans (h i hi)⟩
      intro j hj
      have lo := mono (Nat.zero_le j)
      have hi := mono (show j≤2*m by omega)
      rw [first] at lo
      exact ⟨lo,by linarith⟩
    · have hm2 : 2≤m := by omega
      have mono := twoRows_mono hm2 hw'
      refine ⟨twoRowsStart m w,mono,?_,?_⟩
      · intro j hj
        have lo := mono (Nat.zero_le j)
        have hi := mono (show j≤2*m by omega)
        have first : twoRowsStart m w 0=0 := by simp [twoRowsStart,rowB]
        rw [first] at lo
        exact ⟨lo,by linarith [twoRows_end (w:=w) hm2]⟩
      · intro i hi
        refine vS.trans (le_trans ?_ (twoRows_survives_lower hm2 hw' i hi))
        dsimp only [short]
        rw [add_mul,sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  · rintro r ⟨a,mono,fit,h⟩
    have short_bound := gap_upper (by omega : 2≤m) mono hw h
    have ledger := span_ledger_bound hm mono hw fit h
    rw [sub_zero] at ledger
    have linear : r≤middle := by
      apply (le_div_iff₀ mpos).mpr
      have cap := mul_le_mul_of_nonneg_left (min_le_right ((m:ℝ)*w) L) (sub_nonneg.mpr h3)
      linarith [mul_comm r (m:ℝ)]
    have sub : survives (2*m+1) a w 0 ⊆ Ico 0 L := by
      intro y hy
      change 2≤((hits (2*m+1) a w y).erase 0).card at hy
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<((hits (2*m+1) a w y).erase 0).card by omega)
      obtain ⟨hin,low,high⟩ := mem_hits.mp (Finset.mem_erase.mp hj).2
      exact ⟨(fit j hin).1.trans low,high.trans_le (fit j hin).2⟩
    have cap := (h 0 (by omega)).trans (measureReal_mono (μ:=volume) sub measure_Ico_lt_top.ne)
    rw [Real.volume_real_Ico_of_le (hw.trans hwL),sub_zero] at cap
    exact le_min cap (le_min linear short_bound)

#print axioms tripleRows_capacity_max

end
end DoubleHits.RealLine

import OrderedLayouts

/-! Cut a labelled layout into a prescribed length. A missing phase for positive
width is equivalent to a cut-open support strictly shorter than a full turn. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
noncomputable section

/-- After choosing an origin, every unwrapped interval lies in [0,L]. -/
def FitsSpan (n : ℕ) (p : ℕ → ℝ) (w L : ℝ) : Prop :=
  ∃ c∈chart, ∀i<n, rotate c (phases p i)+w≤L

def HasUncoveredPhase (n : ℕ) (p : ℕ → ℝ) (w : ℝ) : Prop :=
  ∃c∈chart, hits n (phases p) w c=∅

theorem fitsSpan_of_chart {n : ℕ} {p : ℕ → ℝ} {w L : ℝ}
    (ha : ∀ i<n, p i∈chart) (ends : ∀ i<n, p i+w≤L) : FitsSpan n p w L := by
  refine ⟨0,⟨le_rfl,zero_lt_one⟩,fun i hi => ?_⟩
  simp only [phases,Int.fract_eq_self.mpr (ha i hi),rotate,ite_eq_right (not_lt.mpr (ha i hi).1),
    neg_zero,zero_add]; exact ends i hi

/-- Any phase of coordinate y in a rotated chart has a representative in the original chart. -/
theorem rotate_surjective_on_chart {c y : ℝ} (hc : c∈chart) (hy : y∈chart) :
    ∃ z∈chart, rotate c z=y := by
  obtain ⟨hc0,hc1⟩ := hc; obtain ⟨hy0,hy1⟩ := hy
  by_cases h : c+y<1
  · exact ⟨c+y,⟨by linarith,h⟩,by simp [rotate,show ¬c+y<c by linarith]⟩
  · exact ⟨c+y-1,⟨by linarith,by linarith⟩,by unfold rotate; rw [ite_eq_left (by linarith)]; ring⟩

/-- A fitted layout misses the whole tail [L,1) in its cut chart. -/
theorem fitsSpan_tail {n : ℕ} {p : ℕ → ℝ} {w L : ℝ} (hw : 0≤w) (fit : FitsSpan n p w L) :
    ∃ c∈chart, ∀ z∈chart, L≤rotate c z → hits n (phases p) w z=∅ := by
  obtain ⟨c,hc,ends⟩ := fit
  refine ⟨c,hc,?_⟩
  intro z hz hL
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hin,h⟩ := mem_hits.mp hi
  rw [←rotate_rotate hc (phases_mem p i) hz] at h
  have e := ends i hin
  rw [rotate,ite_eq_right (show ¬rotate c z < rotate c (phases p i) by linarith)] at h
  linarith

theorem gapped_of_fitsSpan {n : ℕ} (hn : 0<n) {p : ℕ → ℝ} {w L : ℝ} (hw : 0≤w)
    (hL : L<1) (fit : FitsSpan n p w L) : HasUncoveredPhase n p w := by
  obtain ⟨c,hc,tail⟩ := fitsSpan_tail hw fit
  obtain ⟨d,hd,ends⟩ := fit
  have lo := (rotate_mem hd (phases_mem p 0)).1
  have e := ends 0 hn
  obtain ⟨z,hz,ez⟩ := rotate_surjective_on_chart hc (show L∈chart from ⟨by linarith,hL⟩)
  exact ⟨z,hz,tail z hz ez.ge⟩

theorem gapped_iff_shorter_span {n : ℕ} (hn : 0<n) {p : ℕ → ℝ} {w : ℝ}
    (hw : 0<w) (hw1 : w≤1) :
    HasUncoveredPhase n p w ↔ ∃ L<1, FitsSpan n p w L := by
  refine ⟨?_,fun ⟨_,hL,h⟩ => gapped_of_fitsSpan hn hw.le hL h⟩
  rintro ⟨c,hc,miss⟩
  obtain ⟨b,e,mono,act,orig,fit,_⟩ := sorted_cut (fun i _ => phases_mem p i) hc hw1 miss
  have pos : 0<b 0 := by
    have nonneg := (fit 0 hn).1
    by_contra! zero
    have st := orig 0 hn
    have hc' := phases_mem p (e 0)
    have eq : phases p (e 0)=c := by
      unfold rotate at st; split at st
      · linarith [hc.2,hc'.1]
      · linarith
    have H : e 0∈hits n (phases p) w c := mem_hits.mpr ⟨(act 0).mpr hn,by simpa [eq,rotate] using hw⟩
    simp [miss] at H
  refine ⟨1-b 0,by linarith,phases p (e 0),phases_mem p _,?_⟩
  intro i hi
  let j := e.symm i
  have ej : e j=i := e.apply_symm_apply i
  have hj : j<n := (act j).mp (ej ▸ hi)
  rw [←rotate_rotate hc (phases_mem p (e 0)) (phases_mem p i),←orig 0 hn,←ej,←orig j hj]
  simp only [rotate,ite_eq_right (not_lt.mpr (mono (Nat.zero_le j)))]
  linarith [(fit j hj).2]

/-- Sorting after the chosen rotation preserves the true length for every deletion. -/
theorem sorted_inside_span {n : ℕ} (hn : 0<n) {p : ℕ → ℝ} {w L : ℝ}
    (hL : L≤1) (fit : FitsSpan n p w L) :
    ∃ (b : ℕ → ℝ) (e : Equiv.Perm ℕ), Monotone b ∧ (∀j,e j<n ↔ j<n) ∧
      (∀j<n, 0≤b j ∧ b j+w≤L) ∧ ∀i,
      volume.real (survives n (phases p) w (e i))=volume.real (RealLine.survives n b w i) := by
  obtain ⟨c,hc,h⟩ := fit
  let a (i : ℕ) := rotate c (phases p i)
  let b (i : ℕ) := ordered n a i
  let e := orderPerm n a
  have ha (i : ℕ) : a i∈chart := rotate_mem hc (phases_mem p i)
  have hb (i : ℕ) (hi : i<n) : b i = a (e i) := by
    exact (ordered_perm a i hi).trans (Int.fract_eq_self.mpr (ha _))
  have inChart (i : ℕ) (hi : i<n) : b i∈chart := ordered_mem a i hi
  have endB (i : ℕ) (hi : i<n) : b i+w≤L := hb i hi ▸ h _ ((orderPerm_active a i).mpr hi)
  refine ⟨b,e,fun i j hij => ordered_mono hn a (by exact_mod_cast hij),orderPerm_active a,
    fun i hi => ⟨(inChart i hi).1,endB i hi⟩,?_⟩
  intro i
  rw [volume_survives_rotate (w:=w) (fun j _ => phases_mem p j) hc (e i)]
  change volume.real (survives n a w (e i)) = _
  rw [←survives_relabel w e (orderPerm_active a) hb i,survives_of_no_wrap inChart (fun j hj => (endB j hj).trans hL)]

end
end DoubleHits.RealCircle

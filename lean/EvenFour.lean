import OrderedLayouts
import Mathlib.Tactic.IntervalCases

/-! Four observations. Exact double-coverage length of the surviving three
arcs, and equality conditions stated entirely in terms of the four spacings. -/
namespace DoubleHits.EvenFour
open Set MeasureTheory RealCircle
noncomputable section

def pos (x : ℝ) := max x 0
def term (w g : ℝ) := pos (w-g)-pos (g-(1-w))
def triple (w a b c : ℝ) := term w a+term w b+term w c
private def majority (P Q R : Prop) : Prop := (P ∧ Q) ∨ (Q ∧ R) ∨ (R ∧ P)
def region (w a b c : ℝ) := {y | majority (rotate a y < w) (rotate b y < w) (rotate c y < w)}
private def slice (s : Set ℝ) (l r : ℝ) := volume.real (Ico l r ∩ s)

private theorem split_slice (s : Set ℝ) {l c r : ℝ} (h : l ≤ c) (g : c ≤ r) :
    slice s l r = slice s l c + slice s c r := by
  have L : (Ico l r ∩ s) ∩ Iio c = Ico l c ∩ s := by
    ext z; simp only [mem_inter_iff,mem_Ico,mem_Iio]; grind
  have R : (Ico l r ∩ s) \ Iio c = Ico c r ∩ s := by
    ext z; simp only [mem_inter_iff,mem_sdiff,mem_Ico,mem_Iio]; grind
  unfold slice
  rw [← L,← R,measureReal_inter_add_sdiff measurableSet_Iio
    (measure_ne_top_of_subset inter_subset_left measure_Ico_lt_top.ne)]

private theorem slice_hinge {s : Set ℝ} {l r t : ℝ} (h : l ≤ r)
    (eq : ∀ y ∈ Ico l r, y∈s ↔ y<t) :
    slice s l r = pos (t-l)-pos (t-r) := by
  have S : Ico l r ∩ s = Ico l (min r t) := by
    ext y
    by_cases hy : y ∈ Ico l r
    · simp [hy,eq y hy,mem_Ico,hy.1,hy.2]
    · simp only [mem_inter_iff,hy,false_and,false_iff,mem_Ico,lt_min_iff]
      simp only [mem_Ico,not_and] at hy
      grind
  rw [slice,S,Real.volume_real_Ico,pos,pos]
  simp only [min_def,max_def]
  split_ifs <;> linarith

/-- Any three surviving starts, including repeats, may be in [0,1).
The right-hand side depends only on their three circular gaps. -/
theorem three_arc_length {a b c w : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1) :
    volume.real (chart ∩ region w a b c) = triple w (b-a) (c-b) (1+a-c) := by
  let s := region w a b c
  have e0 (y : ℝ) (hy : y∈Ico 0 a) : y∈s ↔ y<b+w-1 := by
    rcases hy with ⟨hy,ha'⟩
    simp only [s,region,mem_ofPred_eq,majority,rotate]
    split_ifs <;> grind
  have e1 (y : ℝ) (hy : y∈Ico a b) : y∈s ↔ y<c+w-1 := by
    rcases hy with ⟨hy,ha'⟩
    simp only [s,region,mem_ofPred_eq,majority,rotate]
    split_ifs <;> grind
  have e2 (y : ℝ) (hy : y∈Ico b c) : y∈s ↔ y<a+w := by
    rcases hy with ⟨hy,ha'⟩
    simp only [s,region,mem_ofPred_eq,majority,rotate]
    split_ifs <;> grind
  have e3 (y : ℝ) (hy : y∈Ico c 1) : y∈s ↔ y<b+w := by
    rcases hy with ⟨hy,ha'⟩
    simp only [s,region,mem_ofPred_eq,majority,rotate]
    split_ifs <;> grind
  change slice s 0 1 = _
  rw [split_slice s ha (by linarith : a ≤ 1),split_slice s hab (by linarith : b ≤ 1),
    split_slice s hbc hc,slice_hinge ha e0,slice_hinge hab e1,slice_hinge hbc e2,slice_hinge hc e3]
  unfold triple term
  ring_nf

private def kept {α : Type*} (p : ℕ → α) (i : ℕ) : α × α × α :=
  match i with
  | 0 => (p 1,p 2,p 3)
  | 1 => (p 0,p 2,p 3)
  | 2 => (p 0,p 1,p 3)
  | _ => (p 0,p 1,p 2)

private theorem card_three (p : ℕ → Prop) [DecidablePred p] {i : ℕ} (hi : i<4) :
    2 ≤ (((Finset.range 4).filter p).erase i).card ↔
    majority (kept p i).1 (kept p i).2.1 (kept p i).2.2 := by
  have r : Finset.range 4 = {0,1,2,3} := by decide
  interval_cases i <;>
    by_cases h0 : p 0 <;> by_cases h1 : p 1 <;> by_cases h2 : p 2 <;>
    by_cases h3 : p 3 <;> simp [r,kept,majority,Finset.filter_insert,Finset.filter_singleton,h0,h1,h2,h3]

private theorem score_three (p : ℕ → ℝ) (w : ℝ) {i : ℕ} (hi : i<4) :
    survives 4 p w i = chart ∩ region w (kept p i).1 (kept p i).2.1 (kept p i).2.2 := by
  ext y
  simp only [survives,region,mem_inter_iff,mem_ofPred_eq]
  apply and_congr_right'
  change 2 ≤ (((Finset.range 4).filter (fun j => rotate (p j) y < w)).erase i).card ↔ _
  rw [card_three _ hi]
  interval_cases i <;> rfl

/-- The four circular gaps of the sorted representatives, with the final gap
returning from the last observation to the first. -/
def g0 (p : ℕ → ℝ) := p 1-p 0
def g1 (p : ℕ → ℝ) := p 2-p 1
def g2 (p : ℕ → ℝ) := p 3-p 2
def g3 (p : ℕ → ℝ) := 1+p 0-p 3

def fourScores (w a b c d : ℝ) (i : ℕ) : ℝ :=
  match i with
  | 0 => triple w b c (d+a)
  | 1 => triple w (a+b) c d
  | 2 => triple w a (b+c) d
  | _ => triple w a b (c+d)

/-- A pure spacing formula for the Lebesgue score after any single deletion. -/
theorem each_deletion {p : ℕ → ℝ} (h0 : 0 ≤ p 0) (h01 : p 0 ≤ p 1) (h12 : p 1 ≤ p 2)
    (h23 : p 2 ≤ p 3) (h3 : p 3 ≤ 1) (w : ℝ) {i : ℕ} (hi : i<4) :
    volume.real (survives 4 p w i) = fourScores w (g0 p) (g1 p) (g2 p) (g3 p) i := by
  rw [score_three p w hi]
  interval_cases i <;> simp only [kept,fourScores,g0,g1,g2,g3] <;>
    rw [three_arc_length (by linarith) (by linarith) (by linarith) (by linarith)] <;>
    congr 1 <;> ring

/-- Four scenarios, indexed by the erased start. -/
def fits (v w a b c d : ℝ) : Prop :=
  v ≤ triple w b c (d+a) ∧ v ≤ triple w (a+b) c d ∧
  v ≤ triple w a (b+c) d ∧ v ≤ triple w a b (c+d)

private theorem fits_iff {v w a b c d : ℝ} :
    (∀ i<4, v ≤ fourScores w a b c d i) ↔ fits v w a b c d := by
  constructor
  · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩
  · rintro ⟨h0,h1,h2,h3⟩ i hi; interval_cases i <;> assumption

def shortThree (w a b c : ℝ) : Prop :=
  a=0 ∨ b=0 ∨ c=0 ∨ 1-w≤a ∨ 1-w≤b ∨ 1-w≤c

set_option maxHeartbeats 2000000 in
private theorem shortThree_iff {w a b c : ℝ} (hw : 0<w) (hw' : w<1/2)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : a+b+c=1) :
    w ≤ triple w a b c ↔ shortThree w a b c := by
  unfold triple term pos shortThree
  simp only [max_def]; split_ifs <;> grind (splits := 20)

/-- At most two distinct phases, or all four phases fit in a closed arc of width w. -/
def shortShape (w a b c d : ℝ) : Prop :=
  ((a=0 ∧ b=0) ∨ (a=0 ∧ c=0) ∨ (a=0 ∧ d=0) ∨
   (b=0 ∧ c=0) ∨ (b=0 ∧ d=0) ∨ (c=0 ∧ d=0)) ∨
  1-w≤a ∨ 1-w≤b ∨ 1-w≤c ∨ 1-w≤d

private theorem short_fits {w a b c d : ℝ} (hw : 0<w) (hw' : w<1/2)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (hs : a+b+c+d=1) :
    fits w w a b c d ↔ shortShape w a b c d := by
  unfold fits
  rw [shortThree_iff hw hw' hb hc (by linarith) (by linarith),
    shortThree_iff hw hw' (by linarith) hc hd (by linarith),
    shortThree_iff hw hw' ha (by linarith) hd (by linarith),
    shortThree_iff hw hw' ha hb (by linarith) (by linarith)]
  unfold shortThree shortShape
  grind (splits := 100)

private theorem triple_half {a b c : ℝ} (hs : a+b+c=1) :
    triple (1/2) a b c = 1/2 := by
  unfold triple term pos
  simp only [max_def]; split_ifs <;> linarith

private def excess (w t : ℝ) := pos (t-(1-w))-pos (t-w)

private theorem term_as_excess (w t : ℝ) : term w t = w-t-excess w t := by
  unfold term excess pos; simp only [max_def]; split_ifs <;> linarith

private theorem triple_as_excess {w a b c : ℝ} (hs : a+b+c=1) :
    triple w a b c = 3*w-1-(excess w a+excess w b+excess w c) := by
  unfold triple; simp only [term_as_excess]; linarith

private theorem excess_nonneg {w t : ℝ} (hw : 1/2≤w) : 0≤excess w t := by
  unfold excess pos; simp only [max_def]; split_ifs <;> linarith

private theorem excess_zero {w t : ℝ} (hw : 1/2<w) : excess w t=0 ↔ t≤1-w := by
  unfold excess pos; simp only [max_def]; split_ifs <;> constructor <;> intro h <;> linarith

private theorem excess_half {w t : ℝ} (hw : 1/2<w) : excess w t≤w-1/2 ↔ t≤1/2 := by
  unfold excess pos; simp only [max_def]; split_ifs <;> constructor <;> intro h <;> linarith

private theorem excess_complement {w a b : ℝ} (hw : 1/2≤w) (hs : a+b=1) :
    excess w a +excess w b = 2*w-1 := by
  unfold excess pos; simp only [max_def]; split_ifs <;> linarith

/-- The four starts form two antipodal pairs, with a cap on every gap. -/
def middleShape (w a b c d : ℝ) : Prop :=
  a=c ∧ b=d ∧ a≤1-w ∧ b≤1-w ∧ c≤1-w ∧ d≤1-w

private theorem middle_fits {w a b c d : ℝ} (hw : 1/2<w) (hs : a+b+c+d=1) :
    fits (2*w-1/2) w a b c d ↔ middleShape w a b c d := by
  unfold fits middleShape
  rw [triple_as_excess (by linarith : b+c+(d+a)=1),
    triple_as_excess (by linarith : (a+b)+c+d=1),
    triple_as_excess (by linarith : a+(b+c)+d=1),
    triple_as_excess (by linarith : a+b+(c+d)=1)]
  have c1 := excess_complement hw.le (by linarith : (d+a)+(b+c)=1)
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    have na := excess_nonneg (t:=a) hw.le
    have nb := excess_nonneg (t:=b) hw.le
    have nc := excess_nonneg (t:=c) hw.le
    have nd := excess_nonneg (t:=d) hw.le
    have za : excess w a=0 := by linarith
    have zb : excess w b=0 := by linarith
    have zc : excess w c=0 := by linarith
    have zd : excess w d=0 := by linarith
    have ab := (excess_half (t:=a+b) hw).mp (by linarith)
    have bc := (excess_half (t:=b+c) hw).mp (by linarith)
    have cd := (excess_half (t:=c+d) hw).mp (by linarith)
    have da := (excess_half (t:=d+a) hw).mp (by linarith)
    exact ⟨by linarith,by linarith,(excess_zero hw).mp za,(excess_zero hw).mp zb,
      (excess_zero hw).mp zc,(excess_zero hw).mp zd⟩
  · rintro ⟨hac,hbd,A,B,C,D⟩
    rw [(excess_zero hw).mpr A,(excess_zero hw).mpr B,(excess_zero hw).mpr C,(excess_zero hw).mpr D]
    have ab := (excess_half (t:=a+b) hw).mpr (by linarith)
    have bc := (excess_half (t:=b+c) hw).mpr (by linarith)
    have cd := (excess_half (t:=c+d) hw).mpr (by linarith)
    have da := (excess_half (t:=d+a) hw).mpr (by linarith)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 2000000 in
private theorem full_three {w a b c : ℝ} (hw : 3/4≤w) (h1 : w≤1)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : a+b+c=1) :
    1 ≤ triple w a b c ↔ 1-w≤a ∧ 1-w≤b ∧ 1-w≤c := by
  unfold triple term pos
  simp only [max_def]; split_ifs <;> grind (splits := 10)

/-- At saturation the complementary arcs of width 1-w have disjoint interiors. -/
def fullShape (w a b c d : ℝ) : Prop :=
  1-w≤a ∧ 1-w≤b ∧ 1-w≤c ∧ 1-w≤d

private theorem full_fits {w a b c d : ℝ} (hw : 3/4≤w) (h1 : w≤1)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (hs : a+b+c+d=1) :
    fits 1 w a b c d ↔ fullShape w a b c d := by
  unfold fits fullShape
  rw [full_three hw h1 hb hc (by linarith) (by linarith),
    full_three hw h1 (by linarith) hc hd (by linarith),
    full_three hw h1 ha (by linarith) hd (by linarith),
    full_three hw h1 ha hb (by linarith) (by linarith)]
  grind

/-- The complete classification in the sorted spacings of the phases of an
arbitrary labelled real input. The exceptional widths 0 and 1/2 allow every
layout. The final branch includes the endpoints 3/4 and 1. -/
def fourShape (p : ℕ → ℝ) (w : ℝ) : Prop :=
  let q := fun j : ℕ => ordered 4 p j
  if w=0 then True else if w<1/2 then shortShape w (g0 q) (g1 q) (g2 q) (g3 q)
  else if w=1/2 then True else if w<3/4 then middleShape w (g0 q) (g1 q) (g2 q) (g3 q)
  else fullShape w (g0 q) (g1 q) (g2 q) (g3 q)

private theorem four_value {w : ℝ} :
    allWidthValue 4 w = if w<1/2 then w else if w<3/4 then 2*w-1/2 else 1 := by
  norm_num [allWidthValue,lineC]
  split_ifs <;> linarith

/-- An arbitrary labelled layout attains the global maximum from
`exact_value_all_windows` exactly under the stated spacing test. -/
theorem four_optimal_iff (p : ℕ → ℝ) {w : ℝ} (hw : 0≤w) (h1 : w≤1) :
    (∀ i<4, allWidthValue 4 w ≤ volume.real (survives 4 (phases p) w i)) ↔ fourShape p w := by
  let q := fun j : ℕ => ordered 4 p j
  let e := orderPerm 4 p
  have H (i : ℕ) := survives_relabel (a:=phases p) (b:=q) w e
    (orderPerm_active p) (ordered_perm p) i
  have transfer (v : ℝ) : (∀ i<4, v ≤ volume.real (survives 4 (phases p) w i)) ↔
      ∀ i<4, v ≤ volume.real (survives 4 q w i) := by
    constructor
    · intro h i hi
      rw [H]; exact h (e i) ((orderPerm_active p i).2 hi)
    · intro h i hi
      let j := e.symm i
      have ej : e j=i := e.apply_symm_apply i
      have h' := h j ((orderPerm_active p j).1 (ej ▸ hi))
      rwa [H,ej] at h'
  have mono := ordered_mono (n:=4) (by decide) p
  have h0 : 0≤q 0 := (ordered_mem (n:=4) p 0 (by decide)).1
  have h01 : q 0≤q 1 := mono (by decide : (0:ℤ)≤1)
  have h12 : q 1≤q 2 := mono (by decide : (1:ℤ)≤2)
  have h23 : q 2≤q 3 := mono (by decide : (2:ℤ)≤3)
  have h3 : q 3≤1 := (ordered_mem (n:=4) p 3 (by decide)).2.le
  have A : 0≤g0 q := sub_nonneg.mpr h01
  have B : 0≤g1 q := sub_nonneg.mpr h12
  have C : 0≤g2 q := sub_nonneg.mpr h23
  have D : 0≤g3 q := by unfold g3; linarith
  have S : g0 q+g1 q+g2 q+g3 q=1 := by unfold g0 g1 g2 g3; ring
  rw [transfer]
  by_cases hz : w=0
  · subst w; simp [fourShape,four_value,measureReal_nonneg]
  have eqF (v : ℝ) : (∀ i<4, v≤volume.real (survives 4 q w i)) ↔
      fits v w (g0 q) (g1 q) (g2 q) (g3 q) := by
    rw [← fits_iff]
    exact forall_congr' (fun i => forall_congr' (fun hi =>
      by rw [each_deletion h0 h01 h12 h23 h3 w hi]))
  rw [eqF,four_value]
  change _ ↔ (if w=0 then True else if w<1/2 then shortShape w (g0 q) (g1 q) (g2 q) (g3 q)
    else if w=1/2 then True else if w<3/4 then middleShape w (g0 q) (g1 q) (g2 q) (g3 q)
    else fullShape w (g0 q) (g1 q) (g2 q) (g3 q))
  rw [ite_eq_right hz]
  by_cases hs : w<1/2
  · simp only [ite_eq_left hs]
    exact short_fits (lt_of_le_of_ne hw (Ne.symm hz)) hs A B C D S
  rw [ite_eq_right hs, ite_eq_right hs]
  by_cases hf : w=1/2
  · subst w
    norm_num [fits,triple_half (by linarith : g1 q+g2 q+(g3 q+g0 q)=1),
      triple_half (by linarith : (g0 q+g1 q)+g2 q+g3 q=1),
      triple_half (by linarith : g0 q+(g1 q+g2 q)+g3 q=1),
      triple_half (by linarith : g0 q+g1 q+(g2 q+g3 q)=1)]
  rw [ite_eq_right hf]
  by_cases hm : w<3/4
  · simp only [ite_eq_left hm]
    exact middle_fits (by grind) S
  · simp only [ite_eq_right hm]
    exact full_fits (le_of_not_gt hm) h1 A B C D S

/-- At width 1/2 every deletion has precisely this length, even when starts coincide. -/
theorem half_each (p : ℕ → ℝ) {i : ℕ} (hi : i<4) :
    volume.real (survives 4 (phases p) (1/2) i) = 1/2 := by
  let q := fun j : ℕ => ordered 4 p j
  let e := orderPerm 4 p
  let j := e.symm i
  have ej : e j=i := e.apply_symm_apply i
  have hj : j<4 := (orderPerm_active p j).1 (ej ▸ hi)
  have h := survives_relabel (a:=phases p) (b:=q) (1/2) e
    (orderPerm_active p) (ordered_perm p) j
  rw [ej] at h
  have mono := ordered_mono (n:=4) (by decide) p
  rw [←h,each_deletion (p:=q) (ordered_mem (n:=4) p 0 (by decide)).1
    (mono (by decide : (0:ℤ)≤1)) (mono (by decide : (1:ℤ)≤2))
    (mono (by decide : (2:ℤ)≤3)) (ordered_mem (n:=4) p 3 (by decide)).2.le _ hj]
  have S : g0 q+g1 q+g2 q+g3 q=1 := by unfold g0 g1 g2 g3; ring
  interval_cases j <;> apply triple_half <;> linarith

/-- At the onset of saturation all four gaps must be exactly 1/4. -/
theorem three_quarters_shape {a b c d : ℝ} (hs : a+b+c+d=1) :
    fullShape (3/4) a b c d ↔ a=1/4 ∧ b=1/4 ∧ c=1/4 ∧ d=1/4 := by
  unfold fullShape
  constructor <;> rintro ⟨A,B,C,D⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end
end DoubleHits.EvenFour

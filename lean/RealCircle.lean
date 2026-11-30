import RealLineModel
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.Tuple.Sort

/-! Unit-circle phases are represented by the unique coordinates in [0,1).
A rotation, including its wrapped piece, preserves the Lebesgue measure of
every subset of this chart. Repeated starts retain their observation labels. -/
namespace DoubleHits.RealCircle

open Set MeasureTheory
noncomputable section

def chart := Ico (0 : ℝ) 1

/-- The canonical clockwise distance from c to a phase y in the chart. -/
def rotate (c y : ℝ) : ℝ := if y < c then (1-c)+y else -c+y

def hits (n : ℕ) (a : ℕ → ℝ) (w y : ℝ) : Finset ℕ :=
  (Finset.range n).filter (fun i => rotate (a i) y < w)

/-- The actual set still twice covered when observation i is deleted. -/
def survives (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (i : ℕ) : Set ℝ :=
  chart ∩ {y | 2 ≤ ((hits n a w y).erase i).card}

@[simp] theorem mem_hits {n i : ℕ} {a : ℕ → ℝ} {w y : ℝ} :
    i ∈ hits n a w y ↔ i<n ∧ rotate (a i) y < w := by simp [hits]

theorem rotate_mem {c y : ℝ} (hc : c ∈ chart) (hy : y ∈ chart) :
    rotate c y ∈ chart := by
  rcases hc with ⟨hc, hc'⟩
  rcases hy with ⟨hy, hy'⟩
  unfold rotate chart
  split <;> constructor <;> linarith

theorem rotate_rotate {c p y : ℝ} (hc : c ∈ chart) (hp : p ∈ chart) (hy : y ∈ chart) :
    rotate (rotate c p) (rotate c y) = rotate p y := by
  obtain ⟨hc,hc'⟩ := hc
  obtain ⟨hp,hp'⟩ := hp
  obtain ⟨hy,hy'⟩ := hy
  unfold rotate
  split_ifs <;> grind

private theorem volume_split (s : Set ℝ) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    volume (chart ∩ s) = volume (Ico 0 c ∩ s) + volume (Ico c 1 ∩ s) := by
  have l : (chart ∩ s) ∩ Iio c = Ico 0 c ∩ s := by
    ext x
    simp only [chart, mem_inter_iff, mem_Ico, mem_Iio]
    grind
  have r : (chart ∩ s) \ Iio c = Ico c 1 ∩ s := by
    ext x
    simp only [chart, mem_sdiff, mem_inter_iff, mem_Ico, mem_Iio]
    grind
  rw [← l, ← r, measure_inter_add_sdiff _ measurableSet_Iio]

/-- Independently of measurability of s, rotating representatives in [0,1)
preserves their Lebesgue outer measure. -/
theorem volume_preimage_rotate (s : Set ℝ) {c : ℝ} (hc : c ∈ chart) :
    volume (chart ∩ (rotate c ⁻¹' s)) = volume (chart ∩ s) := by
  obtain ⟨hc0,hc1⟩ := hc
  have L : Ico 0 c ∩ (rotate c ⁻¹' s) =
      (fun x : ℝ => (1-c)+x) ⁻¹' (Ico (1-c) 1 ∩ s) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ico, rotate]
    split_ifs <;> grind
  have R : Ico c 1 ∩ (rotate c ⁻¹' s) =
      (fun x : ℝ => -c+x) ⁻¹' (Ico 0 (1-c) ∩ s) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ico, rotate]
    split_ifs <;> grind
  rw [volume_split _ hc0 hc1.le, L,R, measure_preimage_add, measure_preimage_add,
    volume_split s (by linarith : 0 ≤ 1-c) (by linarith : 1-c ≤ 1), add_comm]

/-- An uncovered phase makes every rotated window an unwrapped interval. -/
theorem cut_end_le_one {c p w : ℝ} (_hc : c ∈ chart) (_hp : p ∈ chart)
    (_hw : w ≤ 1) (miss : ¬ rotate p c < w) : rotate c p + w ≤ 1 := by
  unfold rotate at *
  split_ifs at * <;> grind

private theorem hit_after_cut {p y w : ℝ} (_hp : p ∈ chart) (hy : y ∈ chart)
    (hend : p + w ≤ 1) : rotate p y < w ↔ y ∈ Ico p (p+w) := by
  obtain ⟨hy0,hy1⟩ := hy
  unfold rotate
  rw [mem_Ico]
  split <;> grind

/-- Pointwise label equality, for any order or multiplicities of the starts. -/
theorem hits_cut {n : ℕ} {a : ℕ → ℝ} {w c y : ℝ}
    (ha : ∀ i<n, a i ∈ chart) (hc : c ∈ chart) (hy : y ∈ chart)
    (hw : w ≤ 1) (hcut : hits n a w c = ∅) :
    hits n a w y = RealLine.hits n (fun i => rotate c (a i)) w (rotate c y) := by
  ext i
  rw [mem_hits, RealLine.mem_hits]
  by_cases hi : i<n
  · have miss : ¬ rotate (a i) c < w := fun h => by
      have hm := (mem_hits).2 ⟨hi,h⟩
      rw [hcut] at hm
      simp at hm
    have e := hit_after_cut (rotate_mem hc (ha i hi)) (rotate_mem hc hy)
      (cut_end_le_one hc (ha i hi) hw miss)
    rw [rotate_rotate hc (ha i hi) hy] at e
    simpa [hi,mem_Ico] using e
  · simp [hi]

theorem full_or_cut (n : ℕ) (a : ℕ → ℝ) (w : ℝ) :
    (∀ y ∈ chart, 0 < (hits n a w y).card) ∨ ∃ c ∈ chart, hits n a w c = ∅ := by
  classical
  by_cases h : ∀ y ∈ chart, 0 < (hits n a w y).card
  · exact Or.inl h
  · push Not at h
    obtain ⟨c,hc,hz⟩ := h
    exact Or.inr ⟨c,hc,Finset.card_eq_zero.mp (by omega)⟩


private theorem cut_endpoint {n : ℕ} {a : ℕ → ℝ} {w c : ℝ}
    (ha : ∀ i<n, a i ∈ chart) (hc : c ∈ chart) (hw : w ≤ 1)
    (hcut : hits n a w c = ∅) {i : ℕ} (hi : i<n) : rotate c (a i) + w ≤ 1 := by
  apply cut_end_le_one hc (ha i hi) hw
  intro h
  have hm := (mem_hits).2 ⟨hi,h⟩
  simp [hcut] at hm

/-- The actual Lebesgue length after each deletion equals the length for the
cut-open real-line intervals, with no condition on their ordering. -/
theorem volume_survives_cut {n : ℕ} {a : ℕ → ℝ} {w c : ℝ}
    (ha : ∀ i<n, a i ∈ chart) (hc : c ∈ chart) (hw : w ≤ 1)
    (hcut : hits n a w c = ∅) (i : ℕ) :
    volume.real (survives n a w i) =
      volume.real (RealLine.survives n (fun j => rotate c (a j)) w i) := by
  let S := RealLine.survives n (fun j => rotate c (a j)) w i
  have inside : S ⊆ chart := by
    intro y hy
    change 2 ≤ ((RealLine.hits n (fun j => rotate c (a j)) w y).erase i).card at hy
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) hy)
    obtain ⟨hjN,hl,hr⟩ := RealLine.mem_hits.mp (Finset.mem_erase.mp hj).2
    exact ⟨(rotate_mem hc (ha j hjN)).1.trans hl, hr.trans_le (cut_endpoint ha hc hw hcut hjN)⟩
  have eq : survives n a w i = chart ∩ rotate c ⁻¹' S := by
    ext y
    by_cases hy : y ∈ chart
    · simp [survives, S, RealLine.survives, hy, hits_cut ha hc hy hw hcut]
    · simp [survives,hy]
  change (volume (survives n a w i)).toReal = (volume S).toReal
  rw [eq,volume_preimage_rotate S hc,inter_eq_right.mpr inside]

/-- Reindexing observes labels even for exactly coincident intervals. -/
theorem line_survives_relabel {n : ℕ} {a b : ℕ → ℝ} (w : ℝ) (e : Equiv.Perm ℕ)
    (he : ∀ j, e j < n ↔ j<n) (hab : ∀ j<n, b j = a (e j)) (i : ℕ) :
    RealLine.survives n b w i = RealLine.survives n a w (e i) := by
  ext y
  change (2 ≤ _) ↔ (2 ≤ _)
  have eq : ((RealLine.hits n b w y).erase i).card = ((RealLine.hits n a w y).erase (e i)).card := by
    apply Finset.card_bijective e e.bijective
    intro j
    simp only [Finset.mem_erase, RealLine.mem_hits, he, ne_eq, e.injective.eq_iff]
    by_cases hj : j<n
    · rw [hab j hj]
    · simp [hj]
  rw [eq]

/-- Sorted, unwrapped representative for every genuinely gapped circle layout.
Each possible deletion is transported along the same label permutation.  The
function b is monotone on all natural numbers, even beyond the active labels. -/
theorem sorted_cut {n : ℕ} {a : ℕ → ℝ} {w c : ℝ}
    (ha : ∀ i<n, a i ∈ chart) (hc : c ∈ chart) (hw : w ≤ 1)
    (hcut : hits n a w c = ∅) :
    ∃ (b : ℕ → ℝ) (e : Equiv.Perm ℕ), Monotone b ∧
      (∀ j, e j < n ↔ j<n) ∧ (∀ j<n, b j = rotate c (a (e j))) ∧
      (∀ j<n, 0 ≤ b j ∧ b j + w ≤ 1) ∧
      ∀ i, volume.real (survives n a w (e i)) = volume.real (RealLine.survives n b w i) := by
  let f : Fin n → ℝ := fun i => rotate c (a i)
  let σ := Tuple.sort f
  let e : Equiv.Perm ℕ := σ.extendDomain Fin.equivSubtype
  have ein (j : ℕ) (hj : j<n) : e j = (σ ⟨j,hj⟩ : Fin n).val :=
    Equiv.Perm.extendDomain_apply_subtype σ Fin.equivSubtype hj
  have he (j : ℕ) : e j < n ↔ j<n := by
    by_cases hj : j<n
    · simp [hj,ein j hj]
    · have h := Equiv.Perm.extendDomain_apply_not_subtype σ Fin.equivSubtype hj
      simp [e,h]
  let b (j : ℕ) : ℝ := if j<n then rotate c (a (e j)) else 1
  have hb (j : ℕ) (hj : j<n) : b j = rotate c (a (e j)) := by simp [b,hj]
  refine ⟨b,e,?_,he,hb,?_,?_⟩
  · intro i j hij
    by_cases hj : j<n
    · have hi := lt_of_le_of_lt hij hj
      rw [hb i hi,hb j hj,ein i hi,ein j hj]
      exact (Tuple.monotone_sort f) (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from hij)
    · by_cases hi : i<n
      · rw [hb i hi,show b j = 1 by simp [b,hj]]
        exact (rotate_mem hc (ha (e i) ((he i).2 hi))).2.le
      · simp [b,hi,hj]
  · intro j hj
    rw [hb j hj]
    exact ⟨(rotate_mem hc (ha (e j) ((he j).2 hj))).1,cut_endpoint ha hc hw hcut ((he j).2 hj)⟩
  · intro i
    rw [volume_survives_cut ha hc hw hcut, line_survives_relabel (a:=fun j => rotate c (a j)) (b:=b) w e he hb i]


/-- When every window ends before or at 1, the half-open real-line success
set itself equals the circle success set. A window may start at the origin. -/
theorem survives_of_no_wrap {n : ℕ} {a : ℕ → ℝ} {w : ℝ}
    (ha : ∀ i<n, a i ∈ chart) (hend : ∀i<n, a i+w≤1) (i : ℕ) :
    survives n a w i = RealLine.survives n a w i := by
  ext y
  by_cases hy : y ∈ chart
  · have e : hits n a w y = RealLine.hits n a w y := by
      ext j
      rw [mem_hits, RealLine.mem_hits]
      by_cases hj : j<n
      · simpa [hj,mem_Ico] using hit_after_cut (ha j hj) hy (hend j hj)
      · simp [hj]
    simp [survives,RealLine.survives,hy,e]
  · simp only [survives, Set.mem_inter_iff, Set.mem_ofPred_eq, hy, false_and, false_iff]
    intro h
    change 2 ≤ ((RealLine.hits n a w y).erase i).card at h
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) h)
    obtain ⟨hjN,hl,hr⟩ := RealLine.mem_hits.mp (Finset.mem_erase.mp hj).2
    exact hy ⟨(ha j hjN).1.trans hl, hr.trans_le (hend j hjN)⟩

/-- Actual deletion lengths are invariant under arbitrary circle rotations,
including when there is no uncovered point. -/
theorem volume_survives_rotate {n : ℕ} {a : ℕ → ℝ} {w c : ℝ}
    (ha : ∀i<n, a i ∈ chart) (hc : c ∈ chart) (i : ℕ) :
    volume.real (survives n a w i) =
      volume.real (survives n (fun j => rotate c (a j)) w i) := by
  let S := survives n (fun j => rotate c (a j)) w i
  have eq : survives n a w i = chart ∩ rotate c ⁻¹' S := by
    ext y
    by_cases hy : y ∈ chart
    · have e : hits n (fun j => rotate c (a j)) w (rotate c y) = hits n a w y := by
        ext j
        by_cases hj : j<n
        · simp [mem_hits, hj,rotate_rotate hc (ha j hj) hy]
        · simp [hj]
      simp [S,survives,hy,rotate_mem hc hy,e]
    · simp [survives,hy]
  change (volume (survives n a w i)).toReal = (volume S).toReal
  rw [eq,volume_preimage_rotate S hc,inter_eq_right.mpr (show S ⊆ chart from inter_subset_left)]

theorem survives_relabel {n : ℕ} {a b : ℕ → ℝ} (w : ℝ) (e : Equiv.Perm ℕ)
    (he : ∀j, e j<n ↔ j<n) (hab : ∀j<n, b j = a (e j)) (i : ℕ) :
    survives n b w i = survives n a w (e i) := by
  ext y
  have eq : ((hits n b w y).erase i).card = ((hits n a w y).erase (e i)).card := by
    apply Finset.card_bijective e e.bijective
    intro j
    simp only [Finset.mem_erase,mem_hits,he,ne_eq,e.injective.eq_iff]
    by_cases hj : j<n
    · rw [hab j hj]
    · simp [hj]
  simp [survives,eq]

/-- Reindexing and rotating simultaneously preserves each corresponding deletion
length. The hypothesis on b only involves active labels. -/
theorem volume_survives_rotate_relabel {n : ℕ} {a b : ℕ → ℝ} (w : ℝ) {c : ℝ}
    (ha : ∀i<n, a i ∈ chart) (hc : c ∈ chart) (e : Equiv.Perm ℕ)
    (he : ∀j, e j<n ↔ j<n) (hab : ∀j<n, b j = rotate c (a (e j))) (i : ℕ) :
    volume.real (survives n a w (e i)) = volume.real (survives n b w i) := by
  rw [volume_survives_rotate ha hc, survives_relabel (a:=fun j => rotate c (a j)) (b:=b) w e he hab i]

#print axioms survives_of_no_wrap
#print axioms volume_survives_rotate_relabel

#print axioms volume_preimage_rotate
#print axioms volume_survives_cut
#print axioms sorted_cut

end
end DoubleHits.RealCircle

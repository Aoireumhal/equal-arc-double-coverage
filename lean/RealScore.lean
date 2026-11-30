import CircleBranch

/-! The public score accepts arbitrary real coordinates, with integer translations
identified independently for every label. Only the first 2m+1 coordinates matter. -/
namespace DoubleHits.RealCircle
open MeasureTheory
noncomputable section

def phases (p : ℕ → ℝ) (i : ℕ) : ℝ := Int.fract (p i)

theorem phases_mem (p : ℕ → ℝ) (i : ℕ) : phases p i ∈ chart :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Guaranteed Lebesgue length, the minimum over one globally chosen deletion. -/
def score (m : ℕ) (w : ℝ) (p : ℕ → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin (2*m+1) => volume.real (survives (2*m+1) (phases p) w i))

theorem le_score_iff {m : ℕ} {w r : ℝ} {p : ℕ → ℝ} :
    r ≤ score m w p ↔ ∀ i < 2*m+1, r ≤ volume.real (survives (2*m+1) (phases p) w i) := by
  rw [score, Finset.le_inf'_iff]
  constructor
  · intro h i hi
    exact h ⟨i,hi⟩ (Finset.mem_univ _)
  · intro h i _
    exact h i i.isLt

/-- A maximizer among all real choices of starts, allowing repeated starts. -/
def IsOptimal (m : ℕ) (w : ℝ) (p : ℕ → ℝ) := ∀ q : ℕ → ℝ, score m w q ≤ score m w p

/-- Two labelled layouts coincide after rotating the circle and permuting the
active labels. The same rotation and permutation work for every coordinate. -/
def SameLayout (n : ℕ) (p q : ℕ → ℝ) :=
  ∃ c ∈ chart, ∃ e : Equiv.Perm ℕ, (∀ j, e j < n ↔ j<n) ∧
    ∀ j<n, rotate c (phases p (e j)) = q j

theorem short_width_le_one {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0<w)
    (hu : w < switchWidth m) : w ≤ 1 := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [support_fits hm hu, mul_nonneg (show 0 ≤ (m:ℝ)-1 by linarith) hw.le]

/-- Recover a single global rotation after sorting at any cut. -/
theorem translated_rows_to_sameLayout {n : ℕ} {p b q : ℕ → ℝ} {c : ℝ}
    (hn : 0<n) (hc : c∈chart) (e : Equiv.Perm ℕ) (he : ∀ j, e j<n ↔ j<n)
    (hs : Monotone b) (hb : ∀ j<n, b j = rotate c (phases p (e j)))
    (hq : ∀ j<n, b j = b 0 + q j) : SameLayout n p q := by
  refine ⟨phases p (e 0), phases_mem _ _, e, he, ?_⟩
  intro j hj
  rw [← rotate_rotate hc (phases_mem p (e 0)) (phases_mem p (e j)), ← hb 0 hn, ← hb j hj]
  have h0 := hs (Nat.zero_le j)
  simp only [rotate, ite_eq_right (not_lt.mpr h0)]
  linarith [hq j hj]

end
end DoubleHits.RealCircle

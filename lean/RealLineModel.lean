import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The real-line model obtained by cutting a phase circle at an uncovered point.
Observation labels start at zero; equal starting points keep distinct labels. -/
namespace DoubleHits.RealLine

open Set MeasureTheory

noncomputable section

def hits (n : ℕ) (a : ℕ → ℝ) (w y : ℝ) : Finset ℕ :=
  (Finset.range n).filter (fun i => y ∈ Ico (a i) (a i + w))

def level (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (k : ℕ) : Set ℝ :=
  {y | k ≤ (hits n a w y).card}

def survives (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (i : ℕ) : Set ℝ :=
  {y | 2 ≤ ((hits n a w y).erase i).card}

@[simp] theorem mem_hits {n i : ℕ} {a : ℕ → ℝ} {w y : ℝ} :
    i ∈ hits n a w y ↔ i < n ∧ a i ≤ y ∧ y < a i + w := by
  simp [hits, Set.mem_Ico]

end
end DoubleHits.RealLine

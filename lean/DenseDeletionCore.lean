import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic certificates for the near-threshold deletion theorem.
The circular-arc and deletion arguments supplying the hypotheses are in the manuscript. -/
namespace DenseDeletionCore
open scoped BigOperators

theorem telescoping_step (y : ℤ → ℝ) (t : ℤ) (b : ℝ)
    (hle : ∀ i, y (i+t) - y i ≤ b) (i : ℤ) (q : ℕ) :
    y (i+(q:ℤ)*t) - y i ≤ (q:ℝ)*b := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hs := hle (i + (q:ℤ)*t)
    have hindex : i + ((q+1:ℕ):ℤ)*t = i + (q:ℤ)*t + t := by push_cast; ring
    rw [hindex, Nat.cast_succ]
    linarith

theorem dense_spacing (y : ℤ → ℝ) (t i : ℤ) (n w δ ε : ℝ) (q : ℕ)
    (hle : ∀ j, y (j+t)-y j ≤ δ+ε)
    (hend : y (i+1+(q:ℤ)*t) = y (i+t))
    (hmargin : ((t-1:ℤ):ℝ)/n ≤ w - (q:ℝ)*(δ+ε)) :
    ((t-1:ℤ):ℝ)/n + y (i+t)-y (i+1) ≤ w := by
  have hs := telescoping_step y t (δ+ε) hle (i+1) q
  rw [hend] at hs
  linarith

/-- If every window is the sum along finitely many permutations, averaging
forces a sharp bound and every window has the same value at equality. -/
theorem window_bound_and_equality {ι : Type*} [Fintype ι] [Nonempty ι] {s : ℕ}
    (hs : 0 < s) (σ : Fin s → Equiv.Perm ι) (h e : ι → ℝ) (δ U : ℝ)
    (hsum : ∑ i, h i = 0)
    (hgap : ∀ i, e i = max 0 (δ+h i))
    (hdeletion : ∀ i, (∑ j : Fin s, e (σ j i)) ≤ U) :
    (s:ℝ)*δ ≤ U ∧
      (U = (s:ℝ)*δ → (∀ i, e i = δ+h i) ∧
        (∀ i, (∑ j : Fin s, e (σ j i)) = (s:ℝ)*δ)) := by
  classical
  let N : ℝ := Fintype.card ι
  have hn : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := ι)
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hbaseline : (∑ i, (δ+h i)) = N*δ := by
    rw [Finset.sum_add_distrib, hsum, add_zero, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hwindow : (∑ i, ∑ j : Fin s, e (σ j i)) = (s:ℝ)*(∑ i, e i) := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ j, (∑ i, e (σ j i)) = ∑ i, e i from fun j => Equiv.sum_comp (σ j) e]
    simp [nsmul_eq_mul]
  have htotal : (∑ _i : ι, U) = N*U := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hlow (i) : δ+h i ≤ e i := by rw [hgap]; exact le_max_right _ _
  have h₁ := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => hlow i
  have h₂ := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => hdeletion i
  rw [hbaseline] at h₁
  rw [hwindow, htotal] at h₂
  constructor
  · have hh := (mul_le_mul_of_nonneg_left h₁ hs'.le).trans h₂
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith only [hh]
  · intro heq
    have hh₁ : (∑ i, e i) = N*δ := by
      apply le_antisymm _ h₁
      apply (mul_le_mul_iff_right₀ hs').mp
      rw [heq] at h₂
      nlinarith only [h₂]
    have hh₂ : (∑ i, ∑ j : Fin s, e (σ j i)) = (∑ _i : ι, U) := by
      rw [hwindow, htotal, hh₁, heq]
      ring
    constructor
    · have hEq : (∑ i, (δ+h i)) = (∑ i, e i) := hbaseline.trans hh₁.symm
      exact fun i => ((Finset.sum_eq_sum_iff_of_le (fun i _ => hlow i)).mp hEq i (Finset.mem_univ _)).symm
    · exact fun i => ((Finset.sum_eq_sum_iff_of_le (fun i _ => hdeletion i)).mp hh₂ i (Finset.mem_univ _)).trans heq
#print axioms telescoping_step
#print axioms dense_spacing
#print axioms window_bound_and_equality
end DenseDeletionCore

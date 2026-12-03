import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra of the finite orbit argument for arcs after multiple deletions. -/
namespace NoncoprimeOrbitCore
open scoped BigOperators

theorem orbit_partial_sum_bounds (y : ℤ → ℝ) (t i : ℤ) (δ : ℝ) (m p : ℕ)
    (hp : p ≤ m) (hupper : ∀ j, y (j + t) - y j ≤ δ)
    (hperiod : ∀ j, y (j + (m:ℤ)*t) = y j) :
    -((m:ℝ)-(p:ℝ))*δ ≤ y (i + (p:ℤ)*t) - y i ∧
    y (i + (p:ℤ)*t) - y i ≤ (p:ℝ)*δ := by
  have iter (j : ℤ) (q : ℕ) : y (j + (q:ℤ)*t) - y j ≤ (q:ℝ)*δ := by
    induction q with
    | zero => simp
    | succ q ih =>
      have h := hupper (j + (q:ℤ)*t)
      have hindex : j + ((q+1:ℕ):ℤ)*t = j + (q:ℤ)*t + t := by push_cast; ring
      rw [hindex, Nat.cast_succ]
      linarith
  have h := iter (i + (p:ℤ)*t) (m-p)
  have hindex : i + (p:ℤ)*t + (((m-p:ℕ):ℤ))*t = i + (m:ℤ)*t := by
    rw [Int.ofNat_sub hp]
    ring
  rw [hindex, hperiod, Nat.cast_sub hp] at h
  exact ⟨by linarith, iter i p⟩

theorem high_mean_orbit_has_separation {ι : Type*} [Fintype ι]
    (d : ι → ℝ) (i : ι) (δ base : ℝ)
    (hmean : (Fintype.card ι : ℝ)*base ≤ ∑ j, d j)
    (hdiff : ∀ j, d j - d i ≤ (Fintype.card ι : ℝ)*δ)
    (hmargin : (Fintype.card ι : ℝ)*δ ≤ base) :
    δ ≤ d i := by
  classical
  let N : ℝ := Fintype.card ι
  let rest := (Finset.univ : Finset ι).erase i
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hpos
  have hcount : (rest.card : ℝ) = N-1 := by
    dsimp [rest, N]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (show 1 ≤ Fintype.card ι by omega), Nat.cast_one]
  have hsum : (∑ j ∈ rest, d j) + d i = ∑ j, d j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hrest : (∑ j ∈ rest, d j) ≤ (N-1)*(d i+N*δ) := by
    calc
      _ ≤ ∑ _j ∈ rest, (d i+N*δ) := Finset.sum_le_sum fun j _ => by linarith [hdiff j]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcount]
  have hbase : N*base ≤ N*(d i+(N-1)*δ) := by
    rw [← hsum] at hmean
    nlinarith only [hmean, hrest]
  have hquot := (mul_le_mul_iff_right₀ hN).mp hbase
  linarith

#print axioms orbit_partial_sum_bounds
#print axioms high_mean_orbit_has_separation
end NoncoprimeOrbitCore

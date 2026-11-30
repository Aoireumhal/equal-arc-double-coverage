import AllOptimalLayouts
import GapCap

/-! Optimality for any positive number of labelled arcs, expressed through
the real lengths guaranteed against every deletion. -/
namespace DoubleHits.RealCircle
open MeasureTheory
open DoubleHits.RealSpacing
noncomputable section

def LayoutOptimal (n : ℕ) (w : ℝ) (p : ℕ → ℝ) : Prop :=
  ∀ r∈guarantees n w, ∀ i<n, r≤volume.real (survives n (phases p) w i)

def sortedGuarantee (n : ℕ) (w : ℝ) (p : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ i<n, r≤volume.real (survives n (fun j:ℕ => ordered n p j) w i)

theorem layoutOptimal_sorted {n : ℕ} (hn : 0<n) {w : ℝ} (hw : 0≤w) (hw1 : w≤1)
    (p : ℕ → ℝ) : LayoutOptimal n w p ↔ sortedGuarantee n w p (allWidthValue n w) := by
  obtain ⟨att,upper⟩ := exact_value_all_windows hn hw hw1
  let e := orderPerm n p
  have tr (i : ℕ) := survives_relabel (a:=phases p) (b:=fun j => ordered n p j) w e
    (orderPerm_active p) (ordered_perm p) i
  constructor
  · intro opt i hi
    rw [tr]; exact opt _ att _ ((orderPerm_active p i).2 hi)
  · intro hg r hr i hi
    let j := e.symm i
    have ej : e j=i := e.apply_symm_apply i
    have h := hg j ((orderPerm_active p j).1 (ej ▸ hi))
    rw [tr,ej] at h
    exact (upper hr).trans h

theorem even_zero_layout {n : ℕ} (hn : 0<n) (he : n%2=0) (p : ℕ → ℝ) :
    LayoutOptimal n 0 p := by
  rw [layoutOptimal_sorted hn le_rfl zero_le_one]
  have val : allWidthValue n 0=0 := by simp [allWidthValue,he,show ¬(3:ℝ)≤0 by norm_num,show ¬(2:ℝ)≤0 by norm_num]
  rw [val]; exact fun _ _ => measureReal_nonneg

theorem two_all_layouts {w : ℝ} (hw : 0≤w) (hw1 : w≤1) (p : ℕ → ℝ) :
    LayoutOptimal 2 w p := by
  rw [layoutOptimal_sorted (by decide) hw hw1]
  exact fun _ _ => measureReal_nonneg

theorem general_critical_layouts {n : ℕ} (hn : 4≤n) {w : ℝ} (hw : 0≤w) (hw1 : w≤1)
    (crit : (n:ℝ)*w=3) (p : ℕ → ℝ) : LayoutOptimal n w p ↔
      ∀i:ℤ, ordered n p (i+3)-ordered n p i=w := by
  have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ww : w=3/(n:ℝ) := (eq_div_iff pos.ne').mpr (by linarith)
  rw [layoutOptimal_sorted (by omega) hw hw1,show allWidthValue n w=1 by
    simp [allWidthValue,show ¬n≤2 by omega,show n≠3 by omega,crit],ww]
  exact critical_full_iff (by omega) (ordered_mono (by omega) p)
    (ordered_period (by omega) p) (ordered_mem p)

theorem general_wide_layouts {n : ℕ} (hn : 4≤n) {w : ℝ} (hw : 0≤w) (hw1 : w≤1)
    (wide : 3≤(n:ℝ)*w) (p : ℕ → ℝ) : LayoutOptimal n w p ↔
      ∀i:ℤ, ordered n p (i+3)-ordered n p i≤w := by
  rw [layoutOptimal_sorted (by omega) hw hw1,show allWidthValue n w=1 by
    simp [allWidthValue,show ¬n≤2 by omega,show n≠3 by omega,wide]]
  unfold sortedGuarantee
  rw [full_deletions_iff_triple (by omega)]
  simpa only [Nat.cast_ofNat,show ∀ i:ℤ,i+2+1=i+3 by intro;ring] using
    ae_circle_iff_spacing (n:=n) (by omega) (ordered_mono (by omega) p)
      (ordered_period (by omega) p) (ordered_mem p) 2 hw1

theorem unit_all_layouts {n : ℕ} (hn : 4≤n) (p : ℕ → ℝ) : LayoutOptimal n 1 p := by
  have nr : (4:ℝ)≤n := by exact_mod_cast hn
  apply (general_wide_layouts hn zero_le_one le_rfl (by linarith) p).mpr
  intro i
  have h := ordered_mono (n:=n) (by omega) p (show i+3 ≤ i+n by omega)
  rw [ordered_period (by omega)] at h; linarith

end
end DoubleHits.RealCircle

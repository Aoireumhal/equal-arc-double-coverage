import DoubleCover

/-! Sorting the phases of a labelled real layout in the fixed chart [0,1).
All geometric tests below use this representative, so the caller never supplies
an ordering, a cut, or a periodic extension. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
open DoubleHits.RealSpacing
noncomputable section

def orderPerm (n : ℕ) (p : ℕ → ℝ) : Equiv.Perm ℕ :=
  (Tuple.sort (fun i : Fin n => phases p i)).extendDomain Fin.equivSubtype

theorem orderPerm_active {n : ℕ} (p : ℕ → ℝ) (j : ℕ) : orderPerm n p j < n ↔ j<n := by
  let σ := Tuple.sort (fun i : Fin n => phases p i)
  by_cases hj : j<n
  · have h := Equiv.Perm.extendDomain_apply_subtype σ Fin.equivSubtype hj
    simp [orderPerm, σ, h, hj]
  · have h := Equiv.Perm.extendDomain_apply_not_subtype σ Fin.equivSubtype hj
    simp [orderPerm, σ, h]

def sortedPhase (n : ℕ) (p : ℕ → ℝ) (j : ℕ) := phases p (orderPerm n p j)

/-- The sorted starts repeated over all integer turns of the circle. -/
def ordered (n : ℕ) (p : ℕ → ℝ) := periodicStart n (sortedPhase n p)

theorem ordered_perm {n : ℕ} (p : ℕ → ℝ) (j : ℕ) (hj : j<n) :
    ordered n p j = phases p (orderPerm n p j) := periodicStart_first _ hj

theorem ordered_mem {n : ℕ} (p : ℕ → ℝ) (j : ℕ) (hj : j<n) : ordered n p j ∈ chart := by
  rw [ordered_perm p j hj]; exact phases_mem _ _

theorem ordered_period {n : ℕ} (hn : 0<n) (p : ℕ → ℝ) (j : ℤ) :
    ordered n p (j+n) = ordered n p j+1 := periodicStart_period hn _ j

theorem ordered_mono {n : ℕ} (hn : 0<n) (p : ℕ → ℝ) : Monotone (ordered n p) := by
  apply periodicStart_mono hn (fun i _ => phases_mem p _)
  intro i j hij hj
  have hi := lt_of_le_of_lt hij hj
  let f := fun i : Fin n => phases p i
  let σ := Tuple.sort f
  have ord (t : ℕ) (ht : t<n) : orderPerm n p t = (σ ⟨t,ht⟩ : Fin n).val :=
    Equiv.Perm.extendDomain_apply_subtype σ Fin.equivSubtype ht
  rw [ord i hi,ord j hj]
  exact (Tuple.monotone_sort f) (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from hij)

theorem sorted_card {n : ℕ} (p : ℕ → ℝ) (w y : ℝ) :
    (hits n (fun i => ordered n p i) w y).card = (hits n (phases p) w y).card := by
  let e := orderPerm n p
  apply Finset.card_bijective e e.bijective
  intro j
  rw [mem_hits,mem_hits,orderPerm_active]
  by_cases hj : j<n
  · rw [ordered_perm p j hj]
  · simp [hj]

theorem sorted_full_ae {n : ℕ} {p : ℕ → ℝ} {w : ℝ}
    (h : ∀ y∈chart, 0 < (hits n (phases p) w y).card) :
    ∀ᵐ y ∂volume.restrict chart, 1 ≤ (hits n (fun i => ordered n p i) w y).card := by
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=chart) measurableSet_Ico] with y hy
  rw [sorted_card]
  exact h y hy

/-- Sorting transports the same permutation in every deletion scenario. -/
theorem sorted_guarantee {m : ℕ} {w r : ℝ} {p : ℕ → ℝ} :
    r ≤ score m w p ↔ ∀ i<2*m+1,
        r ≤ volume.real (survives (2*m+1) (fun j => ordered (2*m+1) p j) w i) := by
  let n := 2*m+1
  let e := orderPerm n p
  have eqi (i : ℕ) := survives_relabel (a:=phases p) (b:=fun j => ordered n p j) w e
    (orderPerm_active p) (ordered_perm p) i
  rw [le_score_iff]
  constructor
  · intro h i hi
    rw [eqi]; exact h (e i) ((orderPerm_active p i).2 hi)
  · intro h i hi
    let j := e.symm i
    have ej : e j = i := e.apply_symm_apply i
    have hs := h j ((orderPerm_active p j).1 (ej ▸ hi))
    rwa [eqi,ej] at hs

theorem optimal_iff_value_le {m : ℕ} (p : ℕ → ℝ) {w : ℝ} (hw : 0≤w) (h1 : w≤1) :
    IsOptimal m w p ↔ allWidthValue (2*m+1) w ≤ score m w p := by
  obtain ⟨⟨q,hq⟩,hu⟩ := exact_value_all_windows (n:=2*m+1) (by omega) hw h1
  constructor
  · intro h; exact (le_score_iff.mpr hq).trans (h q)
  · intro h a
    exact (hu ⟨a,le_score_iff.mp (le_refl (score m w a))⟩).trans h

theorem ordered_uniform_orbit {n : ℕ} (hn : 0<n) (p : ℕ → ℝ)
    (h : ∀ i : ℤ, ordered n p (i+1)-ordered n p i = 1/(n:ℝ)) :
    SameLayout n p (uniformStart n) := by
  let x := ordered n p
  have arr (j : ℕ) : x (j:ℤ)=x 0 + uniformStart n j := by
    induction j with
    | zero => simp [uniformStart]
    | succ j ih =>
      have e := h j
      change x ((j:ℤ)+1) - x j = _ at e
      push_cast
      simp only [uniformStart, Nat.cast_succ, add_div] at *
      linarith
  apply translated_rows_to_sameLayout (b:=fun i => x i) hn (c:=0) ⟨le_rfl,zero_lt_one⟩
    (orderPerm n p) (orderPerm_active p) (fun i j hij => ordered_mono hn p (by exact_mod_cast hij))
  · intro j hj
    simp [x, ordered_perm p j hj, rotate, not_lt.mpr (phases_mem p _).1]
  · exact fun j _ => arr j

/-- Guarantees transfer from a fixed representative to its entire orbit. -/
theorem orbit_guarantee {m : ℕ} {w r : ℝ} {p a : ℕ → ℝ}
    (h : SameLayout (2*m+1) p a) (hg : ∀ j<2*m+1, r ≤ volume.real (survives (2*m+1) a w j)) :
    r ≤ score m w p := by
  obtain ⟨c,hc,e,he,hs⟩ := h
  apply le_score_iff.mpr
  intro i hi
  let j := e.symm i
  have ej : e j=i := e.apply_symm_apply i
  have t := volume_survives_rotate_relabel w (fun k _ => phases_mem p k) hc e he
    (fun k hk => (hs k hk).symm) j
  rw [ej] at t
  rw [t]
  exact hg j ((he j).1 (ej ▸ hi))

end
end DoubleHits.RealCircle

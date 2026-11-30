import RealSpacing
import RealLoss

/-! Individual deletion losses for cyclically ordered real equal-length arcs. -/
namespace DoubleHits.RealSpacing
open Set MeasureTheory
noncomputable section

/-- The real interval where exactly the two consecutive lifted labels j,j+1 hit. -/
def pairCell (x : ℤ → ℝ) (w : ℝ) (j : ℤ) : Set ℝ :=
  Ico (max (x (j+1)) (x (j-1)+w)) (min (x j+w) (x (j+2)))

def pairLength (x : ℤ → ℝ) (w : ℝ) (j : ℤ) : ℝ :=
  max (min (x j+w) (x (j+2)) - max (x (j+1)) (x (j-1)+w)) 0

theorem block_ends {x : ℤ → ℝ} (hx : Monotone x) (k : ℕ) (w z : ℝ) :
    block x w k z ↔ ∃ j : ℤ, x (j+k) ≤ z ∧ z < x j+w := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,(hj k le_rfl).1,by simpa using (hj 0 (by omega)).2⟩
  · rintro ⟨j,hl,hr⟩
    refine ⟨j,?_⟩
    intro h hh
    exact ⟨(hx (show j+h ≤ j+k by omega)).trans hl,
      hr.trans_le (by linarith [hx (show j ≤ j+h by omega)])⟩

private theorem pair_iff {x : ℤ → ℝ} (hx : Monotone x) (w z : ℝ) (j : ℤ) :
    z ∈ pairCell x w j ↔ (x (j+1) ≤ z ∧ z < x j+w) ∧ ¬ block x w 2 z := by
  simp only [pairCell,mem_Ico,max_le_iff,lt_min_iff,block_ends hx]
  norm_num only [Nat.cast_ofNat]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    refine ⟨⟨h₁,h₃⟩,?_⟩
    rintro ⟨b,hb,hb'⟩
    by_cases h : b ≤ j-1
    · linarith [hx h]
    · linarith [hx (show j+2 ≤ b+2 by omega)]
  · rintro ⟨⟨h₁,h₂⟩,no⟩
    refine ⟨⟨h₁,?_⟩,h₂,?_⟩
    · by_contra! h
      exact no ⟨j-1,by simpa only [show j-1+2=j+1 by omega] using h₁,h⟩
    · by_contra! h
      exact no ⟨j,h,h₂⟩

private theorem pair_incident {x : ℤ → ℝ} (hx : Monotone x) (w z : ℝ) (i : ℤ) :
    z ∈ pairCell x w (i-1) ∪ pairCell x w i ↔
      z ∈ Ico (x i) (x i+w) ∧ block x w 1 z ∧ ¬ block x w 2 z := by
  rw [mem_union, pair_iff hx, pair_iff hx,block_ends hx 1]
  simp only [Int.sub_add_cancel,Nat.cast_one,mem_Ico]
  constructor
  · rintro (⟨⟨h₁,h₂⟩,no⟩|⟨⟨h₁,h₂⟩,no⟩)
    · exact ⟨⟨h₁,by linarith [hx (show i-1 ≤ i by omega)]⟩,
        ⟨i-1,by simpa using h₁,h₂⟩,no⟩
    · exact ⟨⟨(hx (show i ≤ i+1 by omega)).trans h₁,h₂⟩,⟨i,h₁,h₂⟩,no⟩
  · rintro ⟨⟨hin,hin'⟩,⟨j,hj,hj'⟩,no⟩
    have hleft : i-1 ≤ j := by
      by_contra! h
      apply no
      apply (block_ends hx 2 w z).mpr
      exact ⟨j,(hx (show j+(2:ℕ) ≤ i by omega)).trans hin,hj'⟩
    have hright : j ≤ i := by
      by_contra! h
      apply no
      apply (block_ends hx 2 w z).mpr
      exact ⟨i,(hx (show i+(2:ℕ) ≤ j+1 by omega)).trans hj,hin'⟩
    have h : j=i-1 ∨ j=i := by omega
    rcases h with rfl|rfl
    · exact Or.inl ⟨⟨hin,hj'⟩,no⟩
    · exact Or.inr ⟨⟨hj,hj'⟩,no⟩

private theorem pair_disjoint (x : ℤ → ℝ) (w : ℝ) (i : ℤ) :
    Disjoint (pairCell x w (i-1)) (pairCell x w i) := by
  rw [Set.disjoint_left]
  rintro z hl hr
  have h₁ := lt_of_lt_of_le hl.2 (min_le_right _ _)
  have h₂ := le_trans (le_max_left _ _) hr.1
  rw [show i-1+2=i+1 by omega] at h₁
  exact (not_lt_of_ge h₂) h₁

private theorem block_shift_one {x : ℤ → ℝ} {n : ℤ} (hx : Monotone x)
    (hp : ∀ j, x (j+n)=x j+1) (k : ℕ) (w y : ℝ) :
    block x w k (y+1) ↔ block x w k y := by
  rw [block_ends hx,block_ends hx]
  constructor
  · rintro ⟨j,h₁,h₂⟩
    refine ⟨j-n,?_,?_⟩
    · have e := hp (j-n+k)
      rw [show j-n+k+n=j+k by omega] at e
      linarith
    · have e := hp (j-n)
      rw [sub_add_cancel] at e
      linarith
  · rintro ⟨j,h₁,h₂⟩
    refine ⟨j+n,?_,?_⟩
    · rw [show j+n+k=(j+k)+n by omega,hp]; linarith
    · rw [hp]; linarith

/-- Exact identity for every deletion. The two clipped interval lengths hold
for arbitrary overlap depth and need no optimality hypotheses. -/
theorem circle_loss_pair_sum {x : ℤ → ℝ} {n : ℕ} (hn : 0<n) (hx : Monotone x)
    (hp : ∀ j, x (j+n)=x j+1) (ha : ∀ j:ℕ, j<n → x (j:ℤ) ∈ RealCircle.chart)
    {w : ℝ} (hw : w ≤ 1) {i : ℕ} (hi : i<n) :
    volume.real (RealCircle.lossSet n (fun j : ℕ => x j) w i) =
      pairLength x w ((i:ℤ)-1) + pairLength x w i := by
  let U := pairCell x w ((i:ℤ)-1) ∪ pairCell x w i
  let S := (fun t : ℝ => x i+t) ⁻¹' U
  have sub : S ⊆ RealCircle.chart := by
    intro t ht
    have h := ((pair_incident hx w (x i+t) i).mp ht).1
    constructor <;> linarith [h.1,h.2]
  have E : RealCircle.lossSet n (fun j : ℕ => x j) w i =
      RealCircle.chart ∩ RealCircle.rotate (x i) ⁻¹' S := by
    ext y
    by_cases hy : y ∈ RealCircle.chart
    · let z := x i+RealCircle.rotate (x i) y
      have b (k : ℕ) : block x w k z ↔
          k+1 ≤ (RealCircle.hits n (fun j : ℕ => x j) w y).card := by
        have same : block x w k z ↔ block x w k y := by
          unfold z RealCircle.rotate
          split
          · rw [show x i+(1-x i+y)=y+1 by ring,block_shift_one hx hp]
          · rw [show x i+(-x i+y)=y by ring]
        exact same.trans (block_iff_circle_card hn hx hp ha hy hw k)
      have zin : z ∈ Ico (x i) (x i+w) ↔ RealCircle.rotate (x i) y < w := by
        simp only [mem_Ico,z]
        have he := (RealCircle.rotate_mem (ha i hi) hy).1
        constructor <;> intro hg
        · linarith [hg.2]
        · constructor <;> linarith
      simp only [RealCircle.lossSet,RealCircle.phaseLevel,Set.mem_inter_iff,Set.mem_sdiff,
        Set.mem_ofPred_eq,hy,true_and,RealCircle.mem_hits,hi,Set.mem_preimage]
      change (2 ≤ _ ∧ ¬3 ≤ _) ∧ _ ↔ z ∈ U
      rw [show z ∈ U ↔ _ from pair_incident hx w z i,zin,b 1,b 2]
      tauto
    · simp [RealCircle.lossSet,RealCircle.phaseLevel, hy]
  change (volume (RealCircle.lossSet n _ w i)).toReal = _
  rw [E,RealCircle.volume_preimage_rotate S (ha i hi),inter_eq_right.mpr sub]
  change (volume ((fun t : ℝ => x i+t) ⁻¹' U)).toReal = _
  rw [measure_preimage_add]
  change volume.real (pairCell x w ((i:ℤ)-1) ∪ pairCell x w i) = _
  rw [measureReal_union (pair_disjoint x w i) measurableSet_Ico
        (show volume (pairCell x w ((i:ℤ)-1)) ≠ ⊤ from measure_Ico_lt_top.ne)
        (show volume (pairCell x w i) ≠ ⊤ from measure_Ico_lt_top.ne)]
  simp only [pairCell,Real.volume_real_Ico,pairLength]


/-- On a depth-one/two band the exclusive pair has the full overlap length. -/
theorem pairLength_short {x : ℤ → ℝ} {w : ℝ}
    (one : ∀ j, x (j+1) - x j ≤ w) (two : ∀ j, w ≤ x (j+2) - x j) (j : ℤ) :
    pairLength x w j = w - (x (j+1) - x j) := by
  have a := two (j-1)
  rw [show j-1+2=j+1 by omega] at a
  unfold pairLength
  rw [max_eq_left (by linarith : x (j-1)+w ≤ x (j+1)),
    min_eq_left (by linarith [two j] : x j+w ≤ x (j+2)),
    max_eq_left (by linarith [one j])]
  ring

/-- On a depth-two/three band the previous end and the next start bound
the exclusive pair on its left and right, respectively. -/
theorem pairLength_middle {x : ℤ → ℝ} {w : ℝ}
    (two : ∀ j, x (j+2) - x j ≤ w) (three : ∀ j, w ≤ x (j+3) - x j) (j : ℤ) :
    pairLength x w j = x (j+2) - x (j-1) - w := by
  have a := two (j-1)
  have b := three (j-1)
  rw [show j-1+2=j+1 by omega] at a
  rw [show j-1+3=j+2 by omega] at b
  unfold pairLength
  rw [max_eq_right (by linarith : x (j+1) ≤ x (j-1)+w),
    min_eq_right (by linarith [two j] : x (j+2) ≤ x j+w),
    max_eq_left (by linarith)]
  ring

#print axioms circle_loss_pair_sum
#print axioms pairLength_short
#print axioms pairLength_middle

end
end DoubleHits.RealSpacing

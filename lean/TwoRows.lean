import Std

namespace TwoRows

/-- The labels keep visits distinct even when their phases coincide. -/
inductive Visit where
  | regular (i : Int)
  | staggered (i : Int)
  deriving DecidableEq

/-- Unit of length = event width / m. The set of points hit is half-open. -/
def hit (m t : Int) : Visit → Prop
  | .regular i => 0 ≤ i ∧ i < m ∧ i*m ≤ t ∧ t < i*m+m
  | .staggered i => 0 ≤ i ∧ i ≤ m ∧ i*(m-1) ≤ t ∧ t < i*(m-1)+m

def success (m t : Int) (lost : Visit) : Prop :=
  ∃ a b : Visit, hit m t a ∧ hit m t b ∧ a ≠ b ∧ a ≠ lost ∧ b ≠ lost

theorem regular_in_cell (m j s i : Int) (hm : 2 ≤ m) (hj : 0 ≤ j) (hj' : j < m)
    (hs : 0 ≤ s) (hs' : s < m) :
    hit m (j*m+s) (.regular i) ↔ i=j := by
  simp only [hit]
  constructor
  · rintro ⟨_,_,h₁,h₂⟩
    by_cases h : i < j
    · have u := Int.mul_nonneg (show 0 ≤ j-i-1 by omega) (show 0 ≤ m by omega)
      grind
    · by_cases g : j < i
      · have u := Int.mul_nonneg (show 0 ≤ i-j-1 by omega) (show 0 ≤ m by omega)
        grind
      · omega
  · intro h
    subst i; grind

/-- There is precisely one cell tick in each regular window where both
    neighboring staggered windows hit. No other staggered window hits this cell. -/
theorem staggered_in_cell (m j s i : Int) (hm : 2 ≤ m) (hj : 0 ≤ j) (hj' : j < m)
    (hs : 0 ≤ s) (hs' : s < m) :
    hit m (j*m+s) (.staggered i) ↔
    (i=j ∧ s ≤ m-1-j) ∨ (i=j+1 ∧ m-1-j ≤ s) := by
  simp only [hit]
  constructor
  · rintro ⟨hi, hi', h₁, h₂⟩
    by_cases lt : i<j
    · have u := Int.mul_nonneg (show 0 ≤ j-i-1 by omega) (show 0 ≤ m-1 by omega)
      grind
    · by_cases gt : j+1<i
      · have u := Int.mul_nonneg (show 0 ≤ i-j-2 by omega) (show 0 ≤ m-1 by omega)
        grind
      · have h : i=j ∨ i=j+1 := by omega
        rcases h with h | h <;> subst i <;> grind
  · rintro (⟨eq,le⟩ | ⟨eq,le⟩) <;> subst i <;> grind

theorem loss_regular (m j s i : Int) (hm : 2 ≤ m) (hj : 0 ≤ j) (hj' : j<m)
    (hs : 0 ≤ s) (hs' : s<m) :
    success m (j*m+s) (.regular i) ↔ j ≠ i ∨ s=m-1-j := by
  have reg := fun i => regular_in_cell m j s i hm hj hj' hs hs'
  have stag := fun i => staggered_in_cell m j s i hm hj hj' hs hs'
  constructor
  · rintro ⟨a,b,ha,hb,ne,hna,hnb⟩
    cases a <;> cases b <;> simp_all <;> grind
  · rintro (h | eq)
    · by_cases left : s ≤ m-1-j
      · exact ⟨.regular j,.staggered j,(reg _).2 rfl,
          (stag _).2 (.inl ⟨rfl,left⟩),by simp,by simpa using h,by simp⟩
      · exact ⟨.regular j,.staggered (j+1),(reg _).2 rfl,
          (stag _).2 (.inr ⟨rfl,by omega⟩),by simp,by simpa using h,by simp⟩
    · exact ⟨.staggered j,.staggered (j+1),(stag _).2 (.inl ⟨rfl,by omega⟩),
        (stag _).2 (.inr ⟨rfl,by omega⟩),by simp; omega,by simp,by simp⟩

theorem loss_staggered (m j s i : Int) (hm : 2 ≤ m) (hj : 0 ≤ j) (hj' : j<m)
    (hs : 0 ≤ s) (hs' : s<m) :
    success m (j*m+s) (.staggered i) ↔
      (i ≠ j ∧ s ≤ m-1-j) ∨ (i ≠ j+1 ∧ m-1-j ≤ s) := by
  have reg := fun i => regular_in_cell m j s i hm hj hj' hs hs'
  have stag := fun i => staggered_in_cell m j s i hm hj hj' hs hs'
  constructor
  · rintro ⟨a,b,ha,hb,ne,hna,hnb⟩
    cases a <;> cases b <;> simp_all <;> grind
  · rintro (⟨ne,le⟩ | ⟨ne,ge⟩)
    · exact ⟨.regular j,.staggered j,(reg _).2 rfl,
        (stag _).2 (.inl ⟨rfl,le⟩),by simp,by simp,by simpa using Ne.symm ne⟩
    · exact ⟨.regular j,.staggered (j+1),(reg _).2 rfl,
        (stag _).2 (.inr ⟨rfl,ge⟩),by simp,by simp,by simpa using Ne.symm ne⟩

#print axioms regular_in_cell
#print axioms staggered_in_cell
#print axioms loss_regular
#print axioms loss_staggered
end TwoRows

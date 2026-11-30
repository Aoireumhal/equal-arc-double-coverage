import EqualityGaps

/-! The exact two-cover condition at the short boundary, and separation
of coincident pairs below it. All indices refer to the cyclic sorted lift. -/
namespace DoubleHits.RealSpacing
noncomputable section

def noSolo (x : ℤ → ℝ) (w : ℝ) : Prop :=
  ∀ i, min (x i+w) (x (i+1)) ≤ max (x i) (x (i-1)+w)

def paired (x : ℤ → ℝ) (w : ℝ) : Prop :=
  ∀ i, (gap x i=0 ∧ w≤gap x (i+1)) ∨ (w≤gap x i ∧ gap x (i+1)=0)

private theorem local_noSolo {x : ℤ → ℝ} {w : ℝ} (hx : Monotone x) (hw : 0<w) :
    noSolo x w ↔ ∀ i, gap x i=0 ∨ gap x (i+1)=0 ∨ gap x i+gap x (i+1)≤w := by
  have h (i : ℤ) : (min (x (i+1)+w) (x (i+1+1)) ≤ max (x (i+1)) (x i+w)) ↔
        gap x i=0 ∨ gap x (i+1)=0 ∨ gap x i+gap x (i+1)≤w := by
    simp only [min_le_iff, le_max_iff, gap]
    have h1 := hx (show i ≤ i+1 by omega)
    have h2 := hx (show i+1 ≤ i+1+1 by omega)
    constructor
    · rintro ((h|h)|(h|h))
      · linarith
      · right; left; linarith
      · left; linarith
      · right; right; linarith
    · rintro (h|h|h)
      · right; left; linarith
      · left; right; linarith
      · right; right; linarith
  constructor
  · intro hh i; apply (h i).mp; simpa only [show i+1-1=i by ring] using hh (i+1)
  · intro hh i; simpa only [show i-1+1=i by ring] using (h (i-1)).mpr (hh (i-1))

private theorem sum_gaps (x : ℤ → ℝ) (i : ℤ) :
    gap x i + gap x (i+1) = x (i+2)-x i := by
  simp only [gap,show i+1+1=i+2 by ring]; ring

theorem paired_iff_short {n : ℕ} (hn : 0<n) {x : ℤ → ℝ} (hx : Monotone x)
    (hp : ∀i, x (i+n)=x i+1) {w : ℝ} (hw : 0<w) (hs : (n:ℝ)*w<2) :
    (noSolo x w ∧ ∀i, w≤x (i+2)-x i) ↔ paired x w := by
  rw [local_noSolo hx hw]
  constructor
  · rintro ⟨single,cap⟩
    have hasZero : ∃i, gap x i=0 := by
      by_contra! pos
      have eq (i : ℤ) : x (i+2)-x i=w := le_antisymm
        (sum_gaps x i ▸ (((single i).resolve_left (pos i)).resolve_left (pos (i+1)))) (cap i)
      have val := const_span_value hn hp 2 w eq
      have nn : (0:ℝ)<n := by exact_mod_cast hn
      have prod := (eq_div_iff nn.ne').mp val
      norm_num at prod
      linarith
    let P (i : ℤ) := gap x i=0 ∨ w≤gap x i
    have step (i : ℤ) : P i ↔ P (i+1) := by
      have c := cap i; rw [← sum_gaps] at c
      have a : 0≤gap x i := sub_nonneg.mpr (hx (by omega))
      have b : 0≤gap x (i+1) := sub_nonneg.mpr (hx (by omega))
      have loc := single i
      dsimp [P]; constructor <;> rintro (h|h)
      · right; linarith
      · left; rcases loc with h'|h'|h' <;> linarith
      · right; linarith
      · left; rcases loc with h'|h'|h' <;> linarith
    obtain ⟨z,hz⟩ := hasZero
    have all (i : ℤ) : P i := by
      exact i.inductionOn' z (Or.inl hz) (fun j _ ih => (step j).mp ih)
        (fun j _ ih => (step (j-1)).mpr (by simpa using ih))
    intro i
    have c := cap i; rw [← sum_gaps] at c
    rcases all i with h|h
    · left; exact ⟨h,by linarith⟩
    · right; refine ⟨h,?_⟩
      rcases single i with a|a|a
      · linarith
      · exact a
      · have b : 0≤gap x (i+1) := sub_nonneg.mpr (hx (by omega))
        linarith
  · intro h
    constructor
    · intro i; rcases h i with ⟨a,_⟩|⟨_,b⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
    · intro i; rw [← sum_gaps]; rcases h i with ⟨a,b⟩|⟨a,b⟩ <;> linarith

theorem two_tiling_at_mean {n : ℕ} (hn : 0<n) {x : ℤ → ℝ} (hx : Monotone x)
    (hp : ∀i, x (i+n)=x i+1) {w : ℝ} (hw : 0<w) (he : (n:ℝ)*w=2) :
    (noSolo x w ∧ ∀i, w≤x (i+2)-x i) ↔ ∀i, x (i+2)-x i=w := by
  rw [local_noSolo hx hw]
  constructor
  · rintro ⟨_,cap⟩ i
    have rev (j : ℤ) : x (j+(-2))-x j ≤ -w := by
      have h := cap (j-2); rw [show j-2+2=j by ring] at h
      change x (j-2)-x j≤ -w; linarith
    have h := span_eq_of_upper_at_mean hn hp (-2) (c:= -w) (by push_cast; linarith) rev (i+2)
    rw [show i+2+(-2)=i by ring] at h
    linarith
  · intro h
    exact ⟨fun i => Or.inr (Or.inr ((sum_gaps x i).trans (h i)).le),fun i => (h i).ge⟩

end
end DoubleHits.RealSpacing

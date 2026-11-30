import EqualityBands

/-! Actual deletion lengths at the middle affine bound for arbitrary cycle size.
With even cycle size the adjacent-pair lengths may alternate. -/
namespace DoubleHits.RealSpacing
open Function MeasureTheory
noncomputable section

def threeSpan (x : ℤ → ℝ) (i : ℤ) : ℝ := x (i+3)-x i

private theorem pair_period {n : ℕ} {x : ℤ → ℝ} (hp : ∀i,x (i+n)=x i+1) (w : ℝ) :
    Periodic (pairLength x w) (n:ℤ) := by
  intro i
  simp only [pairLength,show i+(n:ℤ)+2=i+2+n by ring,
    show i+(n:ℤ)+1=i+1+n by ring,show i+(n:ℤ)-1=i-1+n by ring,hp]
  rw [show x i+1+w=x i+w+1 by ring,show x (i-1)+1+w=x (i-1)+w+1 by ring,
    min_add_add_right,max_add_add_right,add_sub_add_right_eq_sub]

/-- The adjacent-pair length may alternate even if the deletion losses are
all equal. No coverage-band or parity assumption is used in this equivalence. -/
theorem equalLoss_iff_pair_periodic {n : ℕ} {x : ℤ → ℝ} {w : ℝ}
    (hn : 0<n) (hx : Monotone x) (hp : ∀i,x (i+n)=x i+1)
    (ha : ∀i:ℕ,i<n → x i∈RealCircle.chart) (hw : w≤1) :
    RealCircle.equalLoss n (fun i:ℕ => x i) w ↔ Periodic (pairLength x w) 2 := by
  let e := pairLength x w
  let s (i:ℤ) := e (i-1)+e i
  have pe : Periodic e (n:ℤ) := pair_period hp w
  have ps : Periodic s (n:ℤ) := fun i => by
    simp only [s,show i+(n:ℤ)-1=i-1+n by ring,pe _]
  have form (i : ℕ) (hi : i<n) : volume.real (RealCircle.lossSet n (fun j:ℕ => x j) w i)=s i :=
    circle_loss_pair_sum hn hx hp ha hw hi
  constructor
  · intro h i
    have constant (j : ℤ) : s j=s 0 := finite_to_period hn ps
      (fun l hl => (form l hl).symm.trans ((h l hl 0 hn).trans (form 0 hn))) j
    have c := (constant (i+1)).trans (constant (i+2)).symm
    simp only [s,show i+1-1=i by ring,show i+2-1=i+1 by ring] at c
    change e (i+2)=e i
    linarith
  · intro h i hi j hj
    have p1 : Periodic s 1 := by
      intro l
      have per : e (l+1)=e (l-1) := by simpa only [show l-1+2=l+1 by ring] using h (l-1)
      simp only [s,add_sub_cancel_right,per,add_comm]
    have c (l:ℤ) : s l=s 0 := by simpa using p1.int_mul_eq l
    exact (form i hi).trans ((c i).trans ((c j).symm.trans (form j hj).symm))

theorem middle_pair_iff {x : ℤ → ℝ} {w : ℝ}
    (two : ∀i,x (i+2)-x i≤w) (three : ∀i,w≤x (i+3)-x i) :
    Periodic (pairLength x w) 2 ↔ Periodic (threeSpan x) 2 := by
  have form (i:ℤ) : pairLength x w i=threeSpan x (i-1)-w := by
    rw [pairLength_middle two three]
    simp only [threeSpan,show i-1+3=i+2 by ring]
  constructor
  · intro h i
    have z := h (i+1)
    simp only [form,show i+1+2-1=i+2 by ring,show i+1-1=i by ring] at z
    linarith
  · intro h i
    rw [form,form,show i+2-1=i-1+2 by ring,h (i-1)]

/-- Above six labels there is no exceptional zero-depth equality case.
The statement covers the entire closed middle segment 2 ≤ nw ≤ 3, including
its transition widths, since its equivalence already holds for every w. -/
theorem middle_classification {n : ℕ} {x : ℤ → ℝ} {w : ℝ} (hn : 7≤n)
    (hx : Monotone x) (hp : ∀i,x (i+n)=x i+1) (ha : ∀i:ℕ,i<n → x i∈RealCircle.chart)
    (hw : 0≤w) (hw1 : w≤1) :
    (∀i<n, 2*w+1-6/(n:ℝ) ≤ volume.real (RealCircle.survives n (fun j:ℕ => x j) w i)) ↔
    (∀i,x (i+2)-x i≤w) ∧ (∀i,w≤x (i+3)-x i) ∧ Periodic (threeSpan x) 2 := by
  rw [RealCircle.equality_C_iff (by omega) ha hw hw1 (Or.inl hn),
    RealCircle.depthBand_spacings (by omega) hx hp ha hw1 1,
    equalLoss_iff_pair_periodic (by omega) hx hp ha hw1]
  simp only [Nat.cast_one,show ∀i:ℤ,i+1+1=i+2 by intro;ring]
  constructor
  · rintro ⟨⟨two,three⟩,p⟩
    exact ⟨two,three,(middle_pair_iff two three).mp p⟩
  · rintro ⟨two,three,p⟩
    exact ⟨⟨two,three⟩,(middle_pair_iff two three).mpr p⟩

/-- Alternation of the three-step spacings implies six-periodicity of the
single gaps by subtracting three consecutive translated relations. -/
theorem six_period_of_middle {x : ℤ → ℝ} (h : Periodic (threeSpan x) 2) :
    Periodic (gap x) 6 := by
  intro i
  have a := h i
  have b := h (i+1)
  have c := h (i+2)
  simp only [threeSpan] at a b c
  unfold gap
  ring_nf at a b c ⊢
  linarith


/-- The alternation of triple spacings is also equivalent to period three
of the two-step spacings. This permits a six-gap repeating pattern. -/
theorem middle_iff_twoSpan_period_three (x : ℤ → ℝ) :
    Periodic (threeSpan x) 2 ↔ Periodic (fun i : ℤ => x (i+2)-x i) 3 := by
  constructor <;> intro h i <;> have h' := h i <;> dsimp only [threeSpan] at * <;>
    ring_nf at h' ⊢ <;> linarith

private theorem gap_two_of_gcd {n : ℕ} {x : ℤ → ℝ}
    (hp : ∀i,x (i+n)=x i+1) (hgcd : Nat.gcd n 6=2) (h : Periodic (threeSpan x) 2) :
    Periodic (gap x) 2 := by
  have p := ((gap_period hp).int_mul (Nat.gcdA n 6)).add_period
    ((six_period_of_middle h).int_mul (Nat.gcdB n 6))
  have eq := Nat.gcd_eq_gcd_ab n 6
  rw [hgcd] at eq
  push_cast at eq
  simp only [Int.cast_id] at p
  have target : Nat.gcdA n 6 * (n:ℤ) + Nat.gcdB n 6 * 6 = 2 := by
    rw [mul_comm (Nat.gcdA n 6) _,mul_comm (Nat.gcdB n 6) _]
    exact eq.symm
  rwa [target] at p

theorem two_span_of_gap_two {n : ℕ} {x : ℤ → ℝ} (hn : 0<n)
    (hp : ∀i,x (i+n)=x i+1) (h : Periodic (gap x) 2) (i : ℤ) :
    x (i+2)-x i=2/(n:ℝ) := by
  let s (j:ℤ) := x (j+2)-x j
  have per : Periodic s 1 := by
    intro j
    have hj := h j
    dsimp only [s,gap] at *
    ring_nf at hj ⊢
    linarith
  have constant (j : ℤ) : x (j+2)-x j=s 0 := by simpa using per.int_mul_eq j
  have val := const_span_value hn hp 2 (s 0) constant
  simpa using (constant i).trans val

/-- In particular, for n=8,10,14,... every middle-branch optimum has two
alternating gaps, of sum 2/n, with both gaps at least w-2/n. -/
theorem middle_alternating_iff {n : ℕ} {x : ℤ → ℝ} {w : ℝ}
    (hn : 7≤n) (hgcd : Nat.gcd n 6=2)
    (hx : Monotone x) (hp : ∀i,x (i+n)=x i+1) (ha : ∀i:ℕ,i<n → x i∈RealCircle.chart)
    (hw : 0≤w) (hw1 : w≤1) (low : 2/(n:ℝ)≤w) :
    (∀i<n, 2*w+1-6/(n:ℝ) ≤ volume.real (RealCircle.survives n (fun j:ℕ => x j) w i)) ↔
      Periodic (gap x) 2 ∧ ∀i, w-2/(n:ℝ)≤gap x i := by
  rw [middle_classification hn hx hp ha hw hw1]
  have triple (p : Periodic (gap x) 2) (i : ℤ) :
      x (i+3)-x i=gap x i+2/(n:ℝ) := by
    have h := two_span_of_gap_two (by omega) hp p (i+1)
    rw [show i+1+2=i+3 by ring] at h
    unfold gap
    linarith
  constructor
  · rintro ⟨_,upper,alt⟩
    have p := gap_two_of_gcd hp hgcd alt
    exact ⟨p,fun i => by linarith [triple p i,upper i]⟩
  · rintro ⟨p,lo⟩
    refine ⟨fun i => (two_span_of_gap_two (by omega) hp p i).trans_le low,
      fun i => by linarith [triple p i,lo i],?_⟩
    intro i
    simp only [threeSpan,triple p,p _]

#print axioms equalLoss_iff_pair_periodic
#print axioms middle_classification
#print axioms six_period_of_middle
#print axioms middle_alternating_iff
end
end DoubleHits.RealSpacing

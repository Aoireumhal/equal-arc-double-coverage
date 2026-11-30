import Std

/-!
Lengths in this module are multiplied by n: the circle has length n,
one window has length z=n*w, and the guaranteed covered length is x=n*R.
All endpoint-cell lengths may be rational. The affine inequalities use
only ordered-field arithmetic. The geometric interval ordering and the
construction of the schedules from their start points are proved in the manuscript.
-/
namespace DoubleHits

def pairLine (m z : Rat) := (m-1)*z
def chainLine (m z : Rat) := ((m*m-m+1)*z)/m
def spreadShort (n z : Rat) := (n-2)*(z-1)
def spreadMiddle (n z : Rat) := n-6+2*z

def oddValue (m z : Rat) :=
  let n := 2*m+1
  if z ≤ 2 then max (chainLine m z) (spreadShort n z)
  else min n (spreadMiddle n z)

def evenValue (m z : Rat) := min (2*m) (min (pairLine m z) (spreadMiddle (2*m) z))

/-- Total mass, double and triple coverage, and averaging all cancellation losses. -/
structure Coverage (n z d t x : Rat) : Prop where
  nonnegTriple : 0 ≤ t
  doubleCap : d ≤ n
  totalCap : x ≤ n
  mass : 2*d+t ≤ n*z
  eraseAll : n*x ≤ n*d-2*(d-t)

/-- If single coverage fills the circle, all phases cost at least one hit. -/
def Full (n z d t : Rat) : Prop := n+d+t ≤ n*z

/-- Cutting in a gap, the m even-ranked windows cover the double region.
    They count each exact-double loss once. -/
structure Gap (m z d t x : Rat) : Prop where
  coverEven : d ≤ m*z
  eraseEven : m*x ≤ (m-1)*d+t

private theorem leMaxR (a b : Rat) : b ≤ max a b := by grind
private theorem leMaxL (a b : Rat) : a ≤ max a b := by grind
private theorem leMin {a b c : Rat} (h : a ≤ b ∧ a ≤ c) : a ≤ min b c := by grind

private theorem div_bound (u a b : Rat) (h : 0<b) (le : b*u ≤ a) : u ≤ a/b := by
  have id := Rat.div_mul_cancel (a:=a) (Rat.ne_of_gt h)
  apply Rat.le_of_mul_le_mul_right (c:=b) _ h
  grind

theorem covered_bounds {n z d t x : Rat} (hn : 4≤n)
    (h : Coverage n z d t x) (full : Full n z d t) :
    x ≤ spreadShort n z ∧ x ≤ spreadMiddle n z := by
  obtain ⟨h₀,h₁,_,_,ha⟩ := h
  unfold Full at full
  have hD : d ≤ n*(z-1) := by grind
  have c : 0 ≤ n-4 := by grind
  have lo := Rat.mul_le_mul_of_nonneg_left hD c
  have hi := Rat.mul_le_mul_of_nonneg_left h₁ c
  unfold spreadShort spreadMiddle
  constructor <;> apply Rat.le_of_mul_le_mul_left (c:=n) _ (by grind) <;> grind

theorem odd_gap_short {m z d t x : Rat} (hm : 3≤m)
    (h : Coverage (2*m+1) z d t x) (g : Gap m z d t x) : x ≤ chainLine m z := by
  have mass := h.mass
  obtain ⟨cap,erase⟩ := g
  have b := Rat.mul_le_mul_of_nonneg_left cap (show 0≤m-3 by grind)
  exact div_bound _ _ _ (by grind) (by grind)

theorem five_gap {z d t x : Rat} (g : Gap 2 z d t x) (median : t ≤ z) :
    x ≤ chainLine 2 z := by
  obtain ⟨cap,erase⟩ := g
  exact div_bound _ _ _ (by decide) (by grind)

/-- The two affine bounds from averaging every deletion, for any n ≥ 6. -/
theorem six_or_more {n z d t x : Rat} (hn : 6≤n) (h : Coverage n z d t x) :
    2*x ≤ (n-2)*z ∧ x ≤ spreadMiddle n z := by
  obtain ⟨h₀,h₁,_,mass,erase⟩ := h
  have coeff : 0 ≤ n-6 := by grind
  have a := Rat.mul_le_mul_of_nonneg_left (show 2*d ≤ n*z by grind) coeff
  have b := Rat.mul_le_mul_of_nonneg_left h₁ coeff
  unfold spreadMiddle
  constructor <;> apply Rat.le_of_mul_le_mul_left (c:=n) _ (by grind) <;> grind

theorem odd_upper {m z d t x : Rat} (hm : 3≤m) (h : Coverage (2*m+1) z d t x)
    (cases : Full (2*m+1) z d t ∨ Gap m z d t x) : x ≤ oddValue m z := by
  unfold oddValue
  split
  · rcases cases with full | gap
    · exact Rat.le_trans (covered_bounds (by grind) h full).1 (leMaxR ..)
    · exact Rat.le_trans (odd_gap_short hm h gap) (leMaxL ..)
  · exact leMin ⟨h.totalCap,(six_or_more (by grind) h).2⟩

theorem five_upper {z d t x : Rat} (h : Coverage 5 z d t x)
    (cases : Full 5 z d t ∨ (Gap 2 z d t x ∧ t ≤ z)) : x ≤ oddValue 2 z := by
  unfold oddValue
  rw [show (2:Rat)*2+1=5 by grind]
  split
  · rcases cases with full | ⟨gap,median⟩
    · exact Rat.le_trans (covered_bounds (by decide) h full).1 (leMaxR ..)
    · exact Rat.le_trans (five_gap gap median) (leMaxL ..)
  · refine leMin ⟨h.totalCap,?_⟩
    rcases cases with full | ⟨gap,median⟩
    · exact (covered_bounds (by decide) h full).2
    · have he := gap.eraseEven
      have hc := gap.coverEven
      unfold spreadMiddle
      grind

theorem even_upper {m z d t x : Rat} (hm : 3≤m) (h : Coverage (2*m) z d t x) :
    x ≤ evenValue m z := by
  obtain ⟨lo,hi⟩ := six_or_more (by grind) h
  exact leMin ⟨h.totalCap,leMin ⟨by unfold pairLine; grind,hi⟩⟩

/-- Four observations: in a gap, the median of any surviving triple covers its whole double region. -/
theorem four_upper {z d t x : Rat} (h : Coverage 4 z d t x)
    (cases : Full 4 z d t ∨ x ≤ z) : x ≤ min 4 (max z (2*z-2)) := by
  refine leMin ⟨h.totalCap,?_⟩
  rcases cases with full | gap
  · have hh := (covered_bounds (by decide) h full).2
    unfold spreadMiddle at hh
    exact Rat.le_trans (show x ≤ 2*z-2 by grind) (leMaxR ..)
  · exact Rat.le_trans gap (leMaxL ..)


/-- In scaled units z=n*w, the odd short-window crossing. -/
def switch (m : Rat) := m*(2*m-1)/(m*m-1)

private theorem den_pos {m : Rat} (hm : 2≤m) : 0 < m*m-1 := by
  have h := Rat.mul_nonneg (show 0≤m-1 by grind) (show 0≤m-1 by grind)
  grind

theorem switch_location {m : Rat} (hm : 2≤m) : 1 ≤ switch m ∧ switch m ≤ 2 := by
  have hd := den_pos hm
  have c : switch m*(m*m-1) = m*(2*m-1) := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have sq := Rat.mul_nonneg (show 0 ≤ m-1 by grind) (show 0 ≤ m by grind)
  constructor <;> apply Rat.le_of_mul_le_mul_right (c:=m*m-1) _ hd <;> grind

theorem switch_rule {m z : Rat} (hm : 2≤m) :
    spreadShort (2*m+1) z ≤ chainLine m z ↔ z ≤ switch m := by
  have hd := den_pos hm
  have a : switch m*(m*m-1) = m*(2*m-1) := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have b : chainLine m z*m = (m*m-m+1)*z := Rat.div_mul_cancel (by grind)
  have eq : (spreadShort (2*m+1) z-chainLine m z)*m = (z-switch m)*(m*m-1) := by
    unfold spreadShort
    grind
  constructor
  · intro h
    have v := Rat.mul_le_mul_of_nonneg_right h (show 0≤m by grind)
    apply Rat.le_of_mul_le_mul_right (c:=m*m-1) _ hd
    grind
  · intro h
    have v := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
    apply Rat.le_of_mul_le_mul_right (c:=m) _ (by grind)
    grind

theorem switch_in_period_units {m w : Rat} (hm : 2≤m) :
    (2*m+1)*w ≤ switch m ↔ w ≤ m*(2*m-1)/((2*m+1)*(m*m-1)) := by
  let n := 2*m+1
  let d := m*m-1
  have hd : 0<d := den_pos hm
  have hn : 0<n := by unfold n; grind
  have hnd := Rat.mul_pos hn hd
  have a : switch m*d = m*(2*m-1) := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have b : m*(2*m-1)/(n*d)*(n*d) = m*(2*m-1) := Rat.div_mul_cancel (Rat.ne_of_gt hnd)
  change n*w ≤ switch m ↔ w ≤ m*(2*m-1)/(n*d)
  constructor
  · intro h
    have v := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
    apply Rat.le_of_mul_le_mul_right (c:=n*d) _ hnd
    grind
  · intro h
    have v := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hnd)
    apply Rat.le_of_mul_le_mul_right (c:=d) _ hd
    grind

/-- For j=1,...,m the overlap of consecutive staggered windows has length z/m,
    and is contained in the j-th tile of the regular row. -/
theorem chain_overlap {m j z : Rat} (hm : 1≤m) (hj : 1≤j) (hj' : j≤m) (hz : 0≤z) :
    let u := z/m
    let l := j*(z-u)
    let r := (j-1)*(z-u)+z
    (j-1)*z ≤ l ∧ r-l=u ∧ r ≤ j*z := by
  let u := z/m
  have hu : u*m=z := Rat.div_mul_cancel (by grind)
  have hpos : 0≤u := by
    apply Rat.le_of_mul_le_mul_right (c:=m) _ (by grind)
    grind
  have a := Rat.mul_le_mul_of_nonneg_right hj' hpos
  have b := Rat.mul_nonneg (show 0≤j-1 by grind) hpos
  change (j-1)*z ≤ j*(z-u) ∧ _ ∧ _
  change (j-1)*z ≤ j*(z-u) ∧ (j-1)*(z-u)+z-j*(z-u)=u ∧ (j-1)*(z-u)+z ≤ j*z
  grind

/-- The double region has length m*z and the largest single loss is z-z/m. -/
theorem chain_attainment {m z : Rat} (hm : 0<m) :
    m*z-(z-z/m) = chainLine m z := by
  have b : chainLine m z*m = (m*m-m+1)*z := Rat.div_mul_cancel (Rat.ne_of_gt hm)
  have a := Rat.div_mul_cancel (a:=z) (Rat.ne_of_gt hm)
  have he : (m*z-(z-z/m))*m=chainLine m z*m := by grind
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c:=m) _ hm <;> grind

theorem pair_attainment (m z : Rat) : m*z-z = pairLine m z := by
  unfold pairLine
  grind

/-- For an equispaced schedule, phases with exactly two hits lose two of n
    deletion choices; every deletion has the same score by rotation. -/
theorem uniform_attainment {n z d t x : Rat} (hn : 0<n)
    (score : n*x=n*d-2*(d-t)) :
    (d=n*(z-1) → t=0 → x=spreadShort n z) ∧
    (d=n → t=n*(z-2) → x=spreadMiddle n z) ∧
    (d=n → t=n → x=n) := by
  unfold spreadShort spreadMiddle
  refine ⟨?_,?_,?_⟩ <;> intro a b <;> rw [a,b] at score <;> apply Rat.le_antisymm <;>
    apply Rat.le_of_mul_le_mul_left (c:=n) _ hn <;> grind


/-! Finite phase cells from the arc endpoints, with original observation labels. -/
def sumOn (xs : List α) (f : α → Rat) := (xs.map f).sum

private theorem sum_congr (xs : List α) (f g : α → Rat) (h : ∀ a, f a = g a) :
    sumOn xs f = sumOn xs g := by
  simp [sumOn, funext h]

private theorem sum_const (xs : List α) (v : Rat) :
    sumOn xs (fun _ => v) = (xs.length:Rat)*v := by
  induction xs with
  | nil => simp [sumOn] <;> grind
  | cons a xs ih =>
    change v + sumOn xs _ = _
    simp only [List.length_cons]
    rw [ih]
    grind

private theorem sum_linear (xs : List α) (f g : α → Rat) (a b : Rat) :
    sumOn xs (fun i => a*f i+b*g i) = a*sumOn xs f + b*sumOn xs g := by
  induction xs with
  | nil => simp [sumOn] <;> grind
  | cons i xs ih =>
    change a*f i+b*g i+sumOn xs _ = a*(f i+sumOn xs f)+b*(g i+sumOn xs g)
    rw [ih]
    grind

private theorem sum_mono (xs : List α) (f g : α → Rat) (h : ∀ i ∈ xs, f i ≤ g i) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => simp [sumOn] <;> grind
  | cons i xs ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    change f i+sumOn xs f ≤ g i+sumOn xs g
    grind

private theorem swap_sums (xs : List α) (ys : List β) (f : α → β → Rat) :
    sumOn xs (fun a => sumOn ys (f a)) = sumOn ys (fun b => sumOn xs (fun a => f a b)) := by
  induction xs with
  | nil => simpa [sumOn] using (sum_const ys 0).symm
  | cons i xs ih =>
    change sumOn ys (f i) + sumOn xs _ = sumOn ys (fun b => f i b + sumOn xs (fun a => f a b))
    rw [ih]
    simpa using (sum_linear ys (f i) (fun b => sumOn xs (fun a => f a b)) 1 1).symm

private theorem sum_indicator (xs : List α) (p : α → Bool) (v : Rat) :
    sumOn xs (fun j => if p j then v else 0) = (xs.countP p:Rat)*v := by
  induction xs with
  | nil => simp [sumOn] <;> grind
  | cons i xs ih =>
    change (if p i then v else 0)+sumOn xs _ = _
    rw [ih, List.countP_cons]
    cases p i <;> simp <;> grind

structure Cell (n : Nat) where
  len : Rat
  active : Fin n → Bool

def hits (c : Cell n) := (List.finRange n).countP c.active
def level (k : Nat) (c : Cell n) : Rat := if k ≤ hits c then c.len else 0
def survives (c : Cell n) (i : Fin n) : Rat :=
  if 2 ≤ hits c - (if c.active i then 1 else 0) then c.len else 0

theorem cell_loss_identity (c : Cell n) :
    sumOn (List.finRange n) (survives c) =
      (n:Rat)*level 2 c-2*(level 2 c-level 3 c) := by
  by_cases low : hits c < 2
  · have hz (i : Fin n) : survives c i = 0 := by
      unfold survives
      have h : ¬2 ≤ hits c-(if c.active i then 1 else 0) := by omega
      simp [h]
    rw [sum_congr _ _ _ hz, sum_const]
    simp [level, show ¬2≤hits c by omega, show ¬3≤hits c by omega] <;> grind
  · by_cases eq : hits c=2
    · have hh (i : Fin n) : survives c i = 1*c.len+(-1)*(if c.active i then c.len else 0) := by
        cases h : c.active i <;> simp [survives,eq,h] <;> grind
      rw [sum_congr _ _ _ hh, sum_linear _ (fun _ => c.len) (fun i => if c.active i then c.len else 0) 1 (-1),
        sum_const, sum_indicator]
      change _ + _*((hits c:Rat)*c.len) = _
      simp [level,eq]
      grind
    · have hh (i : Fin n) : survives c i=c.len := by
        have h : 2 ≤ hits c-(if c.active i then 1 else 0) := by split <;> omega
        simp [survives,h]
      rw [sum_congr _ _ _ hh,sum_const]
      simp [level,show 2≤hits c by omega, show 3≤hits c by omega] <;> grind

/-- Summing the original labelled hit rows proves the adversarial-deletion
    inequality. No assumption of equal losses for different deletions is needed. -/
theorem aggregate_losses (cs : List (Cell n)) (x : Rat)
    (safe : ∀ i : Fin n, x ≤ sumOn cs (fun c => survives c i)) :
    (n:Rat)*x ≤ (n:Rat)*sumOn cs (level 2)-2*(sumOn cs (level 2)-sumOn cs (level 3)) := by
  have lo := sum_mono (List.finRange n) (fun _ => x) (fun i => sumOn cs (fun c => survives c i))
    (fun i _ => safe i)
  rw [sum_const,List.length_finRange,← swap_sums cs _ survives] at lo
  have eq (c : Cell n) : sumOn (List.finRange n) (survives c) = ((n:Rat)-2)*level 2 c+2*level 3 c := by
    rw [cell_loss_identity]
    grind
  rw [sum_congr _ _ _ eq, sum_linear] at lo
  grind

def visit (c : Cell n) (i : Fin n) : Rat := if c.active i then c.len else 0

private theorem mass_sum (cs : List (Cell n)) (z : Rat)
    (window : ∀ i : Fin n, sumOn cs (fun c => visit c i)=z) :
    sumOn cs (fun c => (hits c:Rat)*c.len) = (n:Rat)*z := by
  have row (c : Cell n) : sumOn (List.finRange n) (visit c) = (hits c:Rat)*c.len :=
    sum_indicator _ _ _
  rw [← sum_congr _ _ _ row, swap_sums, sum_congr _ _ _ window, sum_const, List.length_finRange]

private theorem cell_mass {c : Cell n} (hc : 0≤c.len) :
    2*level 2 c+level 3 c ≤ (hits c:Rat)*c.len ∧
    (0 < hits c → c.len+level 2 c+level 3 c ≤ (hits c:Rat)*c.len) := by
  by_cases h : 3≤hits c
  · have cast : (3:Rat)≤(hits c:Rat) := Rat.natCast_le_natCast.mpr h
    have high := Rat.mul_le_mul_of_nonneg_right cast hc
    simp [level,h,show 2≤hits c by omega] <;> grind
  · have small : hits c=0 ∨ hits c=1 ∨ hits c=2 := by omega
    rcases small with h | h | h <;> simp [level,h] <;> grind

theorem coverage_from_cells {n : Nat} (hn : 0<n) (cs : List (Cell n)) (z x : Rat)
    (pos : ∀ c ∈ cs, 0≤c.len) (circ : sumOn cs Cell.len = (n:Rat))
    (window : ∀ i : Fin n, sumOn cs (fun c => visit c i)=z)
    (safe : ∀ i : Fin n, x ≤ sumOn cs (fun c => survives c i)) :
    Coverage (n:Rat) z (sumOn cs (level 2)) (sumOn cs (level 3)) x := by
  have zero : sumOn cs (fun _ => (0:Rat))=0 := by rw [sum_const]; simp
  have mass := mass_sum cs z window
  refine ⟨?_,?_,?_,?_,aggregate_losses cs x safe⟩
  · rw [← zero]
    apply sum_mono
    intro c hc
    simp only [level]
    split <;> grind [pos c hc]
  · rw [← circ]
    apply sum_mono
    intro c hc
    simp only [level]
    split <;> grind [pos c hc]
  · let i : Fin n := ⟨0,hn⟩
    have ub : sumOn cs (fun c => survives c i) ≤ sumOn cs Cell.len := by
      apply sum_mono
      intro c hc
      unfold survives
      split <;> grind [pos c hc]
    exact Rat.le_trans (safe i) (circ ▸ ub)
  · have h := sum_mono cs _ _ fun c hc => (cell_mass (pos c hc)).1
    have eq : sumOn cs (fun c => 2*level 2 c+level 3 c) =
        2*sumOn cs (level 2)+sumOn cs (level 3) := by
      simpa using sum_linear cs (level 2) (level 3) 2 1
    rw [eq,mass] at h
    exact h

theorem full_from_cells {n : Nat} (cs : List (Cell n)) (z : Rat)
    (pos : ∀ c ∈ cs, 0≤c.len) (circ : sumOn cs Cell.len = (n:Rat))
    (window : ∀ i : Fin n, sumOn cs (fun c => visit c i)=z)
    (every : ∀ c ∈ cs, 0<hits c) :
    Full (n:Rat) z (sumOn cs (level 2)) (sumOn cs (level 3)) := by
  have h := sum_mono cs _ _ fun c hc => (cell_mass (pos c hc)).2 (every c hc)
  have a := sum_linear cs (fun c => c.len+level 2 c) (level 3) 1 1
  have b := sum_linear cs Cell.len (level 2) 1 1
  simp at a b
  rw [a,b,circ,mass_sum cs z window] at h
  exact h

/-- Restrict the deletion ledger to a set of labels hitting each exactly-double
    phase once. For a cut-open odd schedule these are the even-ranked labels. -/
private theorem selected_cell_loss {n : Nat} (labels : List (Fin n)) (c : Cell n)
    (once : hits c=2 → labels.countP c.active = 1) :
    sumOn labels (survives c) = ((labels.length:Rat)-1)*level 2 c+level 3 c := by
  by_cases low : hits c<2
  · have h (i : Fin n) : survives c i=0 := by
      simp [survives, show ¬2 ≤ hits c - (if c.active i then 1 else 0) by omega]
    rw [sum_congr _ _ _ h, sum_const]
    simp [level,show ¬2≤hits c by omega,show ¬3≤hits c by omega] <;> grind
  · by_cases eq : hits c=2
    · have h (i : Fin n) : survives c i=1*c.len+(-1)*(if c.active i then c.len else 0) := by
        cases e : c.active i <;> simp [survives,eq,e] <;> grind
      rw [sum_congr _ _ _ h, sum_linear _ (fun _=>c.len) (fun i=>if c.active i then c.len else 0) 1 (-1),
        sum_const,sum_indicator,once eq]
      simp [level,eq] <;> grind
    · have h (i : Fin n) : survives c i=c.len := by
        have good : 2≤hits c - (if c.active i then 1 else 0) := by split <;> omega
        simp [survives,good]
      rw [sum_congr _ _ _ h,sum_const]
      simp [level,show 2≤hits c by omega,show 3≤hits c by omega] <;> grind

/-- The finite combinatorial premises required from the cut-open circle are
    explicit: each multiple-hit cell has a selected label; each exactly-double
    cell has exactly one. Both conclusions of Gap then follow from raw rows. -/
theorem gap_from_cells {n : Nat} (cs : List (Cell n)) (labels : List (Fin n)) (z x : Rat)
    (pos : ∀ c ∈ cs, 0≤c.len)
    (window : ∀ i : Fin n, sumOn cs (fun c => visit c i)=z)
    (safe : ∀ i : Fin n, x ≤ sumOn cs (fun c => survives c i))
    (cover : ∀ c ∈ cs, 2≤hits c → 0<labels.countP c.active)
    (once : ∀ c ∈ cs, hits c=2 → labels.countP c.active=1) :
    Gap (labels.length:Rat) z (sumOn cs (level 2)) (sumOn cs (level 3)) x := by
  constructor
  · have lo := sum_mono cs (level 2) (fun c => sumOn labels (visit c)) (by
      intro c hc
      rw [show sumOn labels (visit c) = (labels.countP c.active:Rat)*c.len from sum_indicator _ _ _]
      by_cases h : 2≤hits c
      · have v : (1:Rat) ≤ (labels.countP c.active:Rat) := Rat.natCast_le_natCast.mpr (cover c hc h)
        have vv := Rat.mul_le_mul_of_nonneg_right v (pos c hc)
        simp [level,h]
        grind
      · simp [level,h]
        exact Rat.mul_nonneg (by grind) (pos c hc))
    rw [swap_sums, sum_congr _ _ _ window,sum_const] at lo
    exact lo
  · have lo := sum_mono labels (fun _=>x) (fun i=>sumOn cs (fun c=>survives c i)) (fun i _=>safe i)
    rw [sum_const,← swap_sums cs _ survives] at lo
    have h := sum_mono cs (fun c=>sumOn labels (survives c))
      (fun c=>((labels.length:Rat)-1)*level 2 c+1*level 3 c) (by
        intro c hc
        rw [selected_cell_loss labels c (once c hc)]
        grind)
    rw [sum_linear] at h
    grind

/-- For three observations, deleting index 0 leaves a success only where index 1 hits. -/
theorem three_upper (cs : List (Cell 3)) (z x : Rat)
    (pos : ∀ c ∈ cs, 0≤c.len) (window : ∀ i : Fin 3, sumOn cs (fun c => visit c i)=z)
    (safe : ∀ i : Fin 3, x ≤ sumOn cs (fun c => survives c i)) : x ≤ z := by
  have lo := sum_mono cs (fun c=>survives c 0) (fun c=>visit c 1) (by
    intro c hc
    have r : List.finRange 3 = [0,1,2] := by decide
    cases h₀ : c.active 0 <;> cases h₁ : c.active 1 <;> cases h₂ : c.active 2 <;>
      simp [survives,visit,hits,r,h₀,h₁,h₂] <;> grind [pos c hc])
  rw [window] at lo
  exact Rat.le_trans (safe 0) lo

theorem two_upper (cs : List (Cell 2)) (x : Rat)
    (safe : ∀ i : Fin 2, x ≤ sumOn cs (fun c => survives c i)) : x ≤ 0 := by
  have zero (c : Cell 2) : survives c 0=0 := by
    have r : List.finRange 2 = [0,1] := by decide
    cases h₀ : c.active 0 <;> cases h₁ : c.active 1 <;>
      simp [survives,hits,r,h₀,h₁]
  have h := safe 0
  rw [sum_congr _ _ _ zero,sum_const] at h
  simpa using h

end DoubleHits

#print axioms DoubleHits.odd_upper
#print axioms DoubleHits.five_upper
#print axioms DoubleHits.even_upper
#print axioms DoubleHits.four_upper
#print axioms DoubleHits.switch_rule
#print axioms DoubleHits.chain_attainment
#print axioms DoubleHits.coverage_from_cells
#print axioms DoubleHits.full_from_cells
#print axioms DoubleHits.gap_from_cells

#print axioms DoubleHits.three_upper
#print axioms DoubleHits.two_upper

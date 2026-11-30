import RealLineModel
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a sorted, cut-open line, odd labels 2j+1 are the regular row
and even labels 2j are the staggered row. All lengths are real. -/
namespace DoubleHits.RealLine

open Set MeasureTheory

private theorem mem_hitR {n i : ℕ} {a : ℕ → ℝ} {w y : ℝ} :
    i ∈ hits n a w y ↔ i<n ∧ a i ≤ y ∧ y<a i+w := by
  classical
  simp [hits, Set.mem_Ico]

private def near (j : ℕ) : Finset ℕ := {2*j, 2*j+1, 2*j+2}

private theorem near_card (j : ℕ) : (near j).card = 3 := by
  simp [near]

/-- Inside the regular window j, only its two flanking odd-ranked windows
and itself can hit. Even when endpoints coincide, half-open conventions
give the assertion at every point. -/
private theorem only_neighbors {m j : ℕ} {a : ℕ → ℝ} {w y : ℝ}
    (hs : Monotone a) (hj : j<m)
    (apart : ∀ k, k+1<m → a (2*k+1)+w ≤ a (2*(k+1)+1))
    (hy : y ∈ Ico (a (2*j+1)) (a (2*j+1)+w)) :
    hits (2*m+1) a w y ⊆ near j := by
  intro i hi
  obtain ⟨hiN,hiL,hiR⟩ := mem_hitR.mp hi
  obtain ⟨hyL,hyR⟩ := hy
  have lower : 2*j ≤ i := by
    by_contra! h
    have jpos : 0 < j := by omega
    have e : j-1+1 = j := by omega
    have sep := apart (j-1) (by omega)
    rw [e] at sep
    have ord := hs (show i ≤ 2*(j-1)+1 by omega)
    linarith
  have upper : i ≤ 2*j+2 := by
    by_contra! h
    have sep := apart j (by omega)
    have ord := hs (show 2*(j+1)+1 ≤ i by omega)
    linarith
  simp only [near, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The triple-covered part of a regular window is exactly one real
half-open interval, specified by the two adjacent staggered starts. -/
theorem triple_window_eq_Ico {m j : ℕ} {a : ℕ → ℝ} {w : ℝ}
    (hs : Monotone a) (hj : j<m)
    (apart : ∀ k, k+1<m → a (2*k+1)+w ≤ a (2*(k+1)+1)) :
    Ico (a (2*j+1)) (a (2*j+1)+w) ∩ level (2*m+1) a w 3 =
      Ico (a (2*(j+1))) (a (2*j)+w) := by
  ext y
  have ordL := hs (show 2*j ≤ 2*j+1 by omega)
  have ordR := hs (show 2*j+1 ≤ 2*(j+1) by omega)
  constructor
  · intro ⟨hy, h3⟩
    change 3 ≤ (hits (2*m+1) a w y).card at h3
    have eq := Finset.eq_of_subset_of_card_le
      (only_neighbors hs hj apart hy) (by simpa only [near_card] using h3)
    have hl : 2*j ∈ hits (2*m+1) a w y := by rw [eq]; simp [near]
    have hr : 2*(j+1) ∈ hits (2*m+1) a w y := by
      rw [eq]; simp [near, Nat.mul_add]
    exact ⟨(mem_hitR.mp hr).2.1, (mem_hitR.mp hl).2.2⟩
  · rintro ⟨hL,hR⟩
    have reg : y ∈ Ico (a (2*j+1)) (a (2*j+1)+w) := ⟨by linarith,by linarith⟩
    refine ⟨reg,?_⟩
    have sub : near j ⊆ hits (2*m+1) a w y := by
      intro i hi
      simp only [near, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact mem_hitR.mpr ⟨by omega,by linarith,hR⟩
      · exact mem_hitR.mpr ⟨by omega,reg.1,reg.2⟩
      · have he : 2*j+2 = 2*(j+1) := by omega
        rw [he]
        exact mem_hitR.mpr ⟨by omega,hL,by linarith⟩
    change 3 ≤ (hits (2*m+1) a w y).card
    simpa only [near_card] using Finset.card_le_card sub

/-- Absence of singly covered points forces coincident pairs at both ends. -/
theorem endpoint_pairs {m : ℕ} {a : ℕ → ℝ} {w : ℝ}
    (hm : 1 ≤ m) (hw : 0<w) (hs : Monotone a)
    (noSingle : ∀ y, (hits (2*m+1) a w y).card ≠ 1) :
    a 1 = a 0 ∧ a (2*(m-1)+1) = a (2*m) := by
  constructor
  · apply le_antisymm _ (hs (by omega))
    by_contra! h
    have he : hits (2*m+1) a w (a 0) = {0} := by
      ext i
      constructor
      · intro hi
        have start := (mem_hitR.mp hi).2.1
        simp only [Finset.mem_singleton]
        by_contra! ne
        have ord := hs (show 1 ≤ i by omega)
        linarith
      · intro hi
        simp only [Finset.mem_singleton] at hi
        subst i
        exact mem_hitR.mpr ⟨by omega,le_rfl,by linarith⟩
    exact noSingle _ (by rw [he]; simp)
  · apply le_antisymm (hs (by omega))
    by_contra! h
    let k := 2*(m-1)+1
    let y := max (a (2*m)) (a k+w)
    have gap : a k < a (2*m) := h
    have hyL : a (2*m) ≤ y := le_max_left _ _
    have hyP : a k+w ≤ y := le_max_right _ _
    have hyR : y < a (2*m)+w := max_lt (by linarith) (by linarith)
    have he : hits (2*m+1) a w y = {2*m} := by
      ext i
      constructor
      · intro hi
        obtain ⟨hn,_,hr⟩ := mem_hitR.mp hi
        simp only [Finset.mem_singleton]
        by_contra! ne
        have ord := hs (show i≤k by dsimp [k]; omega)
        linarith
      · intro hi
        simp only [Finset.mem_singleton] at hi
        subst i
        exact mem_hitR.mpr ⟨by omega,hyL,hyR⟩
    exact noSingle _ (by rw [he]; simp)

/-- Complete recovery of both rows (up to translation) from the actual
triple-overlap lengths, separation of the regulars, and no single coverage. -/
theorem sorted_starts_rigidity {m : ℕ} {a : ℕ → ℝ} {w : ℝ}
    (hm : 2 ≤ m) (hw : 0<w) (hs : Monotone a)
    (noSingle : ∀ y, (hits (2*m+1) a w y).card ≠ 1)
    (apart : ∀ k, k+1<m → a (2*k+1)+w ≤ a (2*(k+1)+1))
    (triple : ∀ j, j<m →
      volume.real (Ico (a (2*j+1)) (a (2*j+1)+w) ∩ level (2*m+1) a w 3) =
        w / (m:ℝ)) :
    (∀ j, j ≤ m → a (2*j) = a 0 + (j:ℝ)*(w-w/(m:ℝ))) ∧
    (∀ j, j < m → a (2*j+1) = a 0 + (j:ℝ)*w) := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have share : 0 < w/(m:ℝ) := div_pos hw hmR
  have step (j : ℕ) (hj : j<m) : a (2*(j+1)) = a (2*j)+(w-w/(m:ℝ)) := by
    have h := triple j hj
    rw [triple_window_eq_Ico hs hj apart,Real.volume_real_Ico] at h
    rcases le_total 0 (a (2*j)+w-a (2*(j+1))) with hl | hr
    · rw [max_eq_left hl] at h
      linarith
    · rw [max_eq_right hr] at h
      linarith
  have stag (j : ℕ) (hj : j≤m) : a (2*j) = a 0 + (j:ℝ)*(w-w/(m:ℝ)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [step j (by omega),ih (by omega),Nat.cast_succ]
      ring
  obtain ⟨left,right⟩ := endpoint_pairs (by omega : 1≤m) hw hs noSingle
  let drift (i : ℕ) := a (2*i+1)-(i:ℝ)*w
  have nxt (i : ℕ) (hi : i+1<m) : drift i ≤ drift (i+1) := by
    have h := apart i hi
    simp only [drift,Nat.cast_add,Nat.cast_one]
    linarith
  have chain (i k : ℕ) (hk : i+k<m) : drift i ≤ drift (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (ih (by omega)).trans (nxt (i+k) (by omega))
  have d0 : drift 0 = a 0 := by simpa [drift] using left
  have castLast : ((m-1:ℕ):ℝ)=(m:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have mul_share : (m:ℝ)*(w/(m:ℝ))=w := by
    rw [mul_comm,div_mul_cancel₀ _ (ne_of_gt hmR)]
  have dlast : drift (m-1) = a 0 := by
    dsimp [drift]
    rw [right,stag m (by omega),castLast]
    linarith only [mul_share]
  refine ⟨stag,?_⟩
  intro j hj
  have low := chain 0 j (by omega)
  have hi := chain j (m-1-j) (by omega)
  rw [Nat.zero_add,d0] at low
  rw [show j+(m-1-j)=m-1 by omega,dlast] at hi
  have eq := le_antisymm hi low
  dsimp [drift] at eq
  linarith
/-- A depth cap of 3 separates the starts three labels apart. -/
private theorem four_apart {n i : ℕ} {a : ℕ → ℝ} {w : ℝ} (hs : Monotone a)
    (hc : ∀ y, (hits n a w y).card ≤ 3) (hi : i+3<n) : a i+w ≤ a (i+3) := by
  by_contra! h
  let f : Finset ℕ := {i,i+1,i+2,i+3}
  have sub : f ⊆ hits n a w (a (i+3)) := by
    intro j hj
    simp only [f,Finset.mem_insert,Finset.mem_singleton] at hj
    have lo : i ≤ j := by omega
    have up : j ≤ i+3 := by omega
    have ord := hs lo
    exact mem_hitR.mpr ⟨by omega,hs up,by linarith⟩
  have card : f.card = 4 := by simp [f]
  have le := Finset.card_le_card sub
  rw [card] at le
  have := hc (a (i+3))
  omega

theorem seven_apart {w : ℝ} (hw : 0<w) {a : ℕ → ℝ} (ha : Monotone a)
    (hs : ∀ y, (hits 7 a w y).card ≠ 1) (hc : ∀ y, (hits 7 a w y).card ≤ 3) :
    ∀ j : ℕ, j+1<3 → a (2*j+1)+w ≤ a (2*(j+1)+1) := by
  obtain ⟨hl,hr⟩ := endpoint_pairs (m:=3) (by decide) hw ha hs
  change a 5 = a 6 at hr
  intro j hj
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · change a 1+w ≤ a 3
    rw [hl]
    exact four_apart ha hc (by decide : 0+3<7)
  · change a 3+w ≤ a 5
    rw [hr]
    exact four_apart ha hc (by decide : 3+3<7)

/-- Separated regular windows cover precisely the multiple-hit region once,
provided single-hit points are absent. Applies in particular to seven windows. -/
theorem selected_multiplicity {m : ℕ} {a : ℕ → ℝ} {w : ℝ}
    (ha : Monotone a) (hs : ∀ y, (hits (2*m+1) a w y).card ≠ 1)
    (apart : ∀ j, j+1<m → a (2*j+1)+w ≤ a (2*(j+1)+1)) (y : ℝ) :
    ((Finset.range m).filter (fun j => 2*j+1 ∈ hits (2*m+1) a w y)).card =
      if 2 ≤ (hits (2*m+1) a w y).card then 1 else 0 := by
  classical
  let f := (Finset.range m).filter (fun j => 2*j+1 ∈ hits (2*m+1) a w y)
  change f.card = _
  have key {i j : ℕ} (hi : i∈f) (hj : j∈f) (hlt : i<j) : False := by
    obtain ⟨_,ht⟩ := Finset.mem_filter.mp hi
    obtain ⟨hb,hu⟩ := Finset.mem_filter.mp hj
    have hjm := Finset.mem_range.mp hb
    have sep := apart i (by omega)
    have ord := ha (show 2*(i+1)+1 ≤ 2*j+1 by omega)
    have low := (mem_hitR.mp hu).2.1
    have high := (mem_hitR.mp ht).2.2
    linarith
  have max_one : f.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    rcases lt_trichotomy i j with h|h|h
    · exact (key hi hj h).elim
    · exact h
    · exact (key hj hi h).elim
  split
  · rename_i hc
    obtain ⟨i,hi,j,hj,hn⟩ := Finset.one_lt_card.mp hc
    have pick {u v : ℕ} (hu : u∈hits (2*m+1) a w y) (hv : v∈hits (2*m+1) a w y)
        (ord : u<v) : f.Nonempty := by
      obtain ⟨_,_,hR⟩ := mem_hitR.mp hu
      obtain ⟨bound,hL,_⟩ := mem_hitR.mp hv
      have hleft := ha (show u ≤ 2*(u/2)+1 by omega)
      have hright := ha (show 2*(u/2)+1 ≤ v by omega)
      refine ⟨u/2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
      exact mem_hitR.mpr ⟨by omega,by linarith,by linarith⟩
    have pos : f.Nonempty := if h : i<j then pick hi hj h else pick hj hi (by omega)
    exact le_antisymm max_one (Finset.one_le_card.mpr pos)
  · rename_i hc
    have h0 : (hits (2*m+1) a w y).card = 0 := by have := hs y; omega
    have he := Finset.card_eq_zero.mp h0
    simp [f,he]

/-- Disjointness of successive regular windows follows from a bound on
the number of active regular labels, by testing their later start point. -/
theorem apart_of_selected_count {m : ℕ} {w : ℝ} {a : ℕ → ℝ} (hw : 0<w)
    (ha : Monotone a)
    (h : ∀ y, ((Finset.range m).filter (fun j => 2*j+1 ∈ hits (2*m+1) a w y)).card ≤ 1) :
    ∀ j, j+1<m → a (2*j+1)+w ≤ a (2*(j+1)+1) := by
  intro j hj
  by_contra! clash
  let y := a (2*(j+1)+1)
  let f := (Finset.range m).filter (fun i => 2*i+1 ∈ hits (2*m+1) a w y)
  have later : j+1 ∈ f := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hj,mem_hits.mpr ⟨by omega,le_rfl,by dsimp [y]; linarith⟩⟩
  have early : j ∈ f := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),mem_hits.mpr
      ⟨by omega,ha (show 2*j+1≤2*(j+1)+1 by omega),clash⟩⟩
  have max_one : f.card ≤ 1 := h y
  have eq := Finset.card_le_one.mp max_one j early (j+1) later
  omega

#print axioms apart_of_selected_count
#print axioms seven_apart
#print axioms selected_multiplicity

#print axioms triple_window_eq_Ico
#print axioms endpoint_pairs
#print axioms sorted_starts_rigidity

end DoubleHits.RealLine

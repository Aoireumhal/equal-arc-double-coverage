import RealRigidity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Sharp bound on the real line, after cutting a gap in a circle of equal arcs. -/
namespace DoubleHits.RealLine
open Set MeasureTheory Finset
open scoped ENNReal
noncomputable section
open Classical

private def atoms (n : ℕ) (a : ℕ → ℝ) (w : ℝ) : Finset (Finset ℕ) :=
  (range n).powerset.filter fun s => s.Nonempty ∧ ∃ y, hits n a w y = s

private def val (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ s ∈ atoms n a w, volume.real ((hits n a w) ⁻¹' {s}) * f s

private def bit (p : Prop) : ℝ := if p then 1 else 0

private theorem mem_atoms {n : ℕ} {a : ℕ → ℝ} {w : ℝ} {s : Finset ℕ} :
    s ∈ atoms n a w ↔ s.Nonempty ∧ ∃ y, hits n a w y = s := by
  simp only [atoms, mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · rintro ⟨hn, y, rfl⟩
    exact ⟨filter_subset _ _, hn, y, rfl⟩

private theorem fiber_finite {n : ℕ} {a : ℕ → ℝ} {w : ℝ} {s : Finset ℕ}
    (hs : s.Nonempty) : volume ((hits n a w) ⁻¹' {s}) ≠ ∞ := by
  obtain ⟨i,hi⟩ := hs
  apply measure_ne_top_of_subset (s := Ico (a i) (a i+w)) _ measure_Ico_lt_top.ne
  intro y hy
  have he : hits n a w y = s := hy
  exact (mem_hits.mp (he ▸ hi : i ∈ hits n a w y)).2

private theorem hits_measurable (n : ℕ) (a : ℕ → ℝ) (w : ℝ) : Measurable (hits n a w) := by
  apply measurable_finset_iff.mpr
  intro i
  apply measurableSet_setOfPred.mp
  by_cases hi : i < n
  · simpa [mem_hits, hi, Set.Ico] using (measurableSet_Ico : MeasurableSet (Ico (a i) (a i+w)))
  · simp [mem_hits, hi]

private theorem val_bit (n : ℕ) (a : ℕ → ℝ) (w : ℝ) (p : Finset ℕ → Prop)
    (hp : ¬ p ∅) :
    val n a w (fun s => bit (p s)) = volume.real {y | p (hits n a w y)} := by
  let t := (atoms n a w).filter p
  have hset : (hits n a w) ⁻¹' (↑t : Set (Finset ℕ)) = {y | p (hits n a w y)} := by
    ext y
    change hits n a w y ∈ t ↔ _
    simp only [t, mem_filter,mem_atoms, Set.mem_ofPred_eq]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_, y, rfl⟩, h⟩⟩
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    exact hp (he ▸ h)
  rw [← hset, ← sum_measureReal_preimage_singleton t
    (fun s _ => (hits_measurable n a w) (measurableSet_singleton s))
    (fun s h => fiber_finite (mem_atoms.mp (mem_filter.mp h).1).1)]
  simp only [val,t, sum_filter, bit, mul_ite, mul_one, mul_zero]

private theorem val_mono {n : ℕ} {a : ℕ → ℝ} {w : ℝ} {f g : Finset ℕ → ℝ}
    (h : ∀ y, f (hits n a w y) ≤ g (hits n a w y)) : val n a w f ≤ val n a w g := by
  apply sum_le_sum
  intro s hs
  obtain ⟨y,rfl⟩ := (mem_atoms.mp hs).2
  exact mul_le_mul_of_nonneg_left (h y) measureReal_nonneg

private theorem val_congr {n : ℕ} {a : ℕ → ℝ} {w : ℝ} {f g : Finset ℕ → ℝ}
    (h : ∀ y, f (hits n a w y) = g (hits n a w y)) : val n a w f = val n a w g :=
  le_antisymm (val_mono (fun y => (h y).le)) (val_mono (fun y => (h y).ge))

private theorem val_add (n a w) (f g : Finset ℕ → ℝ) :
    val n a w (fun s => f s + g s) = val n a w f + val n a w g := by
  simp [val, mul_add, sum_add_distrib]

private theorem val_sub (n a w) (f g : Finset ℕ → ℝ) :
    val n a w (fun s => f s - g s) = val n a w f - val n a w g := by
  simp [val, mul_sub, sum_sub_distrib]

private theorem val_smul (n a w) (r : ℝ) (f : Finset ℕ → ℝ) :
    val n a w (fun s => r * f s) = r * val n a w f := by
  simp only [val, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem val_sum (n a w) (t : Finset ℕ) (f : ℕ → Finset ℕ → ℝ) :
    val n a w (fun s => ∑ i ∈ t, f i s) = ∑ i ∈ t, val n a w (f i) := by
  simp only [val, mul_sum]
  exact sum_comm

private theorem window_val {n i : ℕ} {a : ℕ → ℝ} {w : ℝ} (hw : 0 ≤ w) (hi : i < n) :
    val n a w (fun s => bit (i ∈ s)) = w := by
  rw [val_bit _ _ _ _ (by simp)]
  have he : {y | i ∈ hits n a w y} = Ico (a i) (a i + w) := by ext; simp [hi]
  rw [he, Real.volume_real_Ico]
  simp [hw]

private theorem depth_val (n : ℕ) (a : ℕ → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    val n a w (fun s => (s.card : ℝ)) = n*w := by
  calc
    _ = val n a w (fun s => ∑ i ∈ range n, bit (i ∈ s)) := val_congr (by
      intro y
      have e : (range n).filter (· ∈ hits n a w y) = hits n a w y := by
        ext i
        simp [mem_hits]
      exact (show (∑ i ∈ range n, bit (i ∈ hits n a w y)) = _ from by
        calc
          _ = ∑ i ∈ range n, (if i ∈ hits n a w y then (1:ℝ) else 0) := by
            apply sum_congr rfl; intro i _; by_cases h : i ∈ hits n a w y <;> simp [bit,h]
          _ = _ := by rw [sum_boole, e]).symm)
    _ = _ := by rw [val_sum]; simp [Finset.sum_congr rfl
      (fun i (hi : i ∈ range n) => window_val (a:=a) hw (Finset.mem_range.mp hi))]

private theorem consecutive {n : ℕ} {a : ℕ → ℝ} (ha : Monotone a) (w y : ℝ)
    (h : 2 ≤ (hits n a w y).card) : ∃ i, i ∈ hits n a w y ∧ i+1 ∈ hits n a w y := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h
  have aux {i j : ℕ} (hij : i < j) (hi : i ∈ hits n a w y) (hj : j ∈ hits n a w y) :
      ∃ k, k ∈ hits n a w y ∧ k+1 ∈ hits n a w y := by
    refine ⟨i, hi, mem_hits.mpr ?_⟩
    obtain ⟨hj',ha' ,_⟩ := mem_hits.mp hj
    exact ⟨by omega, (ha (show i+1 ≤ j by omega)).trans ha',
      (mem_hits.mp hi).2.2.trans_le (add_le_add_left (ha (show i ≤ i+1 by omega)) _)⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux h hi hj
  · exact aux h hj hi

private def oddSet (m : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (range m).filter fun j => 2*j+1 ∈ s

private theorem odd_hits {m : ℕ} {a : ℕ → ℝ} (ha : Monotone a) (w y : ℝ)
    (h : 2 ≤ (hits (2*m+1) a w y).card) : (oddSet m (hits (2*m+1) a w y)).Nonempty := by
  obtain ⟨i, hi, hi'⟩ := consecutive ha w y h
  have hn := (mem_hits.mp hi').1
  refine ⟨i/2,mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
  by_cases hp : i % 2 = 0
  · simpa only [show 2*(i/2)+1=i+1 by omega] using hi'
  · simpa only [show 2*(i/2)+1=i by omega] using hi

private theorem odd_hits_exact {m : ℕ} {a : ℕ → ℝ} (ha : Monotone a) (w y : ℝ)
    (h : (hits (2*m+1) a w y).card=2) : (oddSet m (hits (2*m+1) a w y)).card=1 := by
  obtain ⟨i,hi,hi'⟩ := consecutive ha w y h.ge
  have he : ({i,i+1}:Finset ℕ) = hits (2*m+1) a w y := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hi
      · exact hi'
    · simp [h]
  have hp := (odd_hits ha w y h.ge).card_pos
  have hu : (oddSet m (hits (2*m+1) a w y)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    have ej := (mem_filter.mp hj).2
    have ek := (mem_filter.mp hk).2
    rw [← he] at ej ek
    simp only [Finset.mem_insert,Finset.mem_singleton] at ej ek
    omega
  omega

private theorem five_median {a : ℕ → ℝ} (ha : Monotone a) (w y : ℝ)
    (h : 3 ≤ (hits 5 a w y).card) : 2 ∈ hits 5 a w y := by
  by_contra hh
  by_cases hl : ∃ i ∈ hits 5 a w y, i < 2
  · obtain ⟨i,hi,hil⟩ := hl
    have sub : hits 5 a w y ⊆ range 2 := by
      intro k hk
      by_contra hkk
      simp only [Finset.mem_range,not_lt] at hkk
      exact hh (mem_hits.mpr ⟨by decide, (ha hkk).trans (mem_hits.mp hk).2.1,
        (mem_hits.mp hi).2.2.trans_le (add_le_add_left (ha hil.le) _)⟩)
    have hcard := Finset.card_le_card sub
    simp at hcard
    omega
  · have sub : hits 5 a w y ⊆ {3,4} := by
      intro k hk
      have h1 : ¬ k < 2 := fun hk' => hl ⟨k,hk,hk'⟩
      have h2 : k ≠ 2 := fun he => hh (he ▸ hk)
      have h3 := (mem_hits.mp hk).1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard := Finset.card_le_card sub
    norm_num at hcard
    omega

private def layer (k : ℕ) (s : Finset ℕ) := bit (k ≤ s.card)
private def loss (i : ℕ) (s : Finset ℕ) := bit (s.card = 2 ∧ i ∈ s)
private def odds (m : ℕ) (s : Finset ℕ) := ∑ j ∈ range m, bit (2*j+1 ∈ s)

private theorem odds_eq (m : ℕ) (s : Finset ℕ) : odds m s = ((oddSet m s).card : ℝ) := by
  unfold odds oddSet
  calc
    _ = ∑ j ∈ range m, (if 2*j+1 ∈ s then (1:ℝ) else 0) := by
      apply sum_congr rfl; intro j _; by_cases h : 2*j+1 ∈ s <;> simp [bit,h]
    _ = _ := sum_boole _ _

private theorem loss_score (n a w i) :
    volume.real (survives n a w i) = val n a w (layer 2) - val n a w (loss i) := by
  unfold survives
  rw [← val_sub, ← val_bit n a w (fun s => 2 ≤ (s.erase i).card) (by simp)]
  apply val_congr
  intro y
  let s := hits n a w y
  change bit (2 ≤ (s.erase i).card) = layer 2 s - loss i s
  by_cases hi : i ∈ s
  · rw [card_erase_of_mem hi]
    by_cases h : s.card = 2
    · simp [bit,layer,loss,h,hi]
    · by_cases h0 : 2 ≤ s.card
      · simp [bit,layer,loss,h,hi,h0,show 2 ≤ s.card-1 by omega]
      · simp [bit,layer,loss,h,hi,h0,show ¬ 2 ≤ s.card-1 by omega]
  · rw [erase_eq_of_notMem hi]
    simp [bit,layer,loss,hi]

private theorem sum_selected_loss {m : ℕ} {a : ℕ → ℝ} (ha : Monotone a) (w : ℝ) :
    ∑ j ∈ range m, val (2*m+1) a w (loss (2*j+1)) =
      val (2*m+1) a w (layer 2) - val (2*m+1) a w (layer 3) := by
  rw [← val_sum, ← val_sub]
  apply val_congr
  intro y
  let s := hits (2*m+1) a w y
  change (∑ j ∈ range m, loss (2*j+1) s) = layer 2 s - layer 3 s
  by_cases h : s.card = 2
  · have hh := odd_hits_exact ha w y h
    have he : (∑ j ∈ range m, loss (2*j+1) s) = odds m s := by
      unfold odds
      apply sum_congr rfl
      intro j _; by_cases hj : 2*j+1 ∈ s <;> simp [loss,bit,h,hj]
    rw [he,odds_eq,show (oddSet m s).card = 1 from hh]
    simp [layer,bit,h]
  · by_cases h3 : 3 ≤ s.card
    · simp [loss,bit,layer,h, h3,show 2 ≤ s.card by omega]
    · simp [loss,bit,layer,h, h3,show ¬ 2 ≤ s.card by omega]

private theorem layer_mass {s : Finset ℕ} : 2*layer 2 s + layer 3 s ≤ (s.card:ℝ) := by
  by_cases h3 : 3 ≤ s.card
  · have hc : (3:ℝ) ≤ s.card := by exact_mod_cast h3
    simp [bit,layer,h3,show 2 ≤ s.card by omega]; linarith
  · by_cases h2 : 2 ≤ s.card
    · simp [bit,layer,show s.card=2 by omega]
    · simp [bit,layer,h3,h2]

private theorem val_odds {m : ℕ} (a : ℕ → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    val (2*m+1) a w (odds m) = m*w := by
  unfold odds
  rw [val_sum]
  calc
    _ = ∑ _j ∈ range m, w := by
      apply sum_congr rfl
      intro j hj
      exact window_val hw (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by simp

private theorem layer_le_odds {m : ℕ} {a : ℕ → ℝ} (ha : Monotone a) (w y : ℝ) :
    layer 2 (hits (2*m+1) a w y) ≤ odds m (hits (2*m+1) a w y) := by
  rw [odds_eq]
  by_cases h : 2 ≤ (hits (2*m+1) a w y).card
  · have hc := (odd_hits ha w y h).card_pos
    simp only [layer, bit, ite_eq_left h]
    exact_mod_cast hc
  · simp [layer,bit,h]

private theorem ledger {m : ℕ} {a : ℕ → ℝ} (ha : Monotone a) {w X : ℝ} (hw : 0 ≤ w)
    (hX : ∀ i < 2*m+1, X ≤ volume.real (survives (2*m+1) a w i)) :
    let D := val (2*m+1) a w (layer 2)
    let T := val (2*m+1) a w (layer 3)
    D ≤ m*w ∧ 2*D+T ≤ (2*(m:ℝ)+1)*w ∧ m*X ≤ (m-1:ℝ)*D + T := by
  dsimp only
  constructor
  · rw [← val_odds a hw]; exact val_mono (layer_le_odds ha w)
  constructor
  · have hm := @val_mono (2*m+1) a w (fun s => 2*layer 2 s + layer 3 s) (fun s => (s.card:ℝ)) (fun _ => layer_mass)
    rw [val_add, val_smul, depth_val _ _ hw] at hm
    simpa using hm
  · have he := Finset.sum_le_sum (s:=range m) (f:=fun _ => X)
      (g:=fun j => val (2*m+1) a w (layer 2) - val (2*m+1) a w (loss (2*j+1)))
      (fun j hj => (loss_score _ _ _ _ ▸ hX (2*j+1) (by have := Finset.mem_range.mp hj; omega)))
    rw [sum_sub_distrib, sum_selected_loss ha w] at he
    simp only [sum_const, card_range, nsmul_eq_mul] at he
    linarith

/-- The depth and deletion accounting identities in terms of Lebesgue lengths. -/
theorem depth_ledger {m : ℕ} {a : ℕ → ℝ} (ha : Monotone a) {w X : ℝ} (hw : 0 ≤ w)
    (hX : ∀ i < 2*m+1, X ≤ volume.real (survives (2*m+1) a w i)) :
    let D := volume.real (level (2*m+1) a w 2)
    let T := volume.real (level (2*m+1) a w 3)
    D ≤ m*w ∧ 2*D+T ≤ (2*(m:ℝ)+1)*w ∧ m*X ≤ (m-1:ℝ)*D + T := by
  have h := ledger ha hw hX
  dsimp only at h ⊢
  have h2 : val (2*m+1) a w (layer 2) = volume.real (level (2*m+1) a w 2) :=
    val_bit _ _ _ (fun s => 2 ≤ s.card) (by simp)
  have h3 : val (2*m+1) a w (layer 3) = volume.real (level (2*m+1) a w 3) :=
    val_bit _ _ _ (fun s => 3 ≤ s.card) (by simp)
  rwa [h2,h3] at h

private theorem median_bound {a : ℕ → ℝ} {w : ℝ} (ha : Monotone a) (hw : 0 ≤ w) :
    val 5 a w (layer 3) ≤ w := by
  refine le_trans ?_ (window_val (n:=5) (i:=2) (a:=a) hw (by decide)).le
  apply val_mono
  intro y
  by_cases h : 3 ≤ (hits 5 a w y).card
  · simp [layer,bit,h,five_median ha w y h]
  · by_cases hh : 2 ∈ hits 5 a w y <;> simp [layer,bit,h,hh]

private theorem arith_bound {m D T X w : ℝ} (hm : 3 ≤ m)
    (hd : D ≤ m*w) (ht : 2*D+T ≤ (2*m+1)*w) (hx : m*X ≤ (m-1)*D+T) :
    X ≤ (m-1+1/m)*w := by
  have hpos : 0 < m := by linarith
  apply le_of_mul_le_mul_left (a:=m) _ hpos
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ m-3 by linarith)
  have he : m*((m-1+1/m)*w) = (m*m-m+1)*w := by field_simp
  rw [he]
  nlinarith only [hmul,ht,hx]

/-- For any actual family of sorted half-open intervals on the real line, every
common guarantee against deletion is at most the odd short-interval bound. -/
theorem gap_upper {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℝ} (ha : Monotone a) {w X : ℝ}
    (hw : 0 ≤ w) (hX : ∀ i < 2*m+1, X ≤ volume.real (survives (2*m+1) a w i)) :
    X ≤ ((m : ℝ)-1+1/(m : ℝ))*w := by
  obtain ⟨hd,ht,hx⟩ := ledger ha hw hX
  by_cases h2 : m = 2
  · subst m
    norm_num at hd hx ⊢
    have hmed := median_bound ha hw
    linarith
  · exact arith_bound (by exact_mod_cast (show 3 ≤ m by omega)) hd ht hx

private theorem unit_layer_cap {n : ℕ} {a : ℕ → ℝ} {w : ℝ}
    (fit : ∀ i<n, 0≤a i ∧ a i+w≤1) : val n a w (layer 2) ≤ 1 := by
  unfold layer
  rw [val_bit _ _ _ _ (by simp)]
  have sub : {y | 2 ≤ (hits n a w y).card} ⊆ Ico 0 1 := by
    intro y hy
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (hits n a w y).card from lt_of_lt_of_le (by decide : 0<2) hy)
    obtain ⟨hin,hl,hr⟩ := mem_hits.mp hi
    exact ⟨(fit i hin).1.trans hl, hr.trans_le (fit i hin).2⟩
  have h := measureReal_mono (μ:=volume) sub measure_Ico_lt_top.ne
  simpa [Real.volume_real_Ico] using h

/-- Using the finite chart improves the odd gap bound once mw exceeds one. -/
theorem gap_upper_capped {m : ℕ} (hm : 3≤m) {a : ℕ → ℝ} (ha : Monotone a)
    {w X : ℝ} (hw : 0≤w) (fit : ∀ i<2*m+1, 0≤a i ∧ a i+w≤1)
    (hX : ∀ i<2*m+1, X≤volume.real (survives (2*m+1) a w i)) :
    X ≤ (((m:ℝ)-3)*min (m*w) 1+(2*(m:ℝ)+1)*w)/m := by
  obtain ⟨hd,ht,hx⟩ := ledger ha hw hX
  have hm' : (3:ℝ)≤m := by exact_mod_cast hm
  have cap := mul_le_mul_of_nonneg_left (le_min hd (unit_layer_cap fit))
    (show 0≤(m:ℝ)-3 by linarith)
  apply (le_div_iff₀ (show 0<(m:ℝ) by linarith)).2
  nlinarith only [ht,hx,cap]

theorem five_gap_upper_capped {a : ℕ → ℝ} (ha : Monotone a) {w X : ℝ}
    (hw : 0≤w) (fit : ∀ i<5, 0≤a i ∧ a i+w≤1)
    (hX : ∀ i<5, X≤volume.real (survives 5 a w i)) :
    X≤(min (2*w) 1+w)/2 := by
  obtain ⟨hd,_,hx⟩ := ledger (m:=2) ha hw hX
  have cap := le_min hd (unit_layer_cap fit)
  have med := median_bound ha hw
  norm_num at hx
  change val 5 a w (layer 2) ≤ min ((2:ℝ)*w) 1 at cap
  linarith


private theorem hits_right (n : ℕ) (a : ℕ → ℝ) (w y : ℝ) :
    ∃ b > y, ∀ z ∈ Ico y b, hits n a w z = hits n a w y := by
  induction n with
  | zero => exact ⟨y+1,by linarith,by simp [hits]⟩
  | succ n ih =>
    obtain ⟨b,hb,hprev⟩ := ih
    have stability : ∃ c > y, ∀ z ∈ Ico y c,
        (a n ≤ z ∧ z < a n+w) ↔ (a n ≤ y ∧ y < a n+w) := by
      by_cases hleft : y < a n
      · exact ⟨a n,hleft,fun z hz => by simp [not_le.mpr hz.2, not_le.mpr hleft]⟩
      · by_cases hright : y < a n+w
        · exact ⟨a n+w,hright,fun z hz => by
            simp [le_of_not_gt hleft, hright, (le_of_not_gt hleft).trans hz.1, hz.2]⟩
        · exact ⟨y+1,by linarith,fun z hz => by
            simp [hright,not_lt.mpr ((le_of_not_gt hright).trans hz.1)]⟩
    obtain ⟨c,hc,hcur⟩ := stability
    refine ⟨min b c, lt_min hb hc, ?_⟩
    intro z hz
    have p := hprev z ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_left _ _)⟩
    have q := hcur z ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_right _ _)⟩
    ext i
    by_cases h : i=n
    · subst i; simpa using q
    · have hp : (i ∈ hits n a w z) ↔ i ∈ hits n a w y := by rw [p]
      have hij : i < n+1 ↔ i < n := by omega
      simpa only [mem_hits, hij] using hp

private theorem fiber_pos {n : ℕ} {a : ℕ → ℝ} {w y : ℝ} (hn : (hits n a w y).Nonempty) :
    0 < volume.real ((hits n a w) ⁻¹' {hits n a w y}) := by
  obtain ⟨b,hb,hh⟩ := hits_right n a w y
  have hsub : Ico y b ⊆ (hits n a w) ⁻¹' {hits n a w y} := fun z hz => hh z hz
  have h := measureReal_mono hsub (fiber_finite hn)
  rw [Real.volume_real_Ico, max_eq_left (by linarith)] at h
  linarith

private theorem val_strict {n : ℕ} {a : ℕ → ℝ} {w : ℝ} {f g : Finset ℕ → ℝ}
    (h0 : f ∅ = g ∅) (hle : ∀ y, f (hits n a w y) ≤ g (hits n a w y))
    (he : val n a w f = val n a w g) (y : ℝ) : f (hits n a w y) = g (hits n a w y) := by
  by_cases hy : hits n a w y = ∅
  · simpa [hy] using h0
  · have hp := Finset.nonempty_iff_ne_empty.mpr hy
    have hh := Finset.sum_eq_sum_iff_of_le (s:=atoms n a w)
      (f:=fun s => volume.real ((hits n a w) ⁻¹' {s}) * f s)
      (g:=fun s => volume.real ((hits n a w) ⁻¹' {s}) * g s)
      (by intro s hs; obtain ⟨z,rfl⟩ := (mem_atoms.mp hs).2
          exact mul_le_mul_of_nonneg_left (hle z) measureReal_nonneg)
    exact mul_left_cancel₀ (fiber_pos hp).ne' (hh.mp he _ (mem_atoms.mpr ⟨hp,y,rfl⟩))

private theorem sat_mass {m D T w : ℝ} (hm : 3 ≤ m) (hd : D ≤ m*w)
    (ht : 2*D+T ≤ (2*m+1)*w)
    (hx : m*((m-1+1/m)*w) ≤ (m-1)*D+T) :
    2*D+T = (2*m+1)*w ∧ (3 < m → D = m*w) := by
  have hpos : 0 < m := by linarith
  have he : m*((m-1+1/m)*w) = (m*m-m+1)*w := by field_simp
  rw [he] at hx
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ m-3 by linarith)
  refine ⟨by nlinarith only [hmul,ht,hx], ?_⟩
  intro hm'
  by_contra hne
  have bad := mul_lt_mul_of_pos_left (lt_of_le_of_ne hd hne) (show 0 < m-3 by linarith)
  nlinarith only [bad, ht, hx]

private theorem depth_of_equality {n : ℕ} {a : ℕ → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hs : 2*val n a w (layer 2)+val n a w (layer 3) = n*w) (y : ℝ) :
    (hits n a w y).card ≠ 1 ∧ (hits n a w y).card ≤ 3 := by
  have he := @val_strict n a w (fun s => 2*layer 2 s+layer 3 s)
    (fun s => (s.card:ℝ)) (by norm_num [layer,bit]) (fun _ => layer_mass)
    (by rw [val_add,val_smul,depth_val _ _ hw]; exact hs) y
  let k := (hits n a w y).card
  change 2*bit (2 ≤ k) + bit (3 ≤ k) = (k:ℝ) at he
  change k ≠ 1 ∧ k ≤ 3
  constructor
  · rintro hk; norm_num [bit,hk] at he
  · by_contra! hh
    have h : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    simp [bit,show 2 ≤ k by omega,show 3 ≤ k by omega] at he
    linarith

private theorem triple_in_window {n i : ℕ} {a : ℕ → ℝ} {w : ℝ} (hw : 0 ≤ w) (hi : i < n)
    (single : ∀ y, (hits n a w y).card ≠ 1) :
    volume.real (Ico (a i) (a i+w) ∩ level n a w 3) = w - val n a w (loss i) := by
  let P := fun s : Finset ℕ => i ∈ s ∧ 3 ≤ s.card
  have he : {y | P (hits n a w y)} = Ico (a i) (a i+w) ∩ level n a w 3 := by
    ext y
    simp [P,hi, level, Set.mem_Ico]
  rw [← he, ← val_bit n a w P (by simp [P])]
  calc
    _ = val n a w (fun s => bit (i ∈ s) - loss i s) := val_congr (by
      intro y
      let s := hits n a w y
      change bit (i ∈ s ∧ 3 ≤ s.card) = bit (i ∈ s) - loss i s
      by_cases h : i ∈ s
      · have h1 := (show s.Nonempty from ⟨i,h⟩).card_pos
        have h2 : s.card ≠ 1 := single y
        by_cases h3 : s.card = 2
        · simp [bit,loss,h,h3]
        · simp [bit,loss,h,h3,show 3 ≤ s.card by omega]
      · simp [bit,loss,h])
    _ = _ := by rw [val_sub, window_val hw hi]

/-- Equality in the gap upper bound fixes both rows of the sorted schedule,
up to their common translation. -/
theorem gap_rigidity {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℝ} (ha : Monotone a) {w : ℝ}
    (hw : 0 < w)
    (hX : ∀ i < 2*m+1, ((m:ℝ)-1+1/(m:ℝ))*w ≤ volume.real (survives (2*m+1) a w i)) :
    (∀ j ≤ m, a (2*j) = a 0 + (j:ℝ)*(w-w/(m:ℝ))) ∧
    (∀ j < m, a (2*j+1) = a 0 + (j:ℝ)*w) := by
  let D := val (2*m+1) a w (layer 2)
  let T := val (2*m+1) a w (layer 3)
  have ⟨(hd : D ≤ m*w), (ht : 2*D+T ≤ (2*(m:ℝ)+1)*w), hx⟩ := ledger ha hw.le hX
  change (m:ℝ)*(((m:ℝ)-1+1/(m:ℝ))*w) ≤ ((m:ℝ)-1)*D+T at hx
  have tight : 2*D+T = (2*(m:ℝ)+1)*w ∧ (m ≠ 3 → D = m*w) := by
    by_cases h2 : m = 2
    · subst m
      have hmed : T ≤ w := median_bound ha hw.le
      norm_num at hd hx ht ⊢
      constructor <;> linarith
    · have h3 : 3 ≤ m := by omega
      have h := sat_mass (by exact_mod_cast h3) hd ht hx
      exact ⟨h.1,fun h' => h.2 (by exact_mod_cast (show 3 < m by omega))⟩
  have hdepth := depth_of_equality hw.le (n:=2*m+1) (a:=a) (by
    push_cast
    exact tight.1)
  have hsingle := fun y => (hdepth y).1
  have hD : D = m*w := by
    by_cases h3 : m = 3
    · subst m
      have apart := seven_apart hw ha hsingle (fun y => (hdepth y).2)
      refine Eq.trans (val_congr (g:=odds 3) ?_) (val_odds a hw.le)
      intro y
      rw [odds_eq]
      have hc := selected_multiplicity (m:=3) ha hsingle apart y
      change (oddSet 3 (hits 7 a w y)).card = _ at hc
      rw [hc]
      by_cases h : 2 ≤ (hits 7 a w y).card <;> simp [layer,bit,h]
    · exact tight.2 h3
  have hT : T = w := by nlinarith only [tight.1,hD]
  have happly : ∀ y, layer 2 (hits (2*m+1) a w y) = odds m (hits (2*m+1) a w y) :=
    val_strict (by simp [layer,bit,odds]) (layer_le_odds ha w)
      (by rw [val_odds a hw.le]; exact hD)
  have apart := apart_of_selected_count (m:=m) hw ha (by
    intro y
    have H := happly y
    rw [odds_eq] at H
    change (oddSet m (hits (2*m+1) a w y)).card ≤ 1
    have hb : layer 2 (hits (2*m+1) a w y) ≤ 1 := by unfold layer bit; split <;> norm_num
    rw [H] at hb
    exact_mod_cast hb)
  apply sorted_starts_rigidity hm hw ha hsingle apart
  intro j hj
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have halg : ((m:ℝ)-1+1/m)*w = m*w - (w-w/m) := by ring
  have hL (k : ℕ) (hk : k ∈ range m) :
      val (2*m+1) a w (loss (2*k+1)) ≤ w-w/m := by
    have h := hX (2*k+1) (by have := Finset.mem_range.mp hk; omega)
    rw [loss_score,halg] at h
    change m*w-(w-w/m) ≤ D-_ at h
    linarith
  have hsum : (∑ k ∈ range m, val (2*m+1) a w (loss (2*k+1))) =
      ∑ _k ∈ range m, (w-w/m) := by
    rw [sum_selected_loss ha w]
    change D-T = _
    rw [hD,hT]
    simp only [sum_const,card_range,nsmul_eq_mul]
    field_simp
  have he := (sum_eq_sum_iff_of_le hL).mp hsum j (Finset.mem_range.mpr hj)
  rw [triple_in_window hw.le (by omega) hsingle,he]
  ring

end
end DoubleHits.RealLine

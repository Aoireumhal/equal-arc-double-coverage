import RealCircle
import Mathlib.Order.Int.LeastGreatest

/-! The higher circular spacings criterion for monotone, periodically lifted
observation times. Repeated phases are permitted, with distinct integer labels. -/
namespace DoubleHits.RealSpacing
open Set MeasureTheory
noncomputable section

/-- A full run of k+1 ordered integer labels hits the same point. -/
def block (x : ℤ → ℝ) (w : ℝ) (k : ℕ) (y : ℝ) : Prop :=
  ∃ j : ℤ, ∀ h : ℕ, h≤k → y ∈ Ico (x (j+h)) (x (j+h)+w)

theorem shift_periods {x : ℤ → ℝ} {n : ℤ}
    (hp : ∀ i, x (i+n) = x i+1) (i q : ℤ) :
    x (i+q*n) = x i + q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show i+(↑q+1)*n=(i+↑q*n)+n by ring, hp, ih]
    push_cast
    ring
  | pred q ih =>
    have e := hp (i+(-↑q-1)*n)
    rw [show i+(-↑q-1)*n+n = i+(-↑q)*n by ring, ih] at e
    push_cast at *
    linarith

private theorem last_start {x : ℤ → ℝ} {n : ℤ} (hx : Monotone x)
    (hp : ∀ i, x (i+n) = x i+1) (y : ℝ) :
    ∃ j : ℤ, x j ≤ y ∧ y < x (j+1) := by
  let q : ℤ := ⌊y - x 0⌋
  have l : x (q*n) ≤ y := by
    have e := shift_periods hp 0 q
    simp at e
    rw [e]
    linarith [Int.floor_le (y-x 0)]
  have r : y < x ((q+1)*n) := by
    have e := shift_periods hp 0 (q+1)
    simp at e
    rw [e]
    linarith [Int.lt_floor_add_one (y-x 0)]
  obtain ⟨j,hj,hmax⟩ := Int.exists_greatest_of_bdd (P:=fun j => x j ≤ y)
    ⟨(q+1)*n, fun z hz => by
      by_contra! h
      exact (not_le_of_gt r) ((hx h.le).trans hz)⟩ ⟨q*n,l⟩
  refine ⟨j,hj,?_⟩
  by_contra! h
  have := hmax _ h
  omega

theorem all_of_spacing {x : ℤ → ℝ} {n : ℤ} (hx : Monotone x)
    (hp : ∀ i, x (i+n) = x i+1) {k : ℕ} {w : ℝ}
    (dist : ∀ i, x (i+k+1) - x i ≤ w) : ∀y, block x w k y := by
  intro y
  obtain ⟨j,hj,hnext⟩ := last_start hx hp y
  refine ⟨j-k,?_⟩
  intro h hh
  have h₁ := hx (show j - (k:ℤ) + h ≤ j by omega)
  have h₂ := hx (show j - (k:ℤ) ≤ j - k + h by omega)
  have hd := dist (j-k)
  rw [show j-(k:ℤ)+k+1=j+1 by omega] at hd
  exact ⟨h₁.trans hj, by linarith⟩

/-- A violated spacing produces an entire open interval of failures. -/
theorem failed_open_interval {x : ℤ → ℝ} (hx : Monotone x) (k : ℕ) (w : ℝ) (i : ℤ) :
    Ioo (x i+w) (x (i+k+1)) ⊆ {y | ¬ block x w k y} := by
  rintro y ⟨hl,hr⟩ ⟨j,hj⟩
  by_cases h : j ≤ i
  · have a := (hj 0 (by omega)).2
    simp at a
    linarith [hx h]
  · have a := (hj k le_rfl).1
    have b := hx (show i+(k:ℤ)+1 ≤ j+k by omega)
    linarith

/-- Genuine Lebesgue almost-everywhere coverage by k+1 consecutive lifts is
equivalent to all (k+1)-step spacings being at most the common window width. -/
theorem ae_block_iff_spacing {x : ℤ → ℝ} {n : ℤ} (hx : Monotone x)
    (hp : ∀ i, x (i+n) = x i+1) (k : ℕ) (w : ℝ) :
    (∀ᵐ y ∂volume, block x w k y) ↔ ∀ i, x (i+k+1) - x i ≤ w := by
  constructor
  · intro h i
    have z := measure_mono_null (failed_open_interval hx k w i) (ae_iff.mp h)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at z
    linarith
  · intro h
    exact Filter.Eventually.of_forall (all_of_spacing hx hp h)

theorem everywhere_block_iff_spacing {x : ℤ → ℝ} {n : ℤ} (hx : Monotone x)
    (hp : ∀ i, x (i+n) = x i+1) (k : ℕ) (w : ℝ) :
    (∀ y, block x w k y) ↔ ∀ i, x (i+k+1) - x i ≤ w :=
  ⟨fun h => (ae_block_iff_spacing hx hp k w).mp (Filter.Eventually.of_forall h),
    all_of_spacing hx hp⟩


private theorem arc_hit_iff_lift {p y w : ℝ} (hp : p ∈ RealCircle.chart)
    (hy : y ∈ RealCircle.chart) (hw : w ≤ 1) :
    RealCircle.rotate p y < w ↔ ∃ q : ℤ, y ∈ Ico (p+q) (p+q+w) := by
  obtain ⟨hp0,hp1⟩ := hp
  obtain ⟨hy0,hy1⟩ := hy
  unfold RealCircle.rotate
  constructor
  · intro h
    split at h
    · refine ⟨-1,?_⟩
      constructor <;> push_cast <;> linarith
    · refine ⟨0,?_⟩
      constructor <;> push_cast <;> linarith
  · rintro ⟨q,hq0,hq1⟩
    have lo : -1 ≤ q := by
      by_contra! h
      have hq : (q:ℝ) ≤ -2 := by exact_mod_cast (show q ≤ -2 by omega)
      linarith
    have hi : q ≤ 0 := by
      by_contra! h
      have hq : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      linarith
    have h : q = -1 ∨ q=0 := by omega
    rcases h with rfl|rfl <;> push_cast at * <;> split <;> linarith

/-- Reduction of an arbitrary integer lift to its original observation label. -/
def label (n : ℕ) (z : ℤ) : ℕ := (z % (n:ℤ)).toNat

private theorem label_lt {n : ℕ} (hn : 0<n) (z : ℤ) : label n z < n := by
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  have lo := Int.emod_nonneg z hn'.ne'
  have hi := Int.emod_lt_of_pos z hn'
  unfold label
  omega

private theorem label_decomp {n : ℕ} (hn : 0<n) (z : ℤ) :
    (label n z : ℤ) + (z / (n:ℤ)) * n = z := by
  have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
  simp only [label,Int.toNat_of_nonneg (Int.emod_nonneg z hn'.ne')]
  rw [mul_comm]; exact Int.emod_add_mul_ediv ..

private theorem label_back {n i : ℕ} (hi : i<n) (q : ℤ) :
    label n (i+q*(n:ℤ)) = i := by
  unfold label
  have hi' : (i:ℤ)<(n:ℤ) := by exact_mod_cast hi
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) hi']
  rfl

/-- A canonical circular observation hits exactly when one of its translates
in the real periodic extension hits. -/
theorem mem_circle_iff_lift {x : ℤ → ℝ} {n : ℕ} (hn : 0<n)
    (hp : ∀ i, x (i+n) = x i+1) (hc : ∀ i:ℕ, i<n → x (i:ℤ) ∈ RealCircle.chart)
    {y w : ℝ} (hy : y ∈ RealCircle.chart) (hw : w ≤ 1) (i : ℕ) :
    i ∈ RealCircle.hits n (fun j => x j) w y ↔
      ∃ z : ℤ, label n z = i ∧ y ∈ Ico (x z) (x z+w) := by
  rw [RealCircle.mem_hits]
  constructor
  · rintro ⟨hi,h⟩
    obtain ⟨q,hq⟩ := (arc_hit_iff_lift (hc i hi) hy hw).mp h
    exact ⟨i+q*(n:ℤ),label_back hi q,by simpa [shift_periods hp] using hq⟩
  · rintro ⟨z,hi,hz⟩
    subst i
    refine ⟨label_lt hn z,(arc_hit_iff_lift (hc _ (label_lt hn z)) hy hw).mpr ?_⟩
    have e := shift_periods hp (label n z) (z/(n:ℤ))
    rw [label_decomp hn] at e
    exact ⟨z/(n:ℤ),by simpa [← e] using hz⟩

private theorem label_inj_on_hits {x : ℤ → ℝ} {n : ℕ} (hn : 0<n)
    (hp : ∀ i, x (i+n) = x i+1) {y w : ℝ} (hw : w ≤ 1) {j z : ℤ}
    (hj : y ∈ Ico (x j) (x j+w)) (hz : y ∈ Ico (x z) (x z+w))
    (eq : label n j = label n z) : j=z := by
  have ej := shift_periods hp (label n j) (j/(n:ℤ))
  have ez := shift_periods hp (label n z) (z/(n:ℤ))
  rw [label_decomp hn,eq] at ej
  rw [label_decomp hn] at ez
  have qe : j/(n:ℤ)=z/(n:ℤ) := by
    obtain ⟨hj,hj'⟩ := hj
    obtain ⟨hz,hz'⟩ := hz
    rcases lt_trichotomy (j/(n:ℤ)) (z/(n:ℤ)) with h|h|h
    · have e : (j/(n:ℤ) : ℤ) + (1:ℝ) ≤ (z/(n:ℤ) : ℤ) := by exact_mod_cast (show j/(n:ℤ)+1≤z/(n:ℤ) by omega)
      linarith
    · exact h
    · have e : (z/(n:ℤ) : ℤ) + (1:ℝ) ≤ (j/(n:ℤ) : ℤ) := by exact_mod_cast (show z/(n:ℤ)+1≤j/(n:ℤ) by omega)
      linarith
  calc j = _ := (label_decomp hn j).symm
       _ = z := by rw [eq,qe,label_decomp hn]


/-- The k+1 consecutive integer witnesses are equivalent to k+1 genuinely
distinct circular observation labels. This is valid even for coincident starts. -/
theorem block_iff_circle_card {x : ℤ → ℝ} {n : ℕ} (hn : 0<n) (hx : Monotone x)
    (hp : ∀ i, x (i+n) = x i+1) (hc : ∀ i:ℕ, i<n → x (i:ℤ) ∈ RealCircle.chart)
    {y w : ℝ} (hy : y ∈ RealCircle.chart) (hw : w ≤ 1) (k : ℕ) :
    block x w k y ↔ k+1 ≤ (RealCircle.hits n (fun i => x i) w y).card := by
  classical
  let hits := RealCircle.hits n (fun i => x i) w y
  have lift (i : ℕ) : i ∈ hits ↔ ∃ z : ℤ, label n z = i ∧ y ∈ Ico (x z) (x z+w) :=
    mem_circle_iff_lift hn hp hc hy hw i
  constructor
  · rintro ⟨j,hj⟩
    change k+1 ≤ hits.card
    rw [← Finset.card_range (k+1)]
    apply Finset.card_le_card_of_injOn (fun a : ℕ => label n (j+a))
    · intro a ha
      rw [Finset.mem_coe,Finset.mem_range] at ha
      exact (lift _).2 ⟨j+a,rfl,hj a (by omega)⟩
    · intro a ha b hb eq
      rw [Finset.mem_coe,Finset.mem_range] at ha hb
      have he := label_inj_on_hits hn hp hw (hj a (by omega)) (hj b (by omega)) eq
      omega
  · intro hcard
    obtain ⟨j,hl,hr⟩ := last_start hx hp y
    have oldest : y < x (j-k)+w := by
      by_contra! hbad
      let z (i : ℕ) : ℤ := if h : i∈hits then (lift i |>.mp h).choose else 0
      have prop (i : ℕ) (hi : i∈hits) :
          label n (z i) = i ∧ y ∈ Ico (x (z i)) (x (z i)+w) := by
        simpa [z,hi] using (lift i |>.mp hi).choose_spec
      have bound (i : ℕ) (hi : i∈hits) : j-k<z i ∧ z i≤j := by
        have hh := (prop i hi).2
        constructor
        · by_contra! hh'
          have := hx hh'
          linarith [hh.2]
        · by_contra! hh'
          have := hx (show j+1≤z i by omega)
          linarith [hh.1]
      have count : hits.card ≤ (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn (fun i => (j-z i).toNat)
        · intro i hi
          have hb := bound i hi
          simp only [Finset.mem_coe,Finset.mem_range]
          omega
        · intro a ha b hb hab
          have a' := bound a ha
          have b' := bound b hb
          change (j-z a).toNat=(j-z b).toNat at hab
          have zz : z a=z b := by omega
          exact ((prop a ha).1).symm.trans ((congrArg (label n) zz).trans (prop b hb).1)
      rw [Finset.card_range] at count
      change k+1 ≤ hits.card at hcard
      omega
    refine ⟨j-k,?_⟩
    intro h hh
    have a := hx (show j-(k:ℤ)+h ≤ j by omega)
    have b := hx (show j-(k:ℤ) ≤ j-k+h by omega)
    exact ⟨a.trans hl, by linarith⟩


private theorem block_translate {x : ℤ → ℝ} {n : ℤ}
    (hp : ∀ i, x (i+n) = x i+1) {w y : ℝ} {k : ℕ} (q : ℤ) :
    block x w k y → block x w k (y+q) := by
  rintro ⟨j,hj⟩
  refine ⟨j+q*n,?_⟩
  intro h hh
  obtain ⟨hl,hr⟩ := hj h hh
  rw [show j+q*n+h=(j+h)+q*n by ring,shift_periods hp]
  constructor <;> linarith

/-- A circle theorem: the almost-everywhere quantifier is taken with respect
to Lebesgue measure restricted to the real unit-circle chart. -/
theorem ae_circle_iff_spacing {x : ℤ → ℝ} {n : ℕ} (hn : 0<n) (hx : Monotone x)
    (hp : ∀ i, x (i+n) = x i+1) (hc : ∀ i:ℕ, i<n → x (i:ℤ) ∈ RealCircle.chart)
    (k : ℕ) {w : ℝ} (hw : w ≤ 1) :
    (∀ᵐ y ∂(volume.restrict RealCircle.chart), k+1 ≤ (RealCircle.hits n (fun i => x i) w y).card) ↔
      ∀ i, x (i+k+1) - x i ≤ w := by
  rw [ae_restrict_iff' (show MeasurableSet RealCircle.chart from measurableSet_Ico)]
  constructor
  · intro h i
    by_contra! hbad
    let q : ℤ := ⌊x i+w⌋
    let L := x i+w-(q:ℝ)
    let U := min 1 (x (i+k+1)-(q:ℝ))
    have hL : 0 ≤ L := Int.fract_nonneg (x i+w)
    have hL' : L < 1 := Int.fract_lt_one (x i+w)
    have hU : L < U := lt_min hL' (by dsimp [L]; linarith)
    have fail : Ioo L U ⊆ {y | ¬(y ∈ RealCircle.chart → k+1 ≤ (RealCircle.hits n (fun i => x i) w y).card)} := by
      rintro y ⟨hl,hr⟩ hgood
      have hy : y ∈ RealCircle.chart := ⟨hL.trans hl.le, hr.trans_le (min_le_left ..)⟩
      have lift := (block_iff_circle_card hn hx hp hc hy hw k).mpr (hgood hy)
      apply failed_open_interval hx k w i _ (block_translate hp q lift)
      constructor
      · dsimp [L] at hl; linarith
      · have := hr.trans_le (min_le_right ..); linarith
    have z := measure_mono_null fail (ae_iff.mp h)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at z
    linarith
  · intro dist
    exact Filter.Eventually.of_forall fun y hy =>
      (block_iff_circle_card hn hx hp hc hy hw k).mp (all_of_spacing hx hp dist y)


/-- Canonical integer-indexed periodic extension of an ordered finite layout. -/
def periodicStart (n : ℕ) (a : ℕ → ℝ) (j : ℤ) : ℝ :=
  a (label n j) + ((j / (n:ℤ) : ℤ) : ℝ)

theorem periodicStart_period {n : ℕ} (hn : 0<n) (a : ℕ → ℝ) (j : ℤ) :
    periodicStart n a (j+n) = periodicStart n a j + 1 := by
  have hn' : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (j+n)/(n:ℤ) = j/(n:ℤ)+1 := by simpa using Int.add_mul_ediv_right j 1 hn'
  simp only [periodicStart,label,Int.add_emod_right,e,Int.cast_add,Int.cast_one]
  ring

theorem periodicStart_first {n i : ℕ} (a : ℕ → ℝ) (hi : i<n) :
    periodicStart n a i = a i := by
  have h : (i:ℤ)<(n:ℤ) := by exact_mod_cast hi
  simp [periodicStart,label,Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) h,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) h]

theorem periodicStart_mono {n : ℕ} (hn : 0<n) {a : ℕ → ℝ}
    (ha : ∀i<n, a i ∈ RealCircle.chart) (hs : ∀ i j, i≤j → j<n → a i≤a j) :
    Monotone (periodicStart n a) := by
  intro i j hij
  have hn' : 0<(n:ℤ) := by exact_mod_cast hn
  have hq := Int.ediv_le_ediv hn' hij
  rcases hq.eq_or_lt with eq|h
  · have di := label_decomp hn i
    have dj := label_decomp hn j
    rw [eq] at di
    have hl : label n i ≤ label n j := by omega
    simp only [periodicStart,eq]
    linarith [hs _ _ hl (label_lt hn j)]
  · have hh : (i/(n:ℤ) : ℤ) + (1:ℝ) ≤ (j/(n:ℤ) : ℤ) := by
      exact_mod_cast (show i/(n:ℤ)+1≤j/(n:ℤ) by omega)
    have a₁ := (ha _ (label_lt hn i)).2
    have a₂ := (ha _ (label_lt hn j)).1
    change a (label n i)+_ ≤ a (label n j)+_
    linarith

/-- For the actual circle observations it suffices to inspect exactly n cyclic
spans. The ordered finite starts and common width are the only geometric data. -/
theorem ae_circle_iff_finite_spacings {n : ℕ} (hn : 0<n) {a : ℕ → ℝ}
    (ha : ∀i<n, a i ∈ RealCircle.chart) (hs : ∀ i j, i≤j → j<n → a i≤a j)
    (k : ℕ) {w : ℝ} (hw : w ≤ 1) :
    (∀ᵐ y ∂(volume.restrict RealCircle.chart), k+1 ≤ (RealCircle.hits n a w y).card) ↔
      ∀ i:ℕ, i<n → periodicStart n a (i+k+1) - a i ≤ w := by
  let x := periodicStart n a
  have hp := periodicStart_period hn a
  have hc (i : ℕ) (hi : i<n) : x i ∈ RealCircle.chart := by
    simpa [x,periodicStart_first a hi] using ha i hi
  have same (y : ℝ) : RealCircle.hits n a w y = RealCircle.hits n (fun i => x i) w y := by
    ext i
    by_cases hi : i<n
    · simp [hi,x,periodicStart_first a hi]
    · simp [hi]
  simp_rw [same]
  rw [ae_circle_iff_spacing hn (periodicStart_mono hn ha hs) hp hc k hw]
  constructor
  · intro d i hi
    simpa [periodicStart_first a hi] using d (i:ℤ)
  · intro d i
    let j := label n i
    let q := i / (n:ℤ)
    have hj := label_lt hn i
    have de : (j:ℤ)+q*n=i := label_decomp hn i
    have dj := d j hj
    have s := shift_periods hp ((j:ℤ)+k+1) q
    have t := shift_periods hp (j:ℤ) q
    rw [show (j:ℤ)+k+1+q*n=i+k+1 by rw [←de];ring] at s
    rw [de,periodicStart_first a hj] at t
    linarith

#print axioms ae_circle_iff_finite_spacings
#print axioms ae_circle_iff_spacing
#print axioms block_iff_circle_card

end
end DoubleHits.RealSpacing

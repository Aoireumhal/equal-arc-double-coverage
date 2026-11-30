import RealScore
import RealRows
import RealShortBound

/-! A closed formula for all widths. The short odd branch uses the maximum
of its two affine pieces; the switch in that maximum is computed below. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
noncomputable section

def lineB (n : ℕ) (w : ℝ) : ℝ := ((n:ℝ)-2)*(w-1/n)
def lineC (n : ℕ) (w : ℝ) : ℝ := 2*w+1-6/n

def allWidthValue (n : ℕ) (w : ℝ) : ℝ :=
  if n ≤ 2 then 0 else if n = 3 then w else
  if 3 ≤ (n:ℝ)*w then 1 else if 2 ≤ (n:ℝ)*w then lineC n w else
  if n = 4 then w else if n % 2 = 0 then ((n:ℝ)/2-1)*w
  else max (shortValue (n/2) w) (lineB n w)

/-- The exact crossing, including the endpoint where both expressions agree. -/
theorem odd_short_envelope {m : ℕ} (hm : 2≤m) (w : ℝ) :
    max (shortValue m w) (lineB (2*m+1) w) =
      if w ≤ switchWidth m then shortValue m w else lineB (2*m+1) w := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ)<m := by linarith
  have hn0 : (0:ℝ)<2*m+1 := by linarith
  have hp : (0:ℝ)<(2*m+1)*((m:ℝ)^2-1) := by
    apply mul_pos hn0; nlinarith [sq_nonneg ((m:ℝ)-2)]
  have cmp : lineB (2*m+1) w ≤ shortValue m w ↔ w ≤ switchWidth m := by
    unfold lineB shortValue switchWidth
    rw [le_div_iff₀ hp]
    push_cast
    field_simp [hm0, hn0]
    constructor <;> intro h <;> nlinarith
  split_ifs with h
  · exact max_eq_left (cmp.mpr h)
  · exact max_eq_right (not_le.mp (fun he => h (cmp.mp he))).le

/-- The set of guarantees achievable by some labelled real layout. -/
def guarantees (n : ℕ) (w : ℝ) : Set ℝ :=
  {r | ∃ p : ℕ → ℝ, ∀ i<n, r ≤ volume.real (survives n (phases p) w i)}

theorem certifyValue {n : ℕ} {w v : ℝ}
    (upper : ∀ (p : ℕ → ℝ) (r : ℝ), (∀ j<n, p j ∈ chart) →
      (∀ i<n, r ≤ volume.real (survives n p w i)) → r ≤ v)
    (attain : ∃ p : ℕ → ℝ, (∀ j<n, p j ∈ chart) ∧
      ∀ i<n, v ≤ volume.real (survives n p w i)) : IsGreatest (guarantees n w) v := by
  obtain ⟨p,hp,hg⟩ := attain
  constructor
  · refine ⟨p,?_⟩
    intro i hi
    have h := survives_relabel (a:=p) (b:=phases p) w (Equiv.refl _)
      (fun _ => Iff.rfl) (fun j hj => Int.fract_eq_self.mpr (hp j hj)) i
    rw [h]; exact hg i hi
  · rintro r ⟨a,h⟩
    exact upper (phases a) r (fun j _ => phases_mem a j) h

theorem odd_gap_bound {m : ℕ} {a : ℕ → ℝ} {w c r : ℝ}
    (hm : 2 ≤ m) (ha : ∀ j<2*m+1, a j ∈ chart) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hc : c ∈ chart) (hcut : hits (2*m+1) a w c = ∅)
    (hg : ∀ i<2*m+1, r ≤ volume.real (survives (2*m+1) a w i)) :
    r ≤ shortValue m w := by
  obtain ⟨b,e,hs,he,_,_,hlen⟩ := sorted_cut ha hc hw1 hcut
  exact RealLine.gap_upper hm hs hw (fun i hi => (hlen i) ▸ hg (e i) ((he i).2 hi))

theorem attain_rows_if_fits {m : ℕ} {w : ℝ} (hm : 2≤m) (hw : 0≤w)
    (fit : (m:ℝ)*w < 1) : ∃ p : ℕ → ℝ,
    (∀ j<2*m+1, p j ∈ chart) ∧
    ∀ i<2*m+1, shortValue m w ≤ volume.real (survives (2*m+1) p w i) := by
  rcases hw.eq_or_lt with h | hwpos
  · subst w
    exact ⟨fun _ => 0, fun _ _ => ⟨le_rfl,zero_lt_one⟩, fun _ _ => by
      simp [shortValue]⟩
  let p := RealLine.twoRowsStart m w
  have hb (i : ℕ) (hi : i<2*m+1) : p i ∈ chart ∧ p i+w ≤ 1 := by
    have hs := RealLine.twoRows_mono hm hwpos
    have lo := hs (Nat.zero_le i)
    have he := hs (show i≤2*m by omega)
    have z : p 0=0 := by simp [p,RealLine.twoRowsStart,RealLine.rowB]
    have lim := RealLine.twoRows_end (w:=w) hm
    change p 0 ≤ p i at lo
    change p i ≤ p (2*m) at he
    change p (2*m)+w = _ at lim
    rw [z] at lo
    exact ⟨⟨lo,by linarith⟩,by linarith⟩
  refine ⟨p,fun j hj => (hb j hj).1,?_⟩
  intro i hi
  rw [survives_of_no_wrap (fun j hj => (hb j hj).1) (fun j hj => (hb j hj).2)]
  have h := RealLine.twoRows_survives_lower hm hwpos i hi
  convert h using 1
  unfold shortValue
  ring

end
end DoubleHits.RealCircle

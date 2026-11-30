import RealCircle
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring

/-! Closed-form witnesses on the phase circle. Coincident visits keep their
individual labels; both constructions include windows of width zero. -/
namespace DoubleHits.RealCircle
open Set MeasureTheory
noncomputable section

/-- All visits at the origin. After any deletion, the success set is the same arc. -/
theorem survives_colocated {n : ℕ} {w : ℝ} (hn : 3 ≤ n) (hw1 : w ≤ 1) (i : ℕ) :
    survives n (fun _ => 0) w i = Ico 0 w := by
  ext y
  by_cases hy : y ∈ chart
  · have r : rotate 0 y = y := by simp [rotate, not_lt.mpr hy.1]
    by_cases h : y<w
    · have allHits : hits n (fun _ => 0) w y = Finset.range n := by simp [hits,r,h]
      have pred := Finset.pred_card_le_card_erase (s:=Finset.range n) (a:=i)
      rw [Finset.card_range] at pred
      have enough : 2 ≤ ((Finset.range n).erase i).card := by omega
      simp [survives,hy,allHits,enough,hy.1,h]
    · have noHits : hits n (fun _ => 0) w y = ∅ := by simp [hits,r,h]
      simp [survives,hy,noHits,h]
  · have h : y ∉ Ico 0 w := fun q => hy ⟨q.1,q.2.trans_le hw1⟩
    simp [survives,hy,h]

theorem volume_survives_colocated {n : ℕ} {w : ℝ} (hn : 3 ≤ n) (hw : 0 ≤ w)
    (hw1 : w ≤ 1) (i : ℕ) : volume.real (survives n (fun _ => 0) w i) = w := by
  rw [survives_colocated hn hw1,Real.volume_real_Ico_of_le hw,sub_zero]

/-- There are m adjacent cells with a pair of labels at each left endpoint. -/
def pairedStart (w : ℝ) (i : ℕ) : ℝ := ((i/2 : ℕ) : ℝ)*w

private theorem pair_end {m i : ℕ} {w : ℝ} (hi : i<2*m) (hw : 0≤w) :
    pairedStart w i+w ≤ (m:ℝ)*w := by
  have hj : ((i/2:ℕ):ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show i/2+1≤m by omega)
  simpa [pairedStart,add_mul] using mul_le_mul_of_nonneg_right hj hw

theorem pairedStart_mem {m : ℕ} {w : ℝ} (hw : 0≤w) (hfit : (m:ℝ)*w≤1)
    {i : ℕ} (hi : i<2*m) : pairedStart w i ∈ chart := by
  have lo : 0 ≤ pairedStart w i := mul_nonneg (Nat.cast_nonneg _) hw
  rcases hw.eq_or_lt with rfl|hp
  · simp [pairedStart,chart]
  · exact ⟨lo,by linarith [pair_end hi hp.le]⟩

private theorem find_cell {y w : ℝ} (m : ℕ) (hy : y ∈ Ico 0 ((m:ℝ)*w)) :
    ∃ j<m, y ∈ Ico ((j:ℝ)*w) ((j:ℝ)*w+w) := by
  induction m with
  | zero => simp at hy
  | succ m ih =>
    by_cases h : y < (m:ℝ)*w
    · obtain ⟨j,hj,hc⟩ := ih ⟨hy.1,h⟩
      exact ⟨j,by omega,hc⟩
    · exact ⟨m,by omega,le_of_not_gt h,by simpa [Nat.cast_succ,add_mul] using hy.2⟩

private theorem pair_hits_in_cell {m j : ℕ} {w y : ℝ} (hj : j<m) (hw : 0≤w)
    (hy : y ∈ Ico ((j:ℝ)*w) ((j:ℝ)*w+w)) :
    RealLine.hits (2*m) (pairedStart w) w y = {2*j,2*j+1} := by
  ext i
  rw [RealLine.mem_hits]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨_,hl,hr⟩
    have eq : i/2 = j := by
      rcases lt_trichotomy (i/2) j with h|h|h
      · have h' : ((i/2:ℕ):ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i/2+1≤j by omega)
        have mul := mul_le_mul_of_nonneg_right h' hw
        simp only [add_mul,one_mul] at mul
        unfold pairedStart at hr
        linarith [hy.1]
      · exact h
      · have h' : (j:ℝ)+1 ≤ ((i/2:ℕ):ℝ) := by exact_mod_cast (show j + 1 ≤ i / 2 by omega)
        have mul := mul_le_mul_of_nonneg_right h' hw
        simp only [add_mul,one_mul] at mul
        unfold pairedStart at hl
        linarith [hy.2]
    omega
  · intro h
    have eq : i/2=j := by omega
    exact ⟨by omega,by simpa [pairedStart,eq] using hy.1,by simpa [pairedStart,eq] using hy.2⟩

/-- Deleting a visit from the paired design removes exactly its cell from
the tiled support. This remains true when the last cell ends at 1. -/
theorem survives_paired {m : ℕ} {w : ℝ} (hw : 0≤w) (hfit : (m:ℝ)*w≤1)
    {i : ℕ} (hi : i<2*m) :
    survives (2*m) (pairedStart w) w i =
      Ico 0 ((m:ℝ)*w) \ Ico (pairedStart w i) (pairedStart w i+w) := by
  rw [survives_of_no_wrap (fun _ hj => pairedStart_mem hw hfit hj)
    (fun _ hj => (pair_end hj hw).trans hfit)]
  ext y
  change (2 ≤ ((RealLine.hits (2*m) (pairedStart w) w y).erase i).card) ↔ _
  constructor
  · intro h
    obtain ⟨l,hl⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) h)
    obtain ⟨hn,hl,hr⟩ := RealLine.mem_hits.mp (Finset.mem_of_mem_erase hl)
    refine ⟨⟨(mul_nonneg (Nat.cast_nonneg _) hw).trans hl,hr.trans_le (pair_end hn hw)⟩,?_⟩
    intro hc
    have eql := pair_hits_in_cell (j:=i/2) (by omega : i/2<m) hw hc
    have active : i∈RealLine.hits (2*m) (pairedStart w) w y := RealLine.mem_hits.mpr ⟨hi,hc.1,hc.2⟩
    rw [Finset.card_erase_of_mem active,eql] at h
    simp at h
  · rintro ⟨hu,hmiss⟩
    have miss : i ∉ RealLine.hits (2*m) (pairedStart w) w y :=
      fun h => hmiss (RealLine.mem_hits.mp h).2
    obtain ⟨j,hj,hc⟩ := find_cell m hu
    rw [Finset.erase_eq_of_notMem miss,pair_hits_in_cell hj hw hc]
    simp

theorem volume_survives_paired {m : ℕ} {w : ℝ} (hw : 0≤w) (hfit : (m:ℝ)*w≤1)
    {i : ℕ} (hi : i<2*m) : volume.real (survives (2*m) (pairedStart w) w i) =
      ((m:ℝ)-1)*w := by
  have sub : Ico (pairedStart w i) (pairedStart w i+w) ⊆ Ico 0 ((m:ℝ)*w) :=
    fun _ h => ⟨(mul_nonneg (Nat.cast_nonneg _) hw).trans h.1,h.2.trans_le (pair_end hi hw)⟩
  rw [survives_paired hw hfit hi, measureReal_sdiff sub measurableSet_Ico measure_Ico_lt_top.ne,
    Real.volume_real_Ico_of_le (mul_nonneg (Nat.cast_nonneg m) hw),
    Real.volume_real_Ico_of_le (by linarith)]
  ring

#print axioms volume_survives_colocated
#print axioms volume_survives_paired
end
end DoubleHits.RealCircle

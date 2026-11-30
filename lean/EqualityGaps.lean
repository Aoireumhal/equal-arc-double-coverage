import EqualityPairs
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.GCD

/-! Algebra of cyclic spacings in monotone unit-period lifts. -/
namespace DoubleHits.RealSpacing
open Function
noncomputable section

def gap (x : ℤ → ℝ) (i : ℤ) : ℝ := x (i+1)-x i

theorem gap_period {x : ℤ → ℝ} {n : ℕ} (hp : ∀i, x (i+n)=x i+1) :
    Periodic (gap x) (n:ℤ) := by
  intro i
  simp only [gap,show i+(n:ℤ)+1=i+1+n by ring,hp]
  ring

private theorem total_step_le {x : ℤ → ℝ} {k : ℤ} {c : ℝ}
    (h : ∀i, x (i+k)-x i≤c) (i : ℤ) (t : ℕ) :
    x (i+(t:ℤ)*k)-x i≤(t:ℝ)*c := by
  induction t with
  | zero => simp
  | succ t ih =>
    have step := h (i+(t:ℤ)*k)
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    rw [show i+((t:ℤ)*k+k)=(i+(t:ℤ)*k)+k by ring]
    linarith

/-- If all k-step spacings lie below their mean k/n, each one is exactly k/n. -/
theorem span_eq_of_upper_at_mean {x : ℤ → ℝ} {n : ℕ} (hn : 0<n)
    (hp : ∀ i, x (i+n)=x i+1) (k : ℤ) {c : ℝ} (hc : (n:ℝ)*c=(k:ℝ))
    (h : ∀i, x (i+k)-x i≤c) (i : ℤ) : x (i+k)-x i=c := by
  have step := total_step_le h (i+k) (n-1)
  have nn : ((n-1:ℕ):ℤ)=(n:ℤ)-1 := by omega
  have nr : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by exact_mod_cast nn
  rw [nn,nr,show i+k+((n:ℤ)-1)*k=i+k*n by ring,shift_periods hp] at step
  rw [sub_mul,one_mul,hc] at step
  linarith [h i]

/-- The common value of constant k-step spacings is k/n. -/
theorem const_span_value {x : ℤ → ℝ} {n : ℕ} (hn : 0<n)
    (hp : ∀ i, x (i+n)=x i+1) (k : ℤ) (c : ℝ)
    (h : ∀i, x (i+k)-x i=c) : c=(k:ℝ)/(n:ℝ) := by
  have lo := total_step_le (fun i => (h i).le) 0 n
  have hi := total_step_le (x:=fun i => -x i) (k:=k) (c:= -c)
    (fun i => by linarith [h i]) 0 n
  have per : x (k*(n:ℤ))=x 0 + k := by simpa only [zero_add] using shift_periods hp 0 k
  simp only [zero_add,mul_comm (n:ℤ) k,per,mul_neg] at lo hi
  have nn : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  apply (eq_div_iff nn).2
  linarith [mul_comm (n:ℝ) c]

private theorem constant_of_period_one {f : ℤ → ℝ} (h : Periodic f 1) (i : ℤ) :
    f i=f 0 := by simpa using h.int_mul_eq i

/-- A pair of coprime periods forces a single gap size. -/
theorem constant_of_coprime_periods {f : ℤ → ℝ} {n k : ℕ} (hn : Periodic f (n:ℤ))
    (hk : Periodic f (k:ℤ)) (hc : Nat.Coprime n k) (i : ℤ) : f i=f 0 := by
  have hp := (hn.int_mul (Nat.gcdA n k)).add_period (hk.int_mul (Nat.gcdB n k))
  have eq := Nat.gcd_eq_gcd_ab n k
  rw [show Nat.gcd n k=1 from hc] at eq
  simp only [Int.cast_id] at hp
  rw [mul_comm (Nat.gcdA n k) _,mul_comm (Nat.gcdB n k) _,←eq] at hp
  exact constant_of_period_one hp i

theorem finite_to_period {f : ℤ → ℝ} {n : ℕ} (hn : 0<n) (hp : Periodic f (n:ℤ))
    (h : ∀j:ℕ, j<n → f (j:ℤ)=f 0) (i : ℤ) : f i=f 0 := by
  let t := i % (n:ℤ)
  have npos : 0<(n:ℤ) := by exact_mod_cast hn
  have lo : 0≤t := Int.emod_nonneg _ npos.ne'
  have hi : t<(n:ℤ) := Int.emod_lt_of_pos _ npos
  have tt : (t.toNat:ℤ)=t := Int.toNat_of_nonneg lo
  have h0 := h t.toNat (by omega)
  rw [tt] at h0
  have e : t+(i/(n:ℤ))*(n:ℤ)=i := by
    dsimp [t]
    rw [mul_comm]
    exact Int.emod_add_mul_ediv ..
  calc f i = f (t+(i/(n:ℤ))*(n:ℤ)) := congrArg f e.symm
       _ = f t := by simpa only [Int.cast_id] using (hp.int_mul (i/(n:ℤ))) t
       _ = f 0 := h0

/-- Equal deletion losses are equivalent to constant adjacent-pair lengths
for odd cycle size. Each deletion loses the two incident pair lengths. -/
theorem equal_incident_iff {m : ℕ} {e : ℤ → ℝ} {L : ℕ → ℝ}
    (hp : Periodic e ((2*m+1:ℕ):ℤ))
    (form : ∀i:ℕ, i<2*m+1 → L i=e ((i:ℤ)-1)+e i) :
    (∀ i<2*m+1, ∀j<2*m+1, L i=L j) ↔ ∀i, e i=e 0 := by
  let s (i : ℤ) := e (i-1)+e i
  have ps : Periodic s ((2*m+1:ℕ):ℤ) := by
    intro i
    simp only [s,show i+((2*m+1:ℕ):ℤ)-1=i-1+((2*m+1:ℕ):ℤ) by ring,hp _]
  constructor
  · intro h
    have ez (i : ℤ) : s i=s 0 := finite_to_period (by omega) ps
      (fun j hj => (form j hj).symm.trans ((h j hj 0 (by omega)).trans (form 0 (by omega)))) i
    have h2 : Periodic e 2 := by
      intro i
      have he := (ez (i+1)).trans (ez (i+2)).symm
      simp only [s,show i+1-1=i by ring,show i+2-1=i+1 by ring] at he
      linarith
    have p1 := hp.sub_period (h2.int_mul (m:ℤ))
    have eq : ((2*m+1:ℕ):ℤ)-(m:ℤ)*2=1 := by push_cast; ring
    simp only [Int.cast_id,eq] at p1
    exact constant_of_period_one p1
  · intro h i hi j hj
    rw [form i hi,form j hj,h ((i:ℤ)-1),h (i:ℤ),h ((j:ℤ)-1),h (j:ℤ)]

/-- Constant consecutive triple sums are equivalent to three-periodicity of
the gaps; the common total follows from periodic normalization. -/
theorem three_period_iff {x : ℤ → ℝ} {n : ℕ} (hn : 0<n) (hp : ∀i,x (i+n)=x i+1) :
    Periodic (gap x) 3 ↔ ∀i, x (i+3)-x i=3/(n:ℝ) := by
  let s (i : ℤ) := x (i+3)-x i
  constructor
  · intro h
    have ps : Periodic s 1 := by
      intro i
      have eq := h i
      simp only [gap,show i+3+1=i+1+3 by ring] at eq
      dsimp [s]
      linarith
    have c (i : ℤ) : x (i+3)-x i=s 0 := constant_of_period_one ps i
    have val := const_span_value hn hp 3 (s 0) c
    exact fun i => by simpa using (c i).trans val
  · intro h i
    have z := (h i).trans (h (i+1)).symm
    simp only [gap,show i+3+1=i+1+3 by ring]
    linarith

theorem one_period_value {x : ℤ → ℝ} {n : ℕ} (hn : 0<n) (hp : ∀i,x (i+n)=x i+1)
    {k : ℕ} (per : Periodic (gap x) (k:ℤ)) (hc : Nat.Coprime n k) (i : ℤ) :
    gap x i=1/(n:ℝ) := by
  have c := constant_of_coprime_periods (gap_period hp) per hc
  have val := const_span_value hn hp 1 (gap x 0) c
  simpa using (c i).trans val

/-- On the 1/2-depth branch, equal losses force equally spaced starts. -/
theorem short_loss_algebra {m : ℕ} {x : ℤ → ℝ} {w : ℝ} {L : ℕ → ℝ}
    (hp : ∀i,x (i+((2*m+1:ℕ):ℤ))=x i+1)
    (form : ∀i:ℕ,i<2*m+1 →
      L i=(w-gap x ((i:ℤ)-1))+(w-gap x i)) :
    (∀i<2*m+1,∀j<2*m+1,L i=L j) ↔ ∀i, gap x i=1/((2*m+1:ℕ):ℝ) := by
  let e (i : ℤ) := w-gap x i
  have per : Periodic e ((2*m+1:ℕ):ℤ) := fun i => congrArg (fun z => w-z) (gap_period hp i)
  rw [equal_incident_iff (e:=e) per form]
  constructor
  · intro h
    have c (i : ℤ) : gap x i=gap x 0 := by have hi := h i; dsimp [e] at hi; linarith
    have val := const_span_value (by omega) hp 1 (gap x 0) c
    exact fun i => by simpa using (c i).trans val
  · intro h i
    dsimp [e]
    rw [h i,h 0]

/-- On the 2/3-depth branch, equal losses force and follow from a period
of three for the consecutive gaps. Their three-term sum is then 3/n. -/
theorem middle_loss_algebra {m : ℕ} {x : ℤ → ℝ} {w : ℝ} {L : ℕ → ℝ}
    (hp : ∀i,x (i+((2*m+1:ℕ):ℤ))=x i+1)
    (form : ∀i:ℕ,i<2*m+1 →
      L i=(x ((i:ℤ)+1)-x ((i:ℤ)-2)-w)+(x ((i:ℤ)+2)-x ((i:ℤ)-1)-w)) :
    (∀i<2*m+1,∀j<2*m+1,L i=L j) ↔ Periodic (gap x) 3 := by
  let e (i : ℤ) := x (i+2)-x (i-1)-w
  let n := 2*m+1
  have per : Periodic e (n:ℤ) := by
    intro i
    simp only [e,show i+(n:ℤ)+2=i+2+n by ring,show i+(n:ℤ)-1=i-1+n by ring]
    dsimp only [n]
    rw [hp,hp]
    ring
  have f (i : ℕ) (hi : i<n) : L i=e ((i:ℤ)-1)+e i := by
    simpa only [e,show (i:ℤ)-1+2=i+1 by ring,show (i:ℤ)-1-1=i-2 by ring] using form i hi
  rw [equal_incident_iff per f,three_period_iff (by omega : 0<2*m+1) hp]
  constructor
  · intro h
    let c := x 2-x (-1)
    have constant (i : ℤ) : x (i+3)-x i=c := by
      have hi := h (i+1)
      dsimp [e] at hi
      simp only [show i+1+2=i+3 by ring,show i+1-1=i by ring] at hi
      dsimp [c]
      linarith
    have val := const_span_value (by omega) hp 3 c constant
    exact fun i => by simpa using (constant i).trans val
  · intro h i
    have hi := h (i-1)
    have hz := h (-1)
    simp only [show i-1+3=i+2 by ring] at hi
    rw [show (-1:ℤ)+3=2 by decide] at hz
    dsimp [e]
    linarith

open MeasureTheory

/-- Circle-level equivalence on the lower envelope's no-gap branch.
The left-hand side is the equality of actual Lebesgue deletion losses. -/
theorem short_equalLoss_iff {m : ℕ} {x : ℤ → ℝ} {w : ℝ} (hx : Monotone x)
    (hp : ∀i,x (i+((2*m+1:ℕ):ℤ))=x i+1)
    (ha : ∀i:ℕ,i<2*m+1 → x i∈RealCircle.chart) (hw : w≤1)
    (one : ∀i,x (i+1)-x i≤w) (two : ∀i,w≤x (i+2)-x i) :
    (∀i<2*m+1, ∀j<2*m+1, volume.real (RealCircle.lossSet (2*m+1) (fun l => x l) w i)=
      volume.real (RealCircle.lossSet (2*m+1) (fun l => x l) w j)) ↔
      ∀i, gap x i=1/((2*m+1:ℕ):ℝ) := by
  apply short_loss_algebra hp (w:=w)
  intro i hi
  rw [circle_loss_pair_sum (by omega) hx hp ha hw hi,pairLength_short one two,
    pairLength_short one two]
  rfl

/-- Circle-level equivalence in the transition band between two and three
hits. Together with the two-step span bound this is the full gap condition. -/
theorem middle_equalLoss_iff {m : ℕ} {x : ℤ → ℝ} {w : ℝ} (hx : Monotone x)
    (hp : ∀i,x (i+((2*m+1:ℕ):ℤ))=x i+1)
    (ha : ∀i:ℕ,i<2*m+1 → x i∈RealCircle.chart) (hw : w≤1)
    (two : ∀i,x (i+2)-x i≤w) (three : ∀i,w≤x (i+3)-x i) :
    (∀i<2*m+1, ∀j<2*m+1, volume.real (RealCircle.lossSet (2*m+1) (fun l => x l) w i)=
      volume.real (RealCircle.lossSet (2*m+1) (fun l => x l) w j)) ↔
      Periodic (gap x) 3 := by
  apply middle_loss_algebra hp (w:=w)
  intro i hi
  rw [circle_loss_pair_sum (by omega) hx hp ha hw hi,pairLength_middle two three,
    pairLength_middle two three]
  simp only [show (i:ℤ)-1+2=i+1 by ring,show (i:ℤ)-1-1=i-2 by ring]

#print axioms short_equalLoss_iff
#print axioms middle_equalLoss_iff
#print axioms one_period_value
end
end DoubleHits.RealSpacing

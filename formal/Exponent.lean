import Wheel
import Accounting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Real Filter Asymptotics Finset
noncomputable section
namespace Exponent

def radius (c l m : ℝ) : ℕ := ⌈c*l*m⌉₊
def bits (B : ℕ) : ℕ := ⌈logb 2 ((B:ℝ)+1)⌉₊
def width (c l m : ℝ) (B : ℕ) := radius c l m * bits B
def factor (A c : ℝ) := 3*A*((c+1)*(2/log 2+1))

theorem dimensions (w l m c : ℝ) (B : ℕ)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hc : 0 ≤ c)
    (hw : 2 ≤ w) (el : log w = l) (bw : (B:ℝ) ≤ w) :
    (width c l m B : ℝ) ≤ ((c+1)*(2/log 2+1))*l^2*m := by
  have t : 0 < log 2 := log_pos (by norm_num)
  have pl : 0 < l := by linarith
  have pm : 0 < m := by linarith
  have r : (radius c l m : ℝ) ≤ (c+1)*l*m := by
    unfold radius
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ c*l*m by positivity),one_le_mul_of_one_le_of_one_le hl hm]
  have z : 0 ≤ log ((B:ℝ)+1) := log_nonneg (by simp)
  have u := log_le_log (show 0 < (B:ℝ)+1 by positivity)
    (show (B:ℝ)+1 ≤ w^2 by nlinarith)
  rw [log_pow,el] at u
  norm_num at u
  have s : (bits B : ℝ) ≤ (2/log 2+1)*l := by
    unfold bits logb
    apply (Nat.ceil_lt_add_one (div_nonneg z t.le)).le.trans
    have q := div_le_div_of_nonneg_right u t.le
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    exact add_le_add q hl
  unfold width
  rw [Nat.cast_mul]
  exact (mul_le_mul r s (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

theorem choose (w l m A c : ℝ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hc : 0 ≤ c)
    (hw : 2 ≤ w) (el : log w = l) (ha : 1 ≤ A) (hx : 15 ≤ w/(A*m)) :
    ∃ B : ℕ, Odd B ∧ Squarefree B ∧ w/(A*m)/3 ≤ B ∧ (B:ℝ) ≤ w/(A*m) ∧
      w/B * (width c l m B : ℝ) * l^2 ≤ factor A c*l^4*m^2 := by
  obtain ⟨_,B,_,_,_,_,odd,sq,lo,hi,_,_⟩ := Wheel.near _ hx
  have bp : (0:ℝ) < B := by linarith
  have ap : 0 < A*m := by linarith [one_le_mul_of_one_le_of_one_le ha hm]
  have r : w/(B:ℝ) ≤ 3*A*m := by
    apply (div_le_iff₀ bp).mpr
    have q := (div_le_iff₀ ap).mp (show w/(A*m) ≤ 3*B by linarith)
    nlinarith
  have bw := hi.trans (div_le_self (by linarith) (one_le_mul_of_one_le_of_one_le ha hm))
  exact ⟨B,odd,sq,lo,hi,Accounting.classicalInverse _ _ _ _ _ _ _ bp (by linarith)
    r (dimensions w l m c B hl hm hc hw el bw) (by positivity)⟩

theorem levels (L : Finset ℕ) (cost mass : ℕ → ℝ) (N w B S l K : ℝ)
    (positive : 0 < w) (bp : 0 < B) (sp : 0 ≤ S) (lp : 0 ≤ l) (kp : 0 ≤ K)
    (np : 0 ≤ N) (depth : (L.card:ℝ) ≤ K*l)
    (volume : ∀ i ∈ L, mass i ≤ K*N/(B*w))
    (classical : ∀ i ∈ L, cost i ≤ K*mass i*S*w*l) :
    ∑ i ∈ L, cost i ≤ K^3*(N/w)*(w/B*S*l^2) := by
  calc
    _ ≤ ∑ _i ∈ L, K*(K*N/(B*w))*S*w*l := by
      apply sum_le_sum
      intro i hi
      apply (classical i hi).trans
      gcongr
      exact volume i hi
    _ = (L.card:ℝ)*(K*(K*N/(B*w))*S*w*l) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ K*l*(K*(K*N/(B*w))*S*w*l) := mul_le_mul_of_nonneg_right depth (by positivity)
    _ = _ := by field_simp; ring

theorem exponent (ε : ℝ) (he : 0 < ε) :
    (fun l : ℝ => l^4 * (log l)^2) =o[atTop] (fun l => l^((4:ℝ)+ε)) := by
  have h := (isBigO_refl (fun l : ℝ => l^4) atTop).mul_isLittleO (isLittleO_log_rpow_rpow_atTop 2 he)
  apply h.congr'
  · filter_upwards with l
    simp
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  rw [Real.rpow_add hl,show l^(4:ℝ) = l^(4:ℕ) by exact_mod_cast Real.rpow_natCast l 4]

theorem classicalBound (N w l m A c K : ℝ) (np : 0 ≤ N) (kp : 0 ≤ K)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hc : 0 ≤ c) (hw : 2 ≤ w)
    (el : log w = l) (ha : 1 ≤ A) (hx : 15 ≤ w/(A*m)) :
    ∃ B : ℕ, Odd B ∧ Squarefree B ∧ w/(A*m)/3 ≤ B ∧ (B:ℝ) ≤ w/(A*m) ∧
    ∀ (L : Finset ℕ) (cost mass : ℕ → ℝ) (rest : ℝ),
    (L.card:ℝ) ≤ K*l →
    (∀ i ∈ L, mass i ≤ K*N/(B*w)) →
    (∀ i ∈ L, cost i ≤ K*mass i*width c l m B*w*l) →
    rest ≤ K*(N/w) →
    rest + ∑ i ∈ L, cost i ≤ (K+K^3*factor A c)*(N/w)*l^4*m^2 := by
  obtain ⟨B,odd,sq,lo,hi,r⟩ := choose w l m A c hl hm hc hw el ha hx
  refine ⟨B,odd,sq,lo,hi,fun L cost mass rest depth vol cl other => ?_⟩
  have wp : 0 < w := by linarith
  have bp : (0:ℝ) < B := by linarith
  have z := levels L cost mass N w B (width c l m B) l K wp bp (by positivity)
    (by linarith) kp np depth vol cl
  have u := z.trans (mul_le_mul_of_nonneg_left r (by positivity))
  have p := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=4) hl) (one_le_pow₀ (n:=2) hm)
  have v := other.trans (le_mul_of_one_le_right (by positivity) p)
  exact (add_le_add v u).trans_eq (by ring)

theorem versusSeven :
    (fun l : ℝ => l^4 * (log l)^2) =o[atTop] (fun l => l^7) := by
  apply (exponent 3 (by norm_num)).congr' (Filter.EventuallyEq.refl _ _)
  filter_upwards with l
  norm_num
  exact_mod_cast Real.rpow_natCast l 7
end Exponent

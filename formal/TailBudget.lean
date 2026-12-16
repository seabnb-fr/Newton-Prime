import Exponent
open Real Exponent Filter Asymptotics
namespace TailBudget

theorem shrink (A C w m B base : ℝ) (wp : 0 < w) (mp : 0 < m)
    (cp : 0 < C) (a : 2*C ≤ A) (b : B ≤ w/(A*m))
    (major : base ≤ C*B*m/w) : base ≤ 1/2 := by
  have ap : 0 < A := by linarith
  apply major.trans
  rw [div_le_iff₀ wp]
  calc
    _ ≤ C*(w/(A*m))*m := by gcongr
    _ = C/A*w := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ ap).mpr (by linarith)) wp.le

theorem room (w W l m D c : ℝ) (a : ℕ) (wp : 0 < w) (large : 1 ≤ w)
    (ww : 0 < W) (el : log w = l) (hm : 1 ≤ m)
    (block : log W ≤ D*l*m) (budget : D+a+2 ≤ c*log 2) :
    W*w^a*w^2 ≤ (2:ℝ)^radius c l m := by
  have ln : 0 ≤ l := el ▸ log_nonneg large
  have lm : l ≤ l*m := le_mul_of_one_le_right ln hm
  have t := mul_le_mul_of_nonneg_right budget (show 0 ≤ l*m by positivity)
  have z := mul_le_mul_of_nonneg_right (Nat.le_ceil (c*l*m)) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,el]
  norm_num
  unfold radius
  nlinarith [mul_le_mul_of_nonneg_left lm (Nat.cast_nonneg a : (0:ℝ) ≤ a)]

theorem fallback (w W H T base : ℝ) (R a : ℕ)
    (wp : 0 < w) (ww : 0 < W) (tp : 0 ≤ T)
    (bp : 0 ≤ base) (half : base ≤ 1/2)
    (tail : H ≤ T*base^R) (space : W*w^a*w^2 ≤ (2:ℝ)^R) :
    H*(W*w^a) ≤ T/w^2 := by
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ T*(1/2:ℝ)^R*(W*w^a)*w^2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact tail.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp half R) tp)
    _ = T*((W*w^a*w^2)/2^R) := by rw [div_pow,one_pow]; ring
    _ ≤ T := mul_le_of_le_one_right tp ((div_le_one (by positivity)).mpr space)

theorem logScale (a : ℕ) :
    (fun w : ℝ => (log w)^a) =o[atTop] (fun w => w) := by
  apply (isLittleO_log_rpow_rpow_atTop (a:ℝ) (by norm_num : (0:ℝ) < 1)).congr'
  · filter_upwards with w
    simp
  filter_upwards with w
  simp

theorem sizeHypothesis :
    (fun w : ℝ => (log w)^5*(log (log w))^5) =o[atTop] (fun w => w) := by
  apply IsBigO.trans_isLittleO _ (logScale 10)
  apply isBigO_iff.mpr
  refine ⟨1,?_⟩
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with w h
  have p := log_nonneg h
  have r : 0 < log w := by linarith
  have le : log (log w) ≤ log w := by linarith [log_le_sub_one_of_pos r]
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul,
    show (10:ℕ)=5+5 by rfl,pow_add]
  gcongr
end TailBudget

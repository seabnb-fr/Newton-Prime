import Bias
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Finset Filter Topology Bias
namespace Energy

def chunk (N H k : ℕ) := bias (min ((k+1)*H) N) - bias (min (k*H) N)
def energy (N H : ℕ) := ∑ k ∈ range (N/H+1), (chunk N H k)^2

theorem telescope (N H : ℕ) (p : 0 < H) :
    ∑ k ∈ range (N/H+1), chunk N H k = bias N := by
  have t := sum_range_sub (fun k => bias (min (k*H) N)) (N/H+1)
  have l := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self (N/H))
  simpa [chunk,min_eq_right l.le,show bias 0 = 0 by simp [bias]] using t

theorem bound (N H : ℕ) (p : 0 < H) :
    (bias N)^2 ≤ ((N/H:ℕ)+1:ℝ) * energy N H := by
  have a := sum_mul_sq_le_sq_mul_sq (range (N/H+1)) (fun _ => (1:ℝ)) (chunk N H)
  simpa [energy,telescope N H p] using a

theorem density (C : ℝ) (cp : 0 < C)
    (avg : ∀ H : ℕ, 0 < H → ∀ᶠ N : ℕ in atTop, energy N H ≤ C*N) :
    Tendsto (fun n : ℕ => count n / (n:ℝ)) atTop (𝓝 (1/2 : ℝ)) := by
  rw [densityLimit]
  intro ε ep
  obtain ⟨H,h⟩ := exists_nat_gt (2*C/ε^2)
  have hp : (0:ℝ) < H := lt_trans (by positivity) h
  have p : 0 < H := by exact_mod_cast hp
  obtain ⟨K,hK⟩ := eventually_atTop.1 (avg H p)
  refine ⟨K+H,fun N hn => ?_⟩
  have le : (H:ℝ) ≤ N := by exact_mod_cast (show H ≤ N by omega)
  have d : ((N/H:ℕ):ℝ)*H ≤ N := by exact_mod_cast Nat.div_mul_le_self N H
  have r := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp h
  have s : (((N/H:ℕ):ℝ)+1)*C ≤ ε^2*N := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = (((N/H:ℕ):ℝ)*H+H)*C := by ring
      _ ≤ (2*N)*C := mul_le_mul_of_nonneg_right (by linarith) cp.le
      _ = (2*C)*N := by ring
      _ ≤ (H*ε^2)*N := mul_le_mul_of_nonneg_right r.le (by positivity)
      _ = _ := by ring
  have z := (bound N H p).trans (mul_le_mul_of_nonneg_left (hK N (by omega)) (by positivity))
  have a := mul_le_mul_of_nonneg_right s (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have q : |bias N|^2 ≤ (ε*N)^2 := by rw [sq_abs]; nlinarith
  exact le_of_sq_le_sq q (by positivity)
end Energy

import Mathlib.Data.Real.Basic
import Scan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Transfer Finset Enumeration
namespace Accounting
variable {I C J : Type} [Fintype J] (A : Finset I → C) (R : ℕ)
noncomputable def failed (T : ℕ → Block I J) (n : ℕ) :=
  ((range n).filter (fun k => weight (proposed A R (A ∘ T k)) ≠ weight (T k))).card
def heavy (T : ℕ → Block I J) (R n : ℕ) :=
  ∑ k ∈ range n, (univ.filter (fun j => R < (T k j).card)).card

theorem fallback (ok : LightCorrect A R) (T : ℕ → Block I J) (n N w B W p a : ℕ)
    (tail : heavy T R n * (B*2^R) ≤ a*N)
    (budget : w * (W*p) ≤ B*2^R) :
    w * (failed A R T n * (W*p)) ≤ a*N := by
  have bound : failed A R T n ≤ heavy T R n := failuresBound _ _ ok _ _
  rw [mul_left_comm]
  exact (Nat.mul_le_mul bound budget).trans tail

theorem aggregate (ok : LightCorrect A R) (T : ℕ → Block I J) (n N w B W p a : ℕ)
    (tail : heavy T R n * (B*2^R) ≤ a*N)
    (budget : w * (W*p) ≤ B*2^R)
    (work bulk output scan prep K : ℕ)
    (charge : work ≤ prep + bulk + scan + output + failed A R T n * (W*p))
    (arithmetic : w*bulk ≤ K*N)
    (listing : w*output ≤ K*N)
    (setup : w*prep ≤ K*N)
    (packed : w*scan ≤ K*N) : w*work ≤ (4*K+a)*N := by
  have z := fallback A R ok T n N w B W p a tail budget
  have costs := Nat.mul_le_mul_left w charge
  simp only [mul_add] at costs
  rw [add_mul,mul_assoc]
  omega

theorem classicalInverse (w B S l m b s : ℝ)
    (p : 0 < B) (q : 0 < w)
    (ratio : w/B ≤ b*m) (width : S ≤ s*l^2*m) (s0 : 0 ≤ S) :
    w/B*S*l^2 ≤ b*s*l^4*m^2 := by
  calc
    _ ≤ b*m*(s*l^2*m)*l^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul ratio width s0 (le_trans (by positivity) ratio)) (sq_nonneg _)
    _ = _ := by ring
end Accounting

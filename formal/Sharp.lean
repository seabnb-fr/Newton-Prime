import Wheel
namespace Wheel
theorem sharp (c L : ℝ) (hc : 1/3 < c) :
    ∃ (X : ℝ) (q : ℕ), L < X ∧ 15 ≤ X ∧ 2 < q ∧ Nat.Prime q ∧
      (P q : ℝ) ≤ X ∧ X < (P (q+1) : ℝ) ∧
      ∀ B : ℕ, (B = P q ∨ ∃ p ∈ factors q, p*B = P (q+1)) → (B : ℝ) < c*X := by
  let H := max (max 16 (L+1)) (3*c/(3*c-1))
  have a : 16 ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have b : L+1 ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have d : 3*c/(3*c-1) ≤ H := le_max_right _ _
  obtain ⟨q,hq,pq,_,h⟩ := bracket H (by linarith)
  have gap := (div_lt_iff₀ (show 0 < 3*c-1 by linarith)).mp (lt_of_le_of_lt d h)
  have eq : P (q+1) = P q * q := by rw [step,if_pos ⟨hq,pq⟩]
  have low : 3*P q ≤ P (q+1) := by
    rw [eq,mul_comm]
    exact Nat.mul_le_mul_left _ hq
  have bound : 3*(P q : ℝ) ≤ P (q+1) := by exact_mod_cast low
  refine ⟨(P (q+1):ℝ)-1,q,by linarith,by linarith,hq,pq,by linarith,by linarith,?_⟩
  rintro B (rfl|⟨p,hp,e⟩)
  · linarith
  have m : 3*B ≤ P (q+1) := by
    rw [← e]
    exact Nat.mul_le_mul_right _ (Finset.mem_filter.mp hp).2.1
  have u : 3*(B:ℝ) ≤ P (q+1) := by exact_mod_cast m
  linarith
end Wheel

import Accounting
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Theta
open Filter Asymptotics Transfer Accounting Enumeration
namespace Growth
abbrev width (N : ℕ) := Nat.log 2 N

-- Instance sizes, alphabet and sparsity may all vary with the input.
structure Ledger (N work K a : ℕ) where
  I : Type
  J : Type
  C : Type
  [finite : Fintype J]
  A : Finset I → C
  R : ℕ
  ok : LightCorrect A R
  T : ℕ → Block I J
  n : ℕ
  B : ℕ
  W : ℕ
  p : ℕ
  bulk : ℕ
  output : ℕ
  scan : ℕ
  prep : ℕ
  tail : heavy T R n * (B*2^R) ≤ a*N
  budget : width N * (W*p) ≤ B*2^R
  charge : work ≤ prep + bulk + scan + output + failed A R T n * (W*p)
  arithmetic : width N * bulk ≤ K*N
  listing : width N * output ≤ K*N
  setup : width N * prep ≤ K*N
  packed : width N * scan ≤ K*N

theorem upper {N work K a : ℕ} (h : Ledger N work K a) :
    width N * work ≤ (4*K+a)*N := by
  letI := h.finite
  exact aggregate h.A h.R h.ok h.T h.n N _ h.B h.W h.p a h.tail h.budget
    work h.bulk h.output h.scan h.prep K h.charge h.arithmetic h.listing h.setup h.packed

theorem theta (work : ℕ → ℕ) (K a D : ℕ)
    (accounts : ∀ᶠ N in atTop, Nonempty (Ledger N (work N) K a))
    (printing : ∀ᶠ N in atTop, N ≤ D * work N * width N) :
    (fun N => (work N : ℝ)) =Θ[atTop] (fun N => (N:ℝ) / width N) := by
  constructor
  · apply isBigO_iff.mpr
    refine ⟨((4*K+a:ℕ):ℝ),?_⟩
    filter_upwards [accounts,eventually_ge_atTop 2] with N h hn
    obtain ⟨z⟩ := h
    have pos : 0 < (width N : ℝ) := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hn
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
      ← mul_div_assoc,le_div_iff₀ pos,mul_comm (work N:ℝ)]
    exact_mod_cast upper z
  apply isBigO_iff.mpr
  refine ⟨D,?_⟩
  filter_upwards [printing,eventually_ge_atTop 2] with N h hn
  have pos : 0 < (width N : ℝ) := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hn
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),div_le_iff₀ pos]
  exact_mod_cast h

theorem sufficient (w W p B R s t : ℕ) (b : 1 ≤ B)
    (block : W ≤ w^s) (poly : p ≤ w^t)
    (room : (Nat.log 2 w + 1)*(s+t+1) ≤ R) :
    w * (W*p) ≤ B*2^R := by
  calc
    _ ≤ w*(w^s*w^t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul block poly)
    _ = w^(s+t+1) := by rw [pow_succ,pow_add,mul_comm]
    _ ≤ (2^(Nat.log 2 w+1))^(s+t+1) := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w).le _
    _ ≤ B*2^R := by
      rw [← pow_mul]
      exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) room) (Nat.le_mul_of_pos_left _ b)
end Growth

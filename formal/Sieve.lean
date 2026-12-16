import Erasure
import Mathlib.Data.Nat.Prime.Defs
open Finset Packets Binary
namespace Sieve

def keep (P : Finset ℕ) (x : ℕ) := 2 ≤ x ∧ ∀ p ∈ P, p*p ≤ x → ¬ p ∣ x
instance (P : Finset ℕ) (x : ℕ) : Decidable (keep P x) := by unfold keep; infer_instance

def sieve (N : ℕ) : Finset ℕ :=
  if h : 1 < N then (range (N+1)).filter (keep (sieve N.sqrt)) else ∅
termination_by N
decreasing_by exact Nat.sqrt_lt_self h

theorem test (N x : ℕ) (P : Finset ℕ) (ok : ∀ p, p ∈ P ↔ p ≤ N.sqrt ∧ Nat.Prime p)
    (le : x ≤ N) : keep P x ↔ Nat.Prime x := by
  constructor
  · intro h
    by_contra np
    have pos := h.1
    have b := Nat.minFac_sq_le_self (by omega : 0 < x) np
    have m : x.minFac ∈ P := (ok _).mpr ⟨Nat.le_sqrt'.mpr (b.trans le),Nat.minFac_prime (by omega)⟩
    exact h.2 _ m (by simpa [pow_two] using b) (Nat.minFac_dvd x)
  intro pr
  refine ⟨pr.two_le,?_⟩
  intro p hp b
  exact (Nat.prime_def_le_sqrt.mp pr).2 p ((ok p).mp hp).2.two_le (Nat.le_sqrt.mpr b)
theorem correct (N : ℕ) : ∀ x, x ∈ sieve N ↔ x ≤ N ∧ Nat.Prime x := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x
    rw [sieve]
    split
    · next h =>
      rw [mem_filter,mem_range,Nat.lt_succ_iff]
      exact and_congr_right (fun le => test N x _ (ih _ (Nat.sqrt_lt_self h)) le)
    · next h =>
      simp
      intro le pr
      have := pr.two_le
      omega

variable {I : Type} [DecidableEq I]
def marks (label : I → ℕ) (s : Finset I) (p : ℕ) :=
  s.filter (fun i => p*p ≤ label i ∧ p ∣ label i)
def ordinary (label : I → ℕ) (s : Finset I) (P : List ℕ) (x : Word I) :=
  P.foldl (fun v p => clear (marks label s p) v) x
def encoded (A : Word I ≃ₗ[F] Word I) (label : I → ℕ) (s : Finset I)
    (P : List ℕ) (x : Word I) :=
  P.foldl (fun v p => project A (marks label s p) v) x

theorem invariant (A : Word I ≃ₗ[F] Word I) (label : I → ℕ) (s : Finset I)
    (P : List ℕ) (x : Word I) : encoded A label s P (A x) = A (ordinary label s P x) := by
  unfold encoded ordinary
  induction P generalizing x with
  | nil => rfl
  | cons p P ih =>
    simp only [List.foldl_cons,project,A.symm_apply_apply]
    exact ih _

theorem survives (label : I → ℕ) (s : Finset I) (P : List ℕ) (x : Word I) (i : I) (m : i ∈ s) :
    ordinary label s P x i = 1 ↔ x i = 1 ∧ ∀ p ∈ P, p*p ≤ label i → ¬ p ∣ label i := by
  unfold ordinary
  induction P generalizing x with
  | nil => simp
  | cons p P ih =>
    rw [List.foldl_cons,ih]
    simp only [clear,marks,mem_filter,m,true_and,List.forall_mem_cons]
    split <;> (try simp only [zero_ne_one,false_and]) <;> tauto

theorem packet (A : Word I ≃ₗ[F] Word I) (label : I → ℕ) (s : Finset I)
    (N : ℕ) (x : Word I) (init : ∀ i ∈ s, x i = 1 ↔ 2 ≤ label i ∧ label i ≤ N)
    (P : List ℕ) (visit : ∀ p, p ∈ P ↔ p ∈ sieve N.sqrt) (i : I) (m : i ∈ s) :
    A.symm (encoded A label s P (A x)) i = 1 ↔ label i ≤ N ∧ Nat.Prime (label i) := by
  rw [invariant,A.symm_apply_apply,survives _ _ _ _ _ m,init i m]
  simp only [visit]
  by_cases le : label i ≤ N
  · rw [← test N _ _ (correct N.sqrt) le]
    simp [keep,le]
  simp [le]
end Sieve

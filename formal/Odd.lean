import Sparse
import Mathlib.FieldTheory.Finite.Basic
open Finset
namespace Compression
variable {I K : Type} [DecidableEq I] [Field K] (x : I → K)
theorem eliminate (inj : Function.Injective x) (nz : ∀ i, x i ≠ 0)
    (S : Finset I) (a : I → K)
    (van : ∀ n, 0 < n → n ≤ S.card → ∑ i ∈ S, a i * x i ^ n = 0) :
    ∀ i ∈ S, a i = 0 := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    intro i hi
    by_cases h : ∃ j ∈ S, j ≠ i
    · obtain ⟨j,hj,ne⟩ := h
      let b := fun k => a k * (x k - x j)
      have v : ∀ n, 0 < n → n ≤ (S.erase j).card →
          ∑ k ∈ S.erase j, b k * x k ^ n = 0 := by
        intro n hn le
        rw [card_erase_of_mem hj] at le
        have eq := add_sum_erase S (fun k => b k * x k ^ n) hj
        have bj : b j = 0 := by simp [b]
        simp only [bj,zero_mul,zero_add] at eq
        rw [eq]
        calc
          _ = ∑ k ∈ S, (a k*x k^(n+1) - x j * (a k*x k^n)) := by
            apply sum_congr rfl
            intro k _
            unfold b
            ring
          _ = 0 := by
            rw [sum_sub_distrib,← mul_sum,van _ (by omega) (by omega),van _ hn (by omega)]
            simp
      have zero := ih _ (erase_ssubset hj) b v i (mem_erase.mpr ⟨ne.symm,hi⟩)
      exact (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr (inj.ne ne.symm))
    have e : S = {i} := by
      ext k
      simp only [mem_singleton]
      exact ⟨fun hk => by_contra fun ne => h ⟨k,hk,ne⟩,fun eq => eq.symm ▸ hi⟩
    have v := van 1 (by decide) (card_pos.mpr ⟨i,hi⟩)
    simpa [e,nz] using v
variable [CharP K 2]
theorem oddInjective (inj : Function.Injective x) (nz : ∀ i, x i ≠ 0)
    (s t : Finset I) (R : ℕ) (hs : s.card ≤ R) (ht : t.card ≤ R)
    (syndrome : ∀ j < R, ∑ i ∈ s, x i^(2*j+1) = ∑ i ∈ t, x i^(2*j+1)) :
    s = t := by
  have full (n : ℕ) (lo : 0 < n) (hi : n ≤ 2*R) :
      ∑ i ∈ s, x i^n = ∑ i ∈ t, x i^n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases (show n = n/2*2 ∨ n = 2*(n/2)+1 by omega) with e|e
      · have u := congrArg (fun z : K => z^2) (ih (n/2) (by omega) (by omega) (by omega))
        simp only [sum_pow_char,← pow_mul,← e] at u
        exact u
      rw [e]
      exact syndrome _ (by omega)
  let a := fun i => (if i ∈ s then (1:K) else 0) - (if i ∈ t then 1 else 0)
  have v (n) (hn : 0 < n) (le : n ≤ (s ∪ t).card) :
      ∑ i ∈ s ∪ t, a i * x i^n = 0 := by
    have := card_union_le s t
    simp only [a,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_mem,
      inter_eq_right.mpr (show s ⊆ s ∪ t from subset_union_left),
      inter_eq_right.mpr (show t ⊆ s ∪ t from subset_union_right)]
    exact sub_eq_zero.mpr (full _ hn (by omega))
  have eq := eliminate x inj nz _ a v
  ext i
  by_cases u : i ∈ s <;> by_cases z : i ∈ t
  · simp [u,z]
  · have := eq i (mem_union.mpr (.inl u)); simp [a,u,z] at this
  · have := eq i (mem_union.mpr (.inr z)); simp [a,u,z] at this
  · simp [u,z]
open Moments
variable {w : ℕ}
def label (β : Fin w → K) (y : Mask w) := ∑ i ∈ y, β i
theorem factor (β : Fin w → K) (E : Finset ℕ) (T : Mask w) :
    ∃ c : Mask w → K, (∀ U, T.card + E.card < U.card → c U = 0) ∧
    ∀ y : Mask w, (if T ⊆ y then label β y ^ (∑ k ∈ E, 2^k) else 0) =
      ∑ U : Mask w, if U ⊆ y then c U else 0 := by
  classical
  induction E using Finset.induction_on generalizing T with
  | empty =>
    refine ⟨fun U => if U = T then 1 else 0,?_,?_⟩
    · intro U h; simp [show U ≠ T by rintro rfl; simp at h]
    intro y
    rw [sum_eq_single T]
    · simp
    · intro U _ ne; simp [ne]
    · simp
  | @insert k E hk ih =>
    choose c hc eq using ih
    refine ⟨fun U => ∑ i : Fin w, β i ^ (2^k) * c (insert i T) U,?_,?_⟩
    · intro U h
      rw [card_insert_of_not_mem hk] at h
      apply sum_eq_zero
      intro i _
      have := card_insert_le i T
      rw [hc _ _ (by omega),mul_zero]
    intro y
    rw [sum_insert hk,pow_add,show label β y ^ (2^k) = ∑ i ∈ y, β i ^ (2^k) from
      sum_pow_char_pow 2 k _ _,← sum_filter]
    rw [sum_comm]
    simp only [← mul_sum,sum_filter,← eq]
    by_cases h : T ⊆ y
    · simp [insert_subset_iff,h,sum_mul,ite_mul,mul_ite,sum_ite_mem]
    · simp [insert_subset_iff,h]
theorem momentRows (β : Fin w → K) (E : Finset ℕ) :
    ∃ c : Mask w → K, ∀ s : Family w,
      ∑ y ∈ s, label β y ^ (∑ k ∈ E, 2^k) =
      ∑ U ∈ layers w E.card, if row s U then c U else 0 := by
  obtain ⟨c,hc,eq⟩ := factor β E ∅
  refine ⟨c,?_⟩
  intro s
  simp only [empty_subset,if_true] at eq
  simp_rw [eq]
  rw [sum_comm]
  unfold layers
  rw [sum_filter]
  apply sum_congr rfl
  intro U _
  by_cases h : U.card ≤ E.card
  · rw [if_pos h,← sum_filter,sum_const,nsmul_eq_mul]
    change (↑(hits s U).card : K)*c U = _
    rw [CharP.cast_eq_mod K 2]
    simp only [row,decide_eq_true_eq]
    rcases (show (hits s U).card%2 = 0 ∨ (hits s U).card%2 = 1 by omega) with z|z <;> simp [z]
  simp [h,hc U (by simp; omega)]
end Compression

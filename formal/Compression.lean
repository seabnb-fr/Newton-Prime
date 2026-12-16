import Restricted
import Replication
import Mathlib.LinearAlgebra.Dimension.RankNullity
open Binary Finset Transfer Moments Replication
namespace Compression
theorem bits (n d : ℕ) (h : n < 2^d) :
    ∃ E ⊆ range d, value E = n := by
  induction d generalizing n with
  | zero =>
    exact ⟨∅,empty_subset _,by simp [value,show n = 0 by omega]⟩
  | succ d ih =>
    rw [pow_succ] at h
    by_cases small : n < 2^d
    · obtain ⟨E,s,u⟩ := ih n small
      exact ⟨E,s.trans (range_mono (Nat.le_succ _)),u⟩
    obtain ⟨E,s,u⟩ := ih (n-2^d) (by omega)
    have ne : d ∉ E := fun m => (lt_irrefl d) (mem_range.mp (s m))
    refine ⟨insert d E,by rw [range_add_one]; exact Finset.insert_subset_insert d s,?_⟩
    unfold value at *
    rw [sum_insert ne,u]
    omega

theorem oddBits (R j : ℕ) (hj : j < R) : ∃ E : Finset ℕ,
    E.card ≤ Nat.log 2 R+1 ∧ value E = 2*j+1 := by
  let d := Nat.log 2 R+1
  have b : R < 2^d := Nat.lt_pow_succ_log_self (by decide) R
  obtain ⟨E,s,h⟩ := bits (2*j+1) (d+1) (by rw [pow_succ]; omega)
  have sum (m : ℕ) : value (range m)+1 = 2^m := by
    unfold value
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  have ne : E ≠ range (d+1) := by
    intro eq
    rw [eq] at h
    have := sum (d+1)
    rw [pow_succ] at this
    omega
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨s,ne⟩)
  rw [card_range] at lt
  exact ⟨E,Nat.le_of_lt_succ lt,h⟩

variable {w : ℕ} {K : Type} [Field K] [CharP K 2]
theorem throughRows (β : Fin w → K) (R j : ℕ) (hj : j < R) :
    ∃ c : Mask w → K, ∀ s : Family w,
      ∑ y ∈ s, label β y ^ (2*j+1) =
      ∑ U ∈ layers w (degree w R), if row s U then c U else 0 := by
  obtain ⟨E,le,e⟩ := oddBits R j hj
  obtain ⟨c,h⟩ := momentRows β E
  refine ⟨fun U => if U.card ≤ E.card then c U else 0,?_⟩
  intro s
  rw [← e,value,h]
  unfold layers
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro U _
  have bound : U.card ≤ w := by simpa using card_le_univ U
  by_cases a : U.card ≤ E.card
  · have u : U.card ≤ degree w R := le_min bound (a.trans le)
    simp [a,u]
  simp [a]

variable [Module F K]
omit [CharP K 2] in
theorem labels (β : Fin w → K) (li : LinearIndependent F β) :
    Function.Injective (label β) := by
  let coef (T : Mask w) := fun i => if i ∈ T then (1:F) else 0
  have rep (T : Mask w) : ∑ i, coef T i • β i = label β T := by
    simp [coef,ite_smul,sum_ite_mem,label]
  intro s t eq
  have h := Fintype.linearIndependent_iffₛ.mp li (coef s) (coef t) (by rw [rep,rep,eq])
  ext i
  have := h i
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [coef,a,b] at this ⊢

theorem codeCorrect {I : Type} (β : Fin w → K) (li : LinearIndependent F β)
    (lab : I → Mask w) (inj : Function.Injective lab) (nz : ∀ i, lab i ≠ ∅) (R : ℕ) :
    LightCorrect (oddCode (label β ∘ lab) R) R := by
  apply oddCorrect _ _ ((labels β li).comp inj)
  intro i h
  exact nz i (labels β li (by simpa [label] using h))
end Compression

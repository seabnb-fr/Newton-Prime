import Fixed
import Odd
open Finset
namespace Transfer
variable {I C : Type} (code : Finset I → C) (R : ℕ)
def LightCorrect := ∀ s t, s.card ≤ R → t.card ≤ R → code s = code t → s = t
noncomputable def decode (v : C) : Finset I := by
  classical
  exact if h : ∃ s, s.card ≤ R ∧ code s = v then h.choose else ∅
theorem oneSided (ok : LightCorrect code R) (s : Finset I) :
    (s.card ≤ R → decode code R (code s) = s) ∧
    (R < s.card → (decode code R (code s)).card < s.card) := by
  unfold decode
  split
  · next h =>
      exact ⟨fun hs => ok _ _ h.choose_spec.1 hs h.choose_spec.2,
        fun hs => lt_of_le_of_lt h.choose_spec.1 hs⟩
  · next h =>
      exact ⟨fun hs => (h ⟨s,hs,rfl⟩).elim,fun hs => by rw [card_empty]; omega⟩
theorem certify {J : Type} (ok : LightCorrect code R) (B : Finset J) (s : J → Finset I) :
    (∑ j ∈ B, (decode code R (code (s j))).card) = (∑ j ∈ B, (s j).card) ↔
      ∀ j ∈ B, decode code R (code (s j)) = s j := by
  constructor
  · intro h j hj
    by_cases small : (s j).card ≤ R
    · exact (oneSided _ _ ok _).1 small
    have le (i : J) (_ : i ∈ B) : (decode code R (code (s i))).card ≤ (s i).card := by
      by_cases hi : (s i).card ≤ R
      · rw [(oneSided _ _ ok _).1 hi]
      exact ((oneSided _ _ ok _).2 (by omega)).le
    exact (ne_of_lt (sum_lt_sum le ⟨j,hj,(oneSided _ _ ok _).2 (by omega)⟩) h).elim
  exact fun h => sum_congr rfl fun j hj => congrArg card (h j hj)
open Moments
def rows (w d : ℕ) (s : Family w) := fun U : ↥(layers w d) => row s U.val
theorem rowCode (w d R : ℕ) (h : R < 2^d) : LightCorrect (rows w d) R := by
  intro s t hs ht eq
  exact bounded s t (hs.trans_lt h) (ht.trans_lt h) fun U hu => congrFun eq ⟨U,hu⟩
def oddCode {K : Type} [Field K] (x : I → K) (R : ℕ) (s : Finset I) :=
  fun i : Fin R => ∑ j ∈ s, x j ^ (2*i.val+1)
theorem oddCorrect {K : Type} [Field K] [CharP K 2] (x : I → K)
    (inj : Function.Injective x) (nz : ∀ i, x i ≠ 0) : LightCorrect (oddCode x R) R := by
  classical
  intro s t hs ht eq
  exact Compression.oddInjective x inj nz s t R hs ht fun i hi => congrFun eq ⟨i,hi⟩
end Transfer

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Newton
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Log
open Finset
open scoped symmDiff
namespace Moments
abbrev Mask (w : ℕ) := Finset (Fin w)
abbrev Family (w : ℕ) := Finset (Mask w)
variable {w : ℕ} (s t : Family w) (T : Mask w)
def hits := s.filter (fun y => T ⊆ y)
def row := decide ((hits s T).card % 2 = 1)
def layers (w d : ℕ) : Family w := univ.filter (fun U => U.card ≤ d)
@[simp] theorem level {d : ℕ} : T ∈ layers w d ↔ T.card ≤ d := by simp [layers]
@[simp] theorem constant : hits s ∅ = s := by ext; simp [hits]
theorem deltaCard : (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have e : s ∆ t = (s ∪ t) \ (s ∩ t) := by
    ext; simp only [mem_symmDiff,mem_sdiff,mem_union,mem_inter]; tauto
  rw [e]
  have h := card_sdiff_add_card_eq_card (show s ∩ t ⊆ s ∪ t from inter_subset_left.trans subset_union_left)
  have := card_union_add_card_inter s t
  omega
theorem agree : row s T = row t T ↔ (hits (s ∆ t) T).card % 2 = 0 := by
  have e : hits (s ∆ t) T = hits s T ∆ hits t T := by
    ext; simp only [hits,mem_filter,mem_symmDiff]; tauto
  rw [e]
  simp only [row,decide_eq_decide]
  have := deltaCard (hits s T) (hits t T)
  omega
theorem distance (d : ℕ) (ne : s.Nonempty)
    (zero : ∀ U : Mask w, U.card ≤ d → (hits s U).card % 2 = 0) :
    2^(d+1) ≤ s.card := by
  induction d generalizing s
  all_goals
    have even := zero ∅ (by simp)
    rw [constant] at even
    have pos := card_pos.mpr ne
    have big : 1 < s.card := by omega
  case zero => exact big
  case succ d ih =>
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp big
    obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ x ↔ i ∈ y) := by
      by_contra! h
      exact xy (Finset.ext h)
    let a := hits s {i}
    have sub : a ⊆ s := filter_subset _ _
    have ha : a.Nonempty ∧ (s \ a).Nonempty := by
      have ex : x ∈ a ↔ i ∈ x := by simp [a,hits,hx]
      have ey : y ∈ a ↔ i ∈ y := by simp [a,hits,hy]
      by_cases h : i ∈ x
      · exact ⟨⟨x, ex.mpr h⟩, y, mem_sdiff.mpr ⟨hy,by tauto⟩⟩
      · exact ⟨⟨y, by tauto⟩, x, mem_sdiff.mpr ⟨hx,by tauto⟩⟩
    have za : ∀ U : Mask w, U.card ≤ d → (hits a U).card % 2 = 0 := by
      intro U hu
      have e : hits a U = hits s (insert i U) := by
        ext; simp [a,hits,insert_subset_iff,and_assoc]
      rw [e]
      exact zero _ ((card_insert_le _ _).trans (Nat.succ_le_succ hu))
    have l := ih a ha.1 za
    have r := ih _ ha.2 (by
      intro U hu
      have e : hits (s \ a) U = hits s U \ hits a U := by
        ext; simp only [hits,mem_filter,mem_sdiff]; tauto
      rw [e]
      have eq := card_sdiff_add_card_eq_card (show hits a U ⊆ hits s U from fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
      have := zero U (by omega)
      have := za U hu
      omega)
    rw [pow_succ]
    have := card_sdiff_add_card_eq_card sub
    omega
theorem recover {d : ℕ} (size : (s ∆ t).card < 2^(d+1))
    (eq : ∀ U ∈ layers w d, row s U = row t U) : s = t := by
  by_contra h
  have ne : (s ∆ t).Nonempty := by
    by_contra hn
    apply h
    ext x
    have m : x ∉ s ∆ t := fun e => hn ⟨x,e⟩
    rw [mem_symmDiff] at m
    tauto
  exact not_le_of_gt size (distance _ d ne fun U hu => (agree ..).mp (eq U ((level U).mpr hu)))
theorem bounded {d : ℕ} (hs : s.card < 2^d) (ht : t.card < 2^d)
    (eq : ∀ U ∈ layers w d, row s U = row t U) : s = t := by
  apply recover s t _ eq
  have := deltaCard s t
  rw [pow_succ]
  omega
theorem cube (U : Mask w) : (hits T.powerset U).card % 2 = 0 ↔ U ≠ T := by
  by_cases h : U ⊆ T
  · have e : hits T.powerset U = Icc U T := by ext; simp [hits,and_comm]
    rw [e,card_Icc_finset h]
    by_cases g : U = T
    · simp [g]
    have lt := card_lt_card (show U ⊂ T from ⟨h,fun r => g (Subset.antisymm h r)⟩)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show T.card - U.card ≠ 0 by omega)
    rw [hk,pow_succ]
    simp [g]
  · have e : hits T.powerset U = ∅ := by
      ext x
      simp [hits]
      intro a b
      exact h (b.trans a)
    have g : U ≠ T := by rintro rfl; exact h Subset.rfl
    simp [e,g]
theorem layerCount (w d : ℕ) :
    (layers w d).card = ∑ j ∈ range (d+1), w.choose j := by
  induction d with
  | zero =>
    have e : layers w 0 = {∅} := by ext; simp
    simp [e]
  | succ d ih =>
    let f := powersetCard (d+1) (univ : Mask w)
    have e : layers w (d+1) = layers w d ∪ f := by
      ext U
      simp [f]
      omega
    have dis : Disjoint (layers w d) f := by
      rw [disjoint_left]
      intro U h k
      simp [f] at h k
      omega
    rw [e,card_union_of_disjoint dis,ih,sum_range_succ _ (d+1)]
    simp [f,card_powersetCard]
end Moments

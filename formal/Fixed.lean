import Sparse
open Finset
open scoped symmDiff
namespace Moments
variable {w : ℕ}
def separates (Q : Family w) (P : Family w → Prop) :=
  ∀ s t, P s → P t → (∀ U ∈ Q, row s U = row t U) → s = t

theorem total (w : ℕ) : (univ : Family w).card = 2^w := by simp [Fintype.card_finset]
theorem pad (T : Mask w) (k n : ℕ) (hk : T.card = k+1)
    (lo : 2^k ≤ n) (hi : n + 2^k ≤ 2^w) :
    ∃ a b : Family w, a.card = n ∧ b.card = n ∧ a ∆ b = T.powerset := by
  have c : T.powerset.card = 2^k * 2 := by rw [card_powerset,hk,pow_succ]
  obtain ⟨a,ha,ca⟩ := exists_subset_card_eq (show 2^k ≤ T.powerset.card by omega)
  let b := T.powerset \ a
  have cb : b.card = 2^k := by
    have := card_sdiff_add_card_eq_card ha
    unfold b
    omega
  have eq := card_sdiff_add_card_eq_card (subset_univ T.powerset)
  rw [total] at eq
  obtain ⟨p,hp,cp⟩ := exists_subset_card_eq (show n - 2^k ≤ (univ \ T.powerset).card by omega)
  have out {x} (h : x ∈ p) := (mem_sdiff.mp (hp h)).2
  have da : Disjoint a p := disjoint_left.mpr fun _ h g => out g (ha h)
  have db : Disjoint b p := disjoint_left.mpr fun _ h g => out g (mem_sdiff.mp h).1
  refine ⟨a ∪ p,b ∪ p,by rw [card_union_of_disjoint da]; omega,
    by rw [card_union_of_disjoint db]; omega,?_⟩
  ext x
  have ax : x ∈ a → x ∈ T.powerset := @ha x
  have px : x ∈ p → x ∉ T.powerset := out
  simp only [mem_symmDiff,mem_union,b,mem_sdiff]
  tauto
theorem force (Q : Family w) (P : Family w → Prop) (h : separates Q P)
    (a b : Family w) (ha : P a) (hb : P b) (T : Mask w) (e : a ∆ b = T.powerset) :
    T ∈ Q := by
  have key (U) : row a U = row b U ↔ U ≠ T := by rw [agree,e,cube]
  by_contra hn
  have eq := h a b ha hb fun U hu => (key U).mpr (by rintro rfl; contradiction)
  exact (key T).mp (by rw [eq]) rfl
theorem fixedBound (Q : Family w) (d n : ℕ) (lo : 2^d ≤ n) (hi : n < 2^(d+1)) :
    separates Q (fun s => s.card ≤ n) ↔ layers w (d+1) ⊆ Q := by
  constructor
  · intro h T ht
    have l := (level T).mp ht
    cases e : T.card with
    | zero =>
      have tn := card_eq_zero.mp e
      subst T
      have pos : 0 < 2^d := Nat.pow_pos (by decide)
      apply force Q _ h ∅ {∅} (by simp) (by simp; omega)
      ext; simp [mem_symmDiff]
    | succ k =>
      have size := card_le_univ T
      rw [Fintype.card_fin] at size
      have m := Nat.pow_le_pow_right (n:=2) (by decide) (show k ≤ d by omega)
      obtain ⟨a,b,ca,cb,r⟩ := pad T k (2^k) e le_rfl (by
        rw [← Nat.mul_two,← pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega))
      exact force Q _ h a b (ca.le.trans (m.trans lo)) (cb.le.trans (m.trans lo)) T r
  · intro h a b ha hb eq
    exact bounded a b (ha.trans_lt hi) (hb.trans_lt hi) fun U hu => eq U (h hu)
theorem fixedExact (Q : Family w) (d n : ℕ)
    (lo : 2^d ≤ min n (2^w-n)) (hi : min n (2^w-n) < 2^(d+1)) :
    separates Q (fun s => s.card = n) ↔ (layers w (d+1)).erase ∅ ⊆ Q := by
  have pos : 0 < 2^d := Nat.pow_pos (by decide)
  constructor
  · intro h T ht
    obtain ⟨ne,m⟩ := mem_erase.mp ht
    have l := (level T).mp m
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show T.card ≠ 0 from fun z => ne (card_eq_zero.mp z))
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show k ≤ d by omega)
    obtain ⟨a,b,ca,cb,r⟩ := pad T k n e (by omega) (by omega)
    exact force Q _ h a b ca cb T r
  · intro h a b ha hb eq
    change a.card = n at ha
    change b.card = n at hb
    apply recover a b (d := d+1)
    · have := deltaCard a b
      have u := card_union_add_card_inter a b
      have v := card_le_card (subset_univ (a ∪ b))
      rw [total] at v
      rw [pow_succ _ (d+1)]
      omega
    intro U hu
    by_cases e : U = ∅
    · simp [e,row,ha,hb]
    exact eq U (h (mem_erase.mpr ⟨e,hu⟩))
end Moments

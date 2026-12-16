import Sparse
open Finset Newton
open scoped symmDiff
namespace Moments
variable {w : ℕ}
abbrev Search (w : ℕ) := Tree (Mask w) (Family w)
def feasible (P : Family w → Prop) : Set ℕ := {n | ∃ a : Search w,
  ∀ s, P s → run (row s) a = s ∧ (path (row s) a).length ≤ n}
theorem askBatch (L : List (Mask w)) (P : Family w → Prop) (n : ℕ)
    (tail : ∀ f : Mask w → Bool,
      n ∈ feasible (fun s => P s ∧ ∀ i ∈ L, row s i = f i)) :
    L.length + n ∈ feasible P := by
  induction L generalizing P with
  | nil =>
    obtain ⟨a,h⟩ := tail (fun _ => false)
    exact ⟨a,fun s hs => by simpa using h s ⟨hs,by simp⟩⟩
  | cons i l ih =>
    have branches (b : Bool) : l.length + n ∈ feasible (fun s => P s ∧ row s i = b) := by
      apply ih
      intro f
      obtain ⟨a,h⟩ := tail (fun j => if j = i then b else f j)
      refine ⟨a,fun s hs => h s ⟨hs.1.1,?_⟩⟩
      intro j hj
      split
      · next e => rw [e]; exact hs.1.2
      · next e => exact hs.2 j ((List.mem_cons.mp hj).resolve_left e)
    unfold feasible at branches
    simp only [Set.mem_setOf_eq] at branches
    choose a ha using branches
    refine ⟨.ask i a, ?_⟩
    intro s hs
    obtain ⟨e,g⟩ := ha (row s i) s ⟨hs,rfl⟩
    simp only [run,path,List.length_cons,e,true_and]
    omega
theorem leafOfUnique (P : Family w → Prop) (n : ℕ)
    (h : ∀ s t, P s → P t → s = t) : n ∈ feasible P := by
  by_cases e : ∃ s, P s
  · obtain ⟨s,hs⟩ := e
    exact ⟨.leaf s,fun t ht => ⟨h s t hs ht, Nat.zero_le _⟩⟩
  · exact ⟨.leaf ∅,fun s hs => (e ⟨s,hs⟩).elim⟩
theorem threshold (w d : ℕ) (hd : 1 ≤ d) :
    IsLeast (feasible (fun s : Family w => s.card ≤ 2^d-1))
      (∑ j ∈ range (d+1), w.choose j) := by
  rw [← layerCount]
  constructor
  · have e : (layers w d).card = (layers w d).toList.length + 0 := by simp
    rw [e]
    apply askBatch
    intro f
    apply leafOfUnique
    intro s t hs ht
    have p : 0 < 2^d := Nat.pow_pos (by decide)
    apply bounded s t (d := d) (by have := hs.1; omega) (by have := ht.1; omega)
    intro U hu
    have hu' := mem_toList.mpr hu
    exact (hs.2 U hu').trans (ht.2 U hu').symm
  · rintro n ⟨a,ha⟩
    let A : Family w := {∅}
    have p := Nat.pow_le_pow_right (n:=2) (by decide) hd
    have hA := ha A (by simp [A]; omega)
    have sub : layers w d ⊆ (path (row A) a).toFinset := by
      intro T hT
      let B := T.powerset.erase ∅
      have m : (∅ : Mask w) ∈ T.powerset := by simp
      have hB := ha B (by
        change (T.powerset.erase ∅).card ≤ 2^d-1
        rw [card_erase_of_mem m,card_powerset]
        exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) ((level T).mp hT)) _)
      have e : A ∆ B = T.powerset := by
        ext x
        by_cases hx : x = ∅ <;> simp [hx,A,B,mem_symmDiff]
      have key (U) : row A U = row B U ↔ U ≠ T := by rw [agree,e,cube]
      apply List.mem_toFinset.mpr
      apply forcedPath (row A) (row B) T a (fun U hu => (key U).mpr hu)
      rw [hA.1,hB.1]
      intro ab
      exact (key T).mp (by rw [ab]) rfl
    exact (card_le_card sub).trans ((List.toFinset_card_le _).trans hA.2)
end Moments

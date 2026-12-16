import Adaptive
import Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset Newton
open scoped symmDiff
namespace Moments
variable {w : ℕ}
noncomputable def singles (w : ℕ) := (univ : Finset (Fin w)).toList.map (fun i => ({i} : Mask w))
noncomputable def cross (i : Fin w) := ((univ : Finset (Fin w)).erase i).toList.map
    (fun j => ({i,j} : Mask w))
@[simp] theorem slen : (singles w).length = w := by simp [singles]
@[simp] theorem clen (i : Fin w) : (cross i).length = w-1 := by simp [cross,card_erase_of_mem]
theorem low (U : Mask w) (h : U ∈ layers w 1) :
    U = ∅ ∨ ∃ i, U = {i} := by
  have := (level U).mp h
  by_cases z : U.card = 0
  · exact .inl (card_eq_zero.mp z)
  exact .inr (card_eq_one.mp (by omega))
theorem pairBranch (P : Family w → Prop) (cap : ∀ s, P s → s.card ≤ 2)
    (par : ∀ s t, P s → P t → row s ∅ = row t ∅) :
    (singles w).length + (w-1) ∈ feasible P := by
  apply askBatch
  intro f
  let R := fun s => P s ∧ ∀ i ∈ singles w, row s i = f i
  have bit (s) (hs : R s) (i : Fin w) : row s {i} = f {i} :=
    hs.2 _ (by simp [singles])
  have basic (s t) (hs : R s) (ht : R t) (U) (hu : U ∈ layers w 1) :
      row s U = row t U := by
    rcases low U hu with rfl | ⟨i,rfl⟩
    · exact par _ _ hs.1 ht.1
    exact (bit s hs i).trans (bit t ht i).symm
  by_cases e : ∃ i : Fin w, f {i} = true
  · obtain ⟨i,hi⟩ := e
    have size (s) (hs : R s) : (hits s {i}).card = 1 := by
      have u := (bit s hs i).trans hi
      simp only [row,decide_eq_true_eq] at u
      have v := (card_le_card (show hits s {i} ⊆ s from filter_subset _ _)).trans (cap s hs.1)
      omega
    rw [← clen i,← Nat.add_zero (cross i).length]
    apply askBatch
    intro g
    apply leafOfUnique
    intro s t hs ht
    have ss := size s hs.1
    have st := size t ht.1
    have equal : hits s {i} = hits t {i} := by
      apply bounded _ _ (d:=1) (by omega) (by omega)
      intro U hu
      rcases low U hu with rfl | ⟨j,rfl⟩
      · simp [row,ss,st]
      have id (a : Family w) : row (hits a {i}) {j} = row a {i,j} := by
        have eq : hits (hits a {i}) {j} = hits a {i,j} := by
          ext; simp [hits,and_assoc,insert_subset_iff]
        simp only [row,eq]
      rw [id,id]
      by_cases ji : j = i
      · simpa [ji] using (bit s hs.1 i).trans (bit t ht.1 i).symm
      have m : ({i,j} : Mask w) ∈ cross i := by
        apply List.mem_map.mpr
        exact ⟨j,by simp [ji],rfl⟩
      exact (hs.2 _ m).trans (ht.2 _ m).symm
    have inc : hits s {i} ⊆ s ∩ t := by
      apply subset_inter (filter_subset _ _)
      change hits s {i} ⊆ t
      rw [equal]
      exact filter_subset _ _
    have := card_le_card inc
    have := deltaCard s t
    have := cap s hs.1.1
    have := cap t ht.1.1
    exact recover s t (d:=1) (by omega) (basic s t hs.1 ht.1)
  · have small (s) (hs : R s) : s.card < 2^1 := by
      apply Nat.lt_of_not_ge
      intro hn
      have c := cap s hs.1
      have eq : s.card = 2 := by omega
      have := distance s 1 (card_pos.mp (by omega)) (by
        intro U hu
        rcases low U ((level U).mpr hu) with rfl | ⟨i,rfl⟩
        · simp [eq]
        have v : row s {i} ≠ true := fun a => e ⟨i,(bit s hs i).symm.trans a⟩
        have vn : (hits s {i}).card % 2 ≠ 1 := fun z => v (decide_eq_true z)
        omega)
      omega
    apply leafOfUnique
    exact fun s t hs ht => bounded s t (small s hs) (small t ht) (basic s t hs ht)

theorem leaves {I X : Type} [DecidableEq X] (a : Tree I X) (n : ℕ) :
    ∃ S : Finset X, S.card ≤ 2^n ∧ ∀ r, (path r a).length ≤ n → run r a ∈ S := by
  induction a generalizing n with
  | leaf x =>
    exact ⟨{x},by rw [card_singleton]; exact Nat.pow_pos (by decide),by simp [run]⟩
  | ask i b ih =>
    cases n with
    | zero => exact ⟨∅,by simp,by simp [path]⟩
    | succ n =>
      obtain ⟨s,hs,rs⟩ := ih false n
      obtain ⟨t,ht,rt⟩ := ih true n
      refine ⟨s ∪ t,?_,?_⟩
      · have := card_union_le s t
        rw [pow_succ]
        omega
      intro r h
      simp only [path,List.length_cons,Nat.succ_le_succ_iff] at h
      simp only [run,mem_union]
      cases e : r i
      · rw [e] at h; exact Or.inl (rs r h)
      · rw [e] at h; exact Or.inr (rt r h)
theorem info {P : Family w → Prop} {n : ℕ} (h : n ∈ feasible P)
    (S : Finset (Family w)) (sub : ∀ s ∈ S, P s) : S.card ≤ 2^n := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨T,ht,r⟩ := leaves a n
  apply le_trans _ ht
  apply card_le_card
  intro s hs
  obtain ⟨e,g⟩ := ha s (sub s hs)
  rw [← e]
  exact r _ g
theorem exactTwo (w : ℕ) (hw : 2 ≤ w) :
    IsLeast (feasible (fun s : Family w => s.card = 2)) (2*w-1) := by
  constructor
  · rw [show 2*w-1 = (singles w).length + (w-1) by rw [slen]; omega]
    apply pairBranch _ (fun s hs => le_of_eq hs)
    intro s t hs ht
    simp [row,show s.card = 2 from hs,show t.card = 2 from ht]
  intro n hn
  have b := info hn (powersetCard 2 univ) (fun _ h => (mem_powersetCard.mp h).2)
  rw [card_powersetCard,total,Nat.choose_two_right] at b
  apply Nat.le_of_not_gt
  intro lt
  have z := Nat.pow_le_pow_right (n:=2) (by decide) (show n+2 ≤ w+w by omega)
  rw [pow_add,pow_add] at z
  have p := Nat.pow_le_pow_right (n:=2) (by decide) hw
  have y : 2^w * (2^w-1) + 2^w = 2^w * 2^w := by
    rw [Nat.mul_sub_left_distrib,mul_one,Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have f : 4 * 2^w ≤ 2^w * 2^w := Nat.mul_le_mul_right _ p
  have even : 2 ∣ 2^w * (2^w-1) := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have := Nat.div_mul_cancel even
  omega
theorem atMostTwo (w : ℕ) (hw : 1 ≤ w) :
    IsLeast (feasible (fun s : Family w => s.card ≤ 2)) (2*w) := by
  constructor
  · rw [show 2*w = ([∅] : List (Mask w)).length + ((singles w).length + (w-1))
        by rw [slen,List.length_singleton]; omega]
    apply askBatch
    intro f
    apply pairBranch _ (fun _ h => h.1)
    exact fun _ _ h g => (h.2 _ (by simp)).trans (g.2 _ (by simp)).symm
  intro n hn
  let A := powersetCard 1 (univ : Family w)
  let B := powersetCard 2 (univ : Family w)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro s a b
    simp [A,B] at a b
    omega
  have b := info hn (A ∪ B) (by
    intro s hs
    simp [A,B] at hs
    omega)
  rw [card_union_of_disjoint dis] at b
  simp only [A,B,card_powersetCard,total,Nat.choose_one_right,Nat.choose_two_right] at b
  apply Nat.le_of_not_gt
  intro lt
  have z := Nat.pow_le_pow_right (n:=2) (by decide) (show n+1 ≤ w+w by omega)
  rw [pow_add,pow_add] at z
  have p := Nat.pow_le_pow_right (n:=2) (by decide) hw
  have y : 2^w * (2^w-1) + 2^w = 2^w * 2^w := by
    rw [Nat.mul_sub_left_distrib,mul_one,Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega
theorem exactOne (w : ℕ) :
    IsLeast (feasible (fun s : Family w => s.card = 1)) w := by
  constructor
  · have h : (singles w).length + 0 ∈ feasible (fun s : Family w => s.card = 1) := by
      apply askBatch
      intro f
      apply leafOfUnique
      intro s t hs ht
      have cs : s.card = 1 := hs.1
      have ct : t.card = 1 := ht.1
      apply bounded s t (d:=1) (by omega) (by omega)
      intro U hu
      rcases low U hu with rfl | ⟨i,rfl⟩
      · simp [row,cs,ct]
      exact (hs.2 _ (by simp [singles])).trans (ht.2 _ (by simp [singles])).symm
    simpa using h
  intro n hn
  have b := info hn (powersetCard 1 univ) (fun _ h => (mem_powersetCard.mp h).2)
  rw [card_powersetCard,total,Nat.choose_one_right] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b
end Moments

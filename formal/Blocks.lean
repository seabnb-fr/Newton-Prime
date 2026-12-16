import Replication
open Finset
namespace Blocks
structure Box (I : Type) where
  lower : Finset I
  upper : Finset I
  ok : lower ⊆ upper
variable {I J : Type} [DecidableEq I] [DecidableEq J]
def covers (b : Box I) (x : Finset I) : Bool := decide (b.lower ⊆ x ∧ x ⊆ b.upper)
def allBox (J : Type) [Fintype J] : Box J := ⟨∅,univ,empty_subset _⟩
def count (L : List (Box I)) (x : Finset I) := (L.filter (fun b => covers b x)).length
def count2 (L : List (Box I × Box J)) (x : Finset I) (y : Finset J) :=
  (L.filter (fun b => covers b.1 x && covers b.2 y)).length
def face (L : List (Box I × Box J)) :=
  (L.filter (fun b => covers b.2 ∅)).map Prod.fst

theorem slice (L : List (Box I × Box J)) (x : Finset I) :
    count (face L) x = count2 L x ∅ := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    unfold count face count2 at *
    cases h : covers b.2 ∅ <;> cases g : covers b.1 x <;> simp [h,g,ih]

variable [Fintype J]
def extend (J : Type) [Fintype J] (L : List (Box I)) := L.map (fun b => (b,allBox J))
theorem liftCount (L : List (Box I)) (x : Finset I) (y : Finset J) :
    count2 (extend J L) x y = count L x := by
  unfold count2 extend count
  simp [List.filter_map,Function.comp_def,covers,allBox]

theorem sameBudgets (J : Type) [Fintype J] [DecidableEq J]
    (policy : Finset I → ℕ → Prop) (n : ℕ) :
    (∃ L : List (Box I), L.length ≤ n ∧ ∀ x, policy x (count L x)) ↔
    (∃ L : List (Box I × Box J), L.length ≤ n ∧ ∀ x y, policy x (count2 L x y)) := by
  constructor
  · rintro ⟨L,h,p⟩
    exact ⟨extend J L,by simpa [extend],fun x y => by rw [liftCount]; exact p x⟩
  rintro ⟨L,h,p⟩
  refine ⟨face L,?_,fun x => by rw [slice]; exact p x ∅⟩
  unfold face
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans h

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem replicateSize (S : Finset (Finset I)) (M : Finset J) :
    (S ×ˢ M.powerset).card = 2^M.card * S.card := by
  rw [card_product,card_powerset,mul_comm]
end Blocks

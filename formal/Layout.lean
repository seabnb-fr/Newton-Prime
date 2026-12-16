import Mathlib.Data.List.Sort
import Mathlib.Data.List.Flatten
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Layout
def packet (p k t : ℕ) := p*(30*k+t)/30
theorem turn (p k t E : ℕ) (hp : 0 < p) (lo : 1 ≤ t) (hi : t < 30)
    (start : packet p k 1 < E) :
    packet p k 1 ≤ packet p k t ∧ packet p k t < packet p k 1 + p ∧
    packet p k t ≤ E+p-1 ∧ packet p (k+1) 1 = packet p k 1 + p := by
  unfold packet at *
  have a := Nat.mul_le_mul_left p (show 30*k+1 ≤ 30*k+t by omega)
  have b := Nat.mul_lt_mul_of_pos_left (show 30*k+t < 30*k+30 by omega) hp
  rw [show p*(30*k+30) = p*(30*k)+30*p by ring] at b
  rw [show p*(30*(k+1)+1) = p*(30*k+1)+30*p by ring]
  rw [show p*(30*k+1) = p*(30*k)+p by ring] at *
  rw [show p*(30*k)=30*(p*k) by ring] at *
  omega

def offset (L : List (List ℕ)) (i : ℕ) := ((L.take i).map List.length).sum
theorem positions (P : List (List ℕ)) (s : List ℕ) (T : List (List ℕ))
    (i : ℕ) (h : i < s.length) :
    (P ++ s :: T).flatten[offset (P ++ s :: T) P.length + i]? = some s[i] := by
  have e : offset (P ++ s :: T) P.length = P.flatten.length := by
    simp [offset,List.length_flatten]
  rw [e,List.flatten_append,List.flatten_cons,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left h,List.getElem?_eq_getElem h]
theorem sorted (L : List (List ℕ))
    (inside : ∀ s ∈ L, s.Pairwise (· < ·))
    (between : L.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, x < y)) :
    L.flatten.Pairwise (· < ·) ∧ L.flatten.length = (L.map List.length).sum := by
  exact ⟨List.pairwise_flatten.mpr ⟨inside,between⟩,List.length_flatten⟩
end Layout

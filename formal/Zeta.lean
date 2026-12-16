import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Finset
namespace Binary
abbrev F := ZMod 2
abbrev Seq := ℕ → F
def Z (f : Seq) (n : ℕ) : F :=
  if n = 0 then f 0 else
    Z (fun j => f (2*j) + if n%2 = 1 then f (2*j+1) else 0) (n/2)
termination_by n
decreasing_by omega
@[simp] theorem base (f : Seq) : Z f 0 = f 0 := by rw [Z]; simp
theorem even (f : Seq) (n : ℕ) : Z f (2*n) = Z (fun j => f (2*j)) n := by
  by_cases e : n = 0
  · simp [e]
  rw [Z]
  simp [e]
theorem odd (f : Seq) (n : ℕ) : Z f (2*n+1) = Z (fun j => f (2*j)+f (2*j+1)) n := by
  rw [Z]
  simp [show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega]
theorem add (f g : Seq) (n : ℕ) : Z (fun j => f j + g j) n = Z f n + Z g n := by
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    by_cases h : n = 0
    · simp [h]
    rw [Z,Z.eq_def f n,Z.eq_def g n,if_neg h,if_neg h,if_neg h,← ih (n/2) (by omega)]
    congr 1
    funext j
    split <;> ring
theorem scale (a : F) (f : Seq) (n : ℕ) : Z (fun j => a * f j) n = a * Z f n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases h : n = 0
    · simp [h]
    rw [Z,Z.eq_def f n,if_neg h,if_neg h,← ih (n/2) (by omega)]
    congr 1
    funext j
    split <;> ring
@[simp] theorem zero (n : ℕ) : Z (fun _ => 0) n = 0 := by
  simpa using scale 0 (fun _ => 0) n
theorem sums {ι : Type} (S : Finset ι) (f : ι → Seq) (n : ℕ) :
    Z (fun j => ∑ i ∈ S, f i j) n = ∑ i ∈ S, Z (f i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => simp only [sum_insert hi,add,ih]
theorem inv (f : Seq) (n : ℕ) : Z (Z f) n = f n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases h : n = 0
    · simp [h]
    let k := n/2
    have lt : k < n := by unfold k; omega
    rcases (show n = 2*k ∨ n = 2*k+1 by unfold k; omega) with e|e
    · rw [e,even]
      simp only [even,ih k lt]
    · rw [e,odd]
      have cancel (a b : F) : a + (a + b) = b := by revert a b; decide
      have u (j) : Z f (2*j) + Z f (2*j+1) = Z (fun i => f (2*i+1)) j := by
        rw [even,odd,← add]
        simp only [cancel]
      simp only [u,ih k lt]
def dec (f : Seq) (d r : ℕ) : Seq := fun n => f (2^d*n+r)
theorem digit (f : Seq) (d r : ℕ) (hr : r < 2^d) (n : ℕ) :
    Z (dec (Z f) d r) n = Z (fun t => f (2^d*n+t)) r := by
  induction d generalizing f r with
  | zero =>
    have : r = 0 := by omega
    rw [this,show dec (Z f) 0 0 = Z f by funext j; simp [dec], inv]; simp
  | succ d ih =>
    let k := r/2
    rw [pow_succ] at hr
    have lt : k < 2^d := by unfold k; omega
    rcases (show r = 2*k ∨ r = 2*k+1 by unfold k; omega) with e|e
    · rw [e,even (fun t => f _)]
      have eq : dec (Z f) (d+1) (2*k) = dec (Z (fun j => f (2*j))) d k := by
        funext j
        unfold dec
        rw [← even,pow_succ]
        congr 1
        ring
      rw [eq,ih _ _ lt]
      congr 1
      funext j
      rw [pow_succ]
      congr 1
      ring
    · rw [e,odd (fun t => f _)]
      have eq : dec (Z f) (d+1) (2*k+1) =
          dec (Z (fun j => f (2*j) + f (2*j+1))) d k := by
        funext j
        unfold dec
        rw [← odd,pow_succ]
        congr 1
        ring
      rw [eq,ih _ _ lt]
      congr 1
      funext j
      rw [pow_succ,show 2*(2^d*n+j)=2^d*2*n+2*j by ring,add_assoc]
end Binary

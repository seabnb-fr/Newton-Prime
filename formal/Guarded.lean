import Prefix
open Finset Enumeration
namespace Certified
variable {B n : ℕ}

def recovered (N k : ℕ) (j : Fin n) : Finset (Fin B) :=
  univ.filter fun i => k*(n*B)+j.val*B+i.val ∈ below N (N+1)

theorem recoveredEq (N k : ℕ) (j : Fin n) :
    recovered (B:=B) N k j = primesAt B (n*B) N k j.val := by
  ext i
  simp [recovered,primesAt,memBelow,Nat.lt_succ_iff]

def guardBlock (N k : ℕ) (s : Block (Fin B) (Fin n)) :=
  if weight s = total N (n*B) k ∧ ∀ j, s j ⊆ recovered N k j then s else recovered N k

theorem guardEq (N k : ℕ) (b : 0 < B) (s : Block (Fin B) (Fin n)) (j : Fin n) :
    guardBlock N k s j = primesAt B (n*B) N k j.val := by
  unfold guardBlock
  split
  · next h =>
      have sub (l : Fin n) : s l ⊆ primesAt B (n*B) N k l.val := by
        rw [← recoveredEq N k l]
        exact h.2 l
      apply eq_of_subset_of_card_le (sub j)
      by_contra! hlt
      have u := sum_lt_sum (s:=univ) (fun l _ => card_le_card (sub l)) ⟨j,mem_univ _,hlt⟩
      exact (ne_of_lt u) (h.1.trans (exactCount N B n k b))
  exact recoveredEq _ _ _

def enumerate (N : ℕ) (s : ℕ → Block (Fin B) (Fin n)) :=
  assemble B (n*B) n (fun k => guardBlock N k (s k)) (N/(n*B)+1)

theorem allGuesses (N : ℕ) (b : 0 < B) (d : 0 < n) (s : ℕ → Block (Fin B) (Fin n)) :
    (enumerate N s).Sorted (· < ·) ∧ ∀ x, x ∈ enumerate N s ↔ x ≤ N ∧ Nat.Prime x := by
  have p := Nat.mul_pos d b
  exact listing B _ N n _ b p rfl ((Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _))
    _ (fun k => guardEq N k b (s k))

-- Finite raw parity proposal. For the minus form, 2u ≥ a² by a ≥ 2b.
def raw (u : ℕ) : Bool := Id.run do
  if u == 2 then return true
  if u % 2 == 0 then return false
  let mut v := false
  for a in [1:(2*u).sqrt+1] do
    if a%2 == 1 then
      for b in [1:u.sqrt+1] do
        if a*a+4*b*b == u then v := !v
        if a*a+2*b*b == u then v := !v
        if a ≥ 2*b ∧ a*a = u+2*b*b then v := !v
  return v

def tentative (N k : ℕ) (j : Fin 4) : Finset (Fin 8) :=
  univ.filter fun i => let u := k*32+j.val*8+i.val; u ≤ N ∧ raw u = true

def primes (N : ℕ) := enumerate N (tentative N)
theorem unconditional (N : ℕ) :
    (primes N).Sorted (· < ·) ∧ ∀ x, x ∈ primes N ↔ x ≤ N ∧ Nat.Prime x :=
  allGuesses (B:=8) (n:=4) N (by decide) (by decide) _

open Transfer
variable {C : Type} [AddCommGroup C]

theorem scanWithCounts (N R : ℕ) (b : 0 < B) (d : 0 < n)
    (A : Finset (Fin B) → C) (ok : LightCorrect A R)
    (data : ℕ → Fin n → C) (corr : ℕ → Block (Fin B) (Fin n) → ℕ → Fin n → C)
    (encoding : ∀ t, data t = A ∘ (fun j : Fin n => primesAt B (n*B) N t j.val) +
      ∑ i ∈ range t, corr i (fun j => primesAt B (n*B) N i j.val) t) :
    let out := output A R data (total N (n*B)) (fun k j => recovered N k j) corr
    let l := assemble B (n*B) n out (N/(n*B)+1)
    l.Sorted (· < ·) ∧ ∀ x, x ∈ l ↔ x ≤ N ∧ Nat.Prime x := by
  have p := Nat.mul_pos d b
  apply listing B _ N n _ b p rfl ((Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _))
  intro k j
  exact congrFun (Enumeration.correct A R data (total N (n*B)) _ corr ok
    (fun t (r : Fin n) => primesAt B (n*B) N t r.val) encoding
    (fun t => exactCount N B n t b) (fun t => funext (recoveredEq N t)) k) j
end Certified

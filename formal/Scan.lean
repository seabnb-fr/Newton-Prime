import Zeta
import Restricted
import Mathlib.Data.Finset.Sort
open Transfer Finset
namespace Enumeration
variable {I C J : Type} [Fintype J] [AddCommGroup C]
abbrev Block (I J : Type) := J → Finset I
def weight (s : Block I J) := ∑ j, (s j).card
variable (code : Finset I → C) (R : ℕ)
noncomputable def proposed (v : J → C) := fun j => decode code R (v j)
noncomputable def accept (v : J → C) (count : ℕ) (fallback : Block I J) :=
  if weight (proposed code R v) = count then proposed code R v else fallback

omit [AddCommGroup C] in
theorem exactBlock (ok : LightCorrect code R) (s : Block I J) :
    accept code R (code ∘ s) (weight s) s = s := by
  unfold accept
  split
  · next h => exact funext fun j => (certify _ _ ok univ s).mp h j (mem_univ _)
  rfl

omit [AddCommGroup C] in
theorem failure (ok : LightCorrect code R) (s : Block I J) :
    weight (proposed code R (code ∘ s)) ≠ weight s ↔ ∃ j, R < (s j).card := by
  unfold weight proposed
  simp only [Function.comp_apply,ne_eq,certify _ _ ok,mem_univ,true_implies,not_forall]
  apply exists_congr
  intro j
  constructor
  · intro neq
    exact Nat.lt_of_not_ge (fun h => neq ((oneSided _ _ ok _).1 h))
  intro heavy eq
  have h := (oneSided _ _ ok (s j)).2 heavy
  rw [eq] at h
  exact lt_irrefl _ h

variable (raw : ℕ → J → C) (count : ℕ → ℕ) (fallback : ℕ → Block I J)
    (send : ℕ → Block I J → ℕ → J → C)
noncomputable def scan : ℕ → ℕ → J → C
  | 0 => raw
  | k+1 =>
    let state := scan k
    let out := accept code R (state k) (count k) (fallback k)
    fun t => state t - send k out t

noncomputable def output (k : ℕ) :=
  accept code R (scan code R raw count fallback send k k) (count k) (fallback k)

theorem correct (ok : LightCorrect code R) (target : ℕ → Block I J)
    (encoding : ∀ t, raw t = code ∘ target t + ∑ i ∈ range t, send i (target i) t)
    (counts : ∀ i, count i = weight (target i))
    (exactFallback : ∀ i, fallback i = target i) (k : ℕ) :
    output code R raw count fallback send k = target k := by
  have inv (n : ℕ) : ∀ t, scan code R raw count fallback send n t =
      raw t - ∑ i ∈ range n, send i (target i) t := by
    induction n with
    | zero => simp [scan]
    | succ n ih =>
      have now : scan code R raw count fallback send n n = code ∘ target n := by
        rw [ih,encoding n,add_sub_cancel_right]
      intro t
      simp only [scan,now,counts,exactFallback,exactBlock _ _ ok,sum_range_succ]
      rw [ih,sub_add_eq_sub_sub]
  unfold output
  rw [inv,encoding k,add_sub_cancel_right,counts,exactFallback,exactBlock _ _ ok]

omit [AddCommGroup C] in
theorem failuresBound (ok : LightCorrect code R) (target : ℕ → Block I J) (n : ℕ) :
    ((range n).filter (fun k => weight (proposed code R (code ∘ target k)) ≠
      weight (target k))).card ≤
      ∑ k ∈ range n, (univ.filter (fun j => R < (target k j).card)).card := by
  classical
  have cf (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] : (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by simp
  rw [cf]
  apply sum_le_sum
  intro k _
  split
  · next h =>
      obtain ⟨j,hj⟩ := (failure _ _ ok _).mp h
      exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact Nat.zero_le _

def primesAt (B W N k j : ℕ) := (univ : Finset (Fin B)).filter fun i =>
  k*W+j*B+i.val ≤ N ∧ Nat.Prime (k*W+j*B+i.val)

def assemble (B W n : ℕ) (out : ℕ → Block (Fin B) (Fin n)) (L : ℕ) :=
  ((range L).biUnion fun k => univ.biUnion fun j : Fin n =>
    (out k j).image (fun i => k*W+j.val*B+i.val)).sort (· ≤ ·)

theorem listing (B W N n L : ℕ) (b : 0 < B) (w : 0 < W) (eq : W = n*B)
    (cap : N < L*W)
    (out : ℕ → Block (Fin B) (Fin n)) (h : ∀ k j, out k j = primesAt B W N k j.val) :
    (assemble B W n out L).Sorted (· < ·) ∧
    ∀ x, x ∈ assemble B W n out L ↔ x ≤ N ∧ Nat.Prime x := by
  refine ⟨sort_sorted_lt _,?_⟩
  intro x
  rw [assemble,mem_sort]
  constructor
  · intro hx
    obtain ⟨k,_,hu⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [h] at hi
    exact (mem_filter.mp hi).2
  rintro ⟨le,p⟩
  have jk : x%W/B < n := (Nat.div_lt_iff_lt_mul b).mpr (eq ▸ Nat.mod_lt x w)
  let j : Fin n := ⟨x%W/B,jk⟩
  have decomp : x/W*W+j.val*B+x%W%B=x := by
    change x/W*W+x%W/B*B+x%W%B=x
    rw [mul_comm (x/W),mul_comm (x%W/B),add_assoc,Nat.div_add_mod,Nat.div_add_mod]
  refine mem_biUnion.mpr ⟨x/W,mem_range.mpr ((Nat.div_lt_iff_lt_mul w).mpr (by omega)),
    mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨⟨x%W%B,Nat.mod_lt _ b⟩,?_,decomp⟩⟩⟩
  rw [h]
  exact mem_filter.mpr ⟨mem_univ _,by dsimp only; rw [decomp]; exact ⟨le,p⟩⟩

theorem primeEnumeration (B W N n L : ℕ) (b : 0 < B) (w : 0 < W) (eq : W = n*B)
    (cap : N < L*W) (A : Finset (Fin B) → C) (ok : LightCorrect A R)
    (data : ℕ → Fin n → C) (totals : ℕ → ℕ)
    (corr : ℕ → Block (Fin B) (Fin n) → ℕ → Fin n → C)
    (encoding : ∀ t, data t = A ∘ (fun j : Fin n => primesAt B W N t j.val) +
      ∑ i ∈ range t, corr i (fun j => primesAt B W N i j.val) t)
    (counts : ∀ t, totals t = weight (fun j : Fin n => primesAt B W N t j.val)) :
    let out := output A R data totals (fun i j => primesAt B W N i j.val) corr
    (assemble B W n out L).Sorted (· < ·) ∧
    ∀ x, x ∈ assemble B W n out L ↔ x ≤ N ∧ Nat.Prime x := by
  apply listing B W N n L b w eq cap
  intro k j
  exact congrFun (correct A R data totals _ corr ok
    (fun i (l : Fin n) => primesAt B W N i l.val) encoding counts (fun _ => rfl) k) j

open Moments Binary
def binaryRows {w B : ℕ} (R : ℕ) (lab : Fin B → Mask w) (s : Finset (Fin B)) :=
  fun i : ↥(layers w (degree w R)) => if rows w (degree w R) (s.image lab) i then (1:F) else 0
theorem binaryCorrect {w B : ℕ} (lab : Fin B → Mask w) (inj : Function.Injective lab) :
    LightCorrect (binaryRows R lab) R := by
  intro s t hs ht eq
  apply padded R lab inj s t hs ht
  funext i
  have v := congrFun eq i
  unfold binaryRows at v
  cases a : rows w (degree w R) (s.image lab) i <;>
    cases b : rows w (degree w R) (t.image lab) i <;> simp [a,b] at v ⊢
end Enumeration

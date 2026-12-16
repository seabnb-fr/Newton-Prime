import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Finset
namespace Wheel
def factors (n : ℕ) := (range n).filter fun p => 2 < p ∧ Nat.Prime p
def P (n : ℕ) := ∏ p ∈ factors n, p
theorem props (n : ℕ) : Odd (P n) ∧ Squarefree (P n) := by
  suffices h : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p ∧ Nat.Prime p) →
      Odd (∏ p ∈ s, p) ∧ Squarefree (∏ p ∈ s, p) from
    h _ fun _ hp => (mem_filter.mp hp).2
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    intro h
    obtain ⟨gt,pr⟩ := h p (mem_insert_self _ _)
    have sm := fun q hq => h q (mem_insert_of_mem hq)
    obtain ⟨o,sq⟩ := ih sm
    have cop : p.Coprime (∏ q ∈ s, q) := by
      apply pr.coprime_iff_not_dvd.mpr
      intro dv
      obtain ⟨q,hq,pq⟩ := ((Nat.prime_iff.mp pr).dvd_finset_prod_iff _).mp dv
      exact hp (((sm q hq).2.eq_one_or_self_of_dvd p pq).resolve_left pr.ne_one ▸ hq)
    rw [prod_insert hp]
    exact ⟨(pr.odd_of_ne_two (by omega)).mul o,
      (Nat.squarefree_mul cop).mpr ⟨(Nat.prime_iff.mp pr).squarefree,sq⟩⟩
theorem step (n : ℕ) : P (n+1) = P n * (if 2 < n ∧ Nat.Prime n then n else 1) := by
  unfold P factors
  rw [prod_filter,prod_filter,prod_range_succ]
theorem bracket (X : ℝ) (hx : 15 ≤ X) :
    ∃ q : ℕ, 2 < q ∧ Nat.Prime q ∧ (P q : ℝ) ≤ X ∧ X < (P (q+1) : ℝ) := by
  classical
  have ex : ∃ n : ℕ, X < (P (n+1) : ℝ) := by
    obtain ⟨k,hk⟩ := exists_nat_gt X
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes k
    have pk : X < p := lt_of_lt_of_le hk (by exact_mod_cast hp)
    have p2 : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith)
    have dv : p ∣ P (p+1) := dvd_prod_of_mem _ (by simp [factors,p2,pr])
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero (props _).2.ne_zero) dv
    exact ⟨p,lt_of_lt_of_le pk (by exact_mod_cast le)⟩
  let q := Nat.find ex
  have up : X < (P (q+1) : ℝ) := Nat.find_spec ex
  have low : (P q : ℝ) ≤ X := by
    by_cases h : q = 0
    · simp [h,P,factors]; linarith
    have u : ¬ X < (P (q-1+1) : ℝ) := Nat.find_min ex (show q-1 < q by omega)
    rw [Nat.sub_add_cancel (by omega)] at u
    exact le_of_not_gt u
  have g : 2 < q ∧ Nat.Prime q := by
    by_contra hn
    rw [step,if_neg hn,mul_one] at up
    exact not_le_of_gt up low
  exact ⟨q,g.1,g.2,low,up⟩
theorem deletion (q : ℕ) (y : ℝ) (lo : 1 < y) (hi : 2*y < q)
    (q3 : 3 < q) : ∃ p : ℕ, 2 < p ∧ Nat.Prime p ∧ p < q ∧ y ≤ p ∧ (p:ℝ) ≤ 3*y := by
  by_cases small : y ≤ 3
  · exact ⟨3,by decide,by decide,q3,by norm_num; linarith,by norm_num; linarith⟩
  have a := Nat.floor_le (show 0 ≤ y by linarith)
  have b := Nat.lt_floor_add_one y
  have big : 2 < ⌊y⌋₊ := by exact_mod_cast (show (2:ℝ) < ⌊y⌋₊ by linarith)
  obtain ⟨p,pr,l,u⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊y⌋₊ (by omega)
  have r : (p:ℝ) ≤ 2*(⌊y⌋₊:ℝ) := by exact_mod_cast u
  have s : (⌊y⌋₊:ℝ)+1 ≤ p := by exact_mod_cast l
  exact ⟨p,by omega,pr,by exact_mod_cast (show (p:ℝ) < q by linarith),by linarith,by linarith⟩
theorem near (X : ℝ) (hx : 15 ≤ X) :
    ∃ q B : ℕ, 2 < q ∧ Nat.Prime q ∧ (P q : ℝ) ≤ X ∧ X < (P (q+1) : ℝ) ∧
      Odd B ∧ Squarefree B ∧ X/3 ≤ B ∧ (B:ℝ) ≤ X ∧
      (B = P q ∨ ∃ p ∈ factors q, p*B = P (q+1)) ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ B → p ≤ q := by
  obtain ⟨q,g,pr,lo,hi⟩ := bracket X hx
  have pq : P (q+1) = P q * q := by rw [step,if_pos ⟨g,pr⟩]
  have bound (B : ℕ) (dv : B ∣ P (q+1)) (p : ℕ) (pp : Nat.Prime p) (pb : p ∣ B) : p ≤ q := by
    obtain ⟨r,hr,rp⟩ := ((Nat.prime_iff.mp pp).dvd_finset_prod_iff _).mp (pb.trans dv)
    obtain ⟨h,_,rr⟩ := mem_filter.mp hr
    have := mem_range.mp h
    have := (rr.eq_one_or_self_of_dvd p rp).resolve_left pp.ne_one
    omega
  by_cases small : X ≤ 2*(P q:ℝ)
  · exact ⟨q,P q,g,pr,lo,hi,(props q).1,(props q).2,by linarith,lo,.inl rfl,
        bound _ (by rw [pq]; exact dvd_mul_right _ _)⟩
  have q3 : 3 < q := by
    by_contra! h
    have eq : q = 3 := by omega
    rw [eq,show P (3+1) = 3 by decide] at hi
    norm_num at hi
    linarith
  have xp : 0 < X := by linarith
  let y := (P (q+1) : ℝ)/X
  have yl : 1 < y := (one_lt_div xp).mpr hi
  have yh : 2*y < q := by
    unfold y
    rw [← mul_div_assoc,div_lt_iff₀ xp,pq,Nat.cast_mul]
    have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    nlinarith
  obtain ⟨p,pg,pp,lt,a,b⟩ := deletion q y yl yh q3
  have m : p ∈ factors q := by simp [factors,pg,lt,pp]
  have dv : p ∣ P (q+1) := by rw [pq]; exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ m) _
  obtain ⟨B,hB⟩ := dv
  have divides : B ∣ P (q+1) := by rw [hB]; exact dvd_mul_left _ _
  have ps : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have size : (P (q+1) : ℝ) = p * (B:ℝ) := by exact_mod_cast hB
  have up := (div_le_iff₀ xp).mp a
  unfold y at b
  rw [← mul_div_assoc,le_div_iff₀ xp] at b
  refine ⟨q,B,g,pr,lo,hi,(props _).1.of_dvd_nat divides,
    Squarefree.squarefree_of_dvd divides (props _).2,?_,?_,.inr ⟨p,m,hB.symm⟩,bound B divides⟩
  · apply le_of_mul_le_mul_left _ ps
    nlinarith
  apply le_of_mul_le_mul_left _ ps
  linarith
end Wheel

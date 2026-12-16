import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
namespace Arithmetic
theorem dirichlet (c r N : ℕ) (hc : 0 < c) (h : Nat.Coprime c r) :
    ∃ n > N, Nat.Prime (c*n+r) := by
  letI : NeZero c := ⟨hc.ne'⟩
  obtain ⟨p,hp,pr,e⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime r c).mpr h.symm) (c*N+r)
  have he := (ZMod.natCast_eq_natCast_iff p r c).mp e
  obtain ⟨n,en⟩ := (Nat.modEq_iff_dvd' (show r ≤ p by omega)).mp he.symm
  have ep : c*n+r = p := by omega
  refine ⟨n,?_,ep.symm ▸ pr⟩
  by_contra! hle
  have := Nat.mul_le_mul_left c hle
  omega

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem separation (c r : ι → ℕ) (pos : ∀ i, 0 < c i)
    (prim : ∀ i, Nat.Coprime (c i) (r i))
    (distinct : ∀ i j, i ≠ j → c j * r i ≠ c i * r j) (i : ι) (N : ℕ) :
    ∃ n > N, Nat.Prime (c i*n+r i) ∧
      ∀ j, j ≠ i → ∃ d, 1 < d ∧ d < c j*n+r j ∧ d ∣ c j*n+r j := by
  let D := fun j => c j * r i + c i * r j
  obtain ⟨m,hm,pr⟩ := dirichlet _ _ (N+2+∑ j, D j) (pos i) (prim i)
  let A := fun j => c j*m+r j
  have large (j) : m ≤ A j := by
    exact (Nat.le_mul_of_pos_left _ (pos j)).trans (Nat.le_add_right _ _)
  have cop (j) (hne : j ≠ i) : Nat.Coprime (A i) (A j) := by
    apply pr.coprime_iff_not_dvd.mpr
    intro hd
    have e : c j * A i ≡ c i * A j [MOD A i] :=
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)).symm
    unfold A at e
    rw [mul_add,mul_add (c i) (c j*m),mul_left_comm (c j) (c i) m] at e
    have bound := single_le_sum (f:=D) (fun _ _ => Nat.zero_le _) (mem_univ j)
    unfold D at bound hm
    have v := large i
    unfold A at v
    exact distinct i j hne.symm ((Nat.ModEq.add_left_cancel' _ e).eq_of_lt_of_lt
      (by omega) (by omega))
  let Q := ∏ j ∈ univ.erase i, A j
  have hQ : 0 < Q := prod_pos fun j _ => by have := large j; omega
  have rel : Nat.Coprime (A i) (c i * Q) := by
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_mul_left_add_right _ _ _).mpr (prim i)).symm
    exact Nat.Coprime.prod_right fun j h => cop j (mem_erase.mp h).1
  obtain ⟨k,hk,hp⟩ := dirichlet _ _ 0 (Nat.mul_pos (pos i) hQ) rel.symm
  refine ⟨m+Q*k,by omega,?_,?_⟩
  · rw [show c i*(m+Q*k)+r i = c i * Q * k + A i by unfold A; ring]
    exact hp
  intro j hj
  have div : A j ∣ Q := dvd_prod_of_mem A (mem_erase.mpr ⟨hj,mem_univ _⟩)
  rw [show c j * (m + Q*k) + r j = A j + c j * (Q*k) by unfold A; ring]
  exact ⟨A j,by have := large j; omega,
    Nat.lt_add_of_pos_right (Nat.mul_pos (pos j) (Nat.mul_pos hQ hk)),
    dvd_add dvd_rfl (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left div _) _)⟩
def indicator (n : ℕ) : ZMod 2 := if Nat.Prime n then 1 else 0
theorem independent (c r : ι → ℕ) (pos : ∀ i, 0 < c i)
    (prim : ∀ i, Nat.Coprime (c i) (r i))
    (distinct : ∀ i j, i ≠ j → c j * r i ≠ c i * r j)
    (a : ι → ZMod 2) (N : ℕ)
    (vanish : ∀ n > N, ∑ j, a j * indicator (c j*n+r j) = 0) : ∀ i, a i = 0 := by
  intro i
  obtain ⟨n,hn,p,h⟩ := separation c r pos prim distinct i N
  have v := vanish n hn
  rw [sum_eq_single i] at v
  · simpa [indicator,p] using v
  · intro j _ hj
    obtain ⟨d,l,u,b⟩ := h j hj
    have np : ¬ Nat.Prime (c j*n+r j) := by
      intro pr
      rcases pr.eq_one_or_self_of_dvd d b with e|e <;> omega
    simp [indicator,np]
  · simp
end Arithmetic

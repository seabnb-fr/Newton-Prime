import ContextLaw
import Mathlib.RingTheory.Coprime.Lemmas
open Finset ContextLaw
namespace PacketCRT
variable {Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
variable (m : Q → ℕ) (pos : ∀ p, 0 < m p)
abbrev period := ∏ p, m p
include pos in
def residue (x : Fin (period m)) (p : Q) : Fin (m p) :=
  ⟨30*(period m-x.val)%m p,Nat.mod_lt _ (pos p)⟩
include pos in
def lanes (R : I → ℕ) (p : Q) (i : I) : Fin (m p) :=
  ⟨R i % m p,Nat.mod_lt _ (pos p)⟩
def active (R : I → ℕ) (x : Fin (period m)) :=
  univ.filter fun i => ∀ p, ¬m p ∣ 30*x.val + R i

omit [DecidableEq Q] in
theorem shift (x : Fin (period m)) (p : Q) :
    30*(period m-x.val) + 30*x.val ≡ 0 [MOD m p] := by
  rw [← Nat.mul_add,Nat.sub_add_cancel x.isLt.le,Nat.modEq_zero_iff_dvd]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem m (mem_univ p)) _

omit [DecidableEq I] [DecidableEq Q] in
theorem translate (R : I → ℕ) (x : Fin (period m)) :
    active m R x = mask (lanes m pos R) (residue m pos x) := by
  ext i
  simp only [active,mask,mem_filter,mem_univ,true_and]
  apply forall_congr'
  intro p
  apply not_congr
  rw [← Nat.modEq_zero_iff_dvd,add_comm]
  change R i + 30*x.val ≡ 0 [MOD m p] ↔ _
  rw [Fin.ext_iff]
  change _ ↔ 30*(period m-x.val) ≡ R i [MOD m p]
  exact ⟨fun h => Nat.ModEq.add_right_cancel' _ ((shift m x p).trans h.symm),
    fun h => (h.symm.add_right _).trans (shift m x p)⟩

theorem bijection (pair : Pairwise (fun i j => (m i).Coprime (m j)))
    (unit : ∀ p, (m p).Coprime 30) : Function.Bijective (residue m pos) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Fintype.card_pi,period]⟩
  intro x y he
  have eq (p : Q) : x.val ≡ y.val [MOD m p] := by
    have e : 30*(period m-x.val) ≡ 30*(period m-y.val) [MOD m p] :=
      congrArg Fin.val (congrFun he p)
    exact Nat.ModEq.cancel_left_of_coprime (unit p)
      (Nat.ModEq.add_left_cancel e ((shift m x p).trans (shift m y p).symm))
  apply Fin.ext
  apply Nat.ModEq.eq_of_lt_of_lt _ x.isLt y.isLt
  rw [Nat.modEq_iff_dvd]
  change ((∏ p, m p : ℕ) : ℤ) ∣ (y.val:ℤ) - x.val
  rw [Nat.cast_prod]
  exact Fintype.prod_dvd_of_coprime (fun i j h => (pair h).isCoprime)
    (fun p => Nat.modEq_iff_dvd.mp (eq p))

theorem distribution (R : I → ℕ) (pair : Pairwise (fun i j => (m i).Coprime (m j)))
    (unit : ∀ p, (m p).Coprime 30) (M : Finset I) :
    (∑ x, if active m R x = M then (1:ℤ) else 0) =
    ∑ U ∈ (Mᶜ : Finset I).powerset, (-1:ℤ)^U.card * survivors (lanes m pos R) (M ∪ U) := by
  rw [← inversion]
  simp_rw [translate m pos R]
  exact Equiv.sum_comp (Equiv.ofBijective _ (bijection m pos pair unit))
    (fun y => if mask (lanes m pos R) y = M then (1:ℤ) else 0)
end PacketCRT

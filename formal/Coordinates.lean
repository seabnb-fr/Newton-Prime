import Pair
import Ranks
open Module LinearMap Finset Binary Newton
namespace Coordinates
variable {I : Type} [Fintype I]

theorem select (V : Submodule F (I → F)) :
    ∃ S : Finset I, S.card ≤ finrank F V ∧
      ∀ x ∈ V, (∀ i ∈ S, x i = 0) → x = 0 := by
  classical
  by_cases z : V = ⊥
  · exact ⟨∅,by simp,by simp [z]⟩
  have non : ∃ x ∈ V, ∃ i, x i ≠ 0 := by
    by_contra! h
    exact z (eq_bot_iff.mpr (fun x hx => (show x = 0 from funext (h x hx))))
  obtain ⟨x,hx,i,hi⟩ := non
  let L : (I → F) →ₗ[F] F := LinearMap.proj i
  let U := V ⊓ LinearMap.ker L
  have lt : U < V := by
    refine ⟨inf_le_left,fun sub => hi ?_⟩
    exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp (sub hx)).2
  have smaller := Submodule.finrank_lt_finrank_of_lt lt
  obtain ⟨S,hs,h⟩ := select U
  refine ⟨insert i S, (card_insert_le _ _).trans (by omega),?_⟩
  intro y hy val
  apply h y
  · exact ⟨hy,LinearMap.mem_ker.mpr (val i (mem_insert_self _ _))⟩
  exact fun j hj => val j (mem_insert_of_mem hj)
termination_by finrank F V

variable {Y : Type} [AddCommGroup Y] [Module F Y]
theorem upper (A : (I → F) →ₗ[F] Y) :
    ∃ S : Finset I, S.card ≤ Fintype.card I - finrank F (LinearMap.range A) ∧
      ∀ x y, A x = A y → (∀ i ∈ S, x i = y i) → x = y := by
  have dim := A.finrank_range_add_finrank_ker
  rw [finrank_pi] at dim
  obtain ⟨S,hS,h⟩ := select (ker A)
  refine ⟨S,by omega,?_⟩
  intro x y he eq
  apply sub_eq_zero.mp
  apply h (x-y) (mem_ker.mpr (by rw [map_sub,he,sub_self]))
  intro i hi
  exact sub_eq_zero.mpr (eq i hi)

theorem lower (A : (I → F) →ₗ[F] Y) {J : Type} (query : (I → F) → J → Bool)
    (a : Tree J (I → F)) (n : ℕ)
    (resolves : ∀ x, A x = 0 → run (query x) a = x ∧ (path (query x) a).length ≤ n) :
    Fintype.card I - finrank F (LinearMap.range A) ≤ n := by
  classical
  obtain ⟨S,b,h⟩ := Moments.leaves a n
  let emb : ker A → ↥S := fun x => ⟨x.val,by
    obtain ⟨e,g⟩ := resolves x.val (mem_ker.mp x.property)
    exact e ▸ h _ g⟩
  have inj : Function.Injective emb := fun _ _ he => Subtype.ext (congrArg (fun t : ↥S => t.val) he)
  have size := Fintype.card_le_of_injective emb inj
  rw [Module.card_eq_pow_finrank (K:=F),ZMod.card,Fintype.card_coe] at size
  have low := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (size.trans b)
  have dim := A.finrank_range_add_finrank_ker
  rw [finrank_pi] at dim
  omega
end Coordinates

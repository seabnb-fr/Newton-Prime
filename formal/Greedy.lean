import Erasure
open Module LinearMap Finset Binary Packets
namespace Greedy
variable {I J : Type} [Fintype I] [DecidableEq J]
variable (row : J → (Word I →ₗ[F] F))

open Classical in
noncomputable def pick : List J → Submodule F (Word I) → Finset J
  | [], _ => ∅
  | j :: js, V => if V ≤ ker (row j) then pick js V
    else insert j (pick js (V ⊓ ker (row j)))

theorem invariant (js : List J) (V : Submodule F (Word I)) :
    (pick row js V).card ≤ finrank F V ∧
    ∀ x ∈ V, (∀ j ∈ pick row js V, row j x = 0) → ∀ j ∈ js, row j x = 0 := by
  induction js generalizing V with
  | nil => simp [pick]
  | cons j js ih =>
    rw [pick]
    split
    · next incl =>
      refine ⟨(ih V).1,fun x hx hz k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl|m
      · exact mem_ker.mp (incl hx)
      exact (ih V).2 x hx hz k m
    next nein =>
      let U := V ⊓ ker (row j)
      have lt : U < V := lt_of_le_of_ne inf_le_left (fun h => nein (le_trans h.ge inf_le_right))
      obtain ⟨b,t⟩ := ih U
      constructor
      · exact (card_insert_le j _).trans ((Nat.succ_le_succ b).trans
          (Submodule.finrank_lt_finrank_of_lt lt))
      intro x hx hz k hk
      have z := hz j (mem_insert_self _ _)
      rcases List.mem_cons.mp hk with rfl|m
      · exact z
      exact t x ⟨hx,mem_ker.mpr z⟩ (fun a ha => hz a (mem_insert_of_mem ha)) k m

noncomputable def restrictRows (js : List J) :
    Word I →ₗ[F] Word ↥(pick row js ⊤) :=
  LinearMap.pi fun j => row j.val

theorem basis (js : List J) (complete : ∀ x, (∀ j ∈ js, row j x = 0) → x = 0) :
    (pick row js ⊤).card = Fintype.card I ∧ Function.Bijective (restrictRows row js) := by
  classical
  obtain ⟨b,t⟩ := invariant row js ⊤
  have inj : Function.Injective (restrictRows row js) := by
    intro x y he
    apply sub_eq_zero.mp
    apply complete
    apply t _ Submodule.mem_top
    intro j hj
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun he ⟨j,hj⟩)
  have low := finrank_le_finrank_of_injective inj
  simp [Word,finrank_pi] at low b
  have eq := Nat.le_antisymm b low
  refine ⟨eq,?_⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨inj,by simp [Word,Fintype.card_fun,eq]⟩

variable {Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq I] (M : Q → Finset I)
abbrev States := (q : Q) → Word ↥(M q)

omit [Fintype I] in
theorem states : Fintype.card (States M) = 2^(∑ q, (M q).card) := by
  simp [States,Word,Fintype.card_pi,Fintype.card_fun,ZMod.card,prod_pow_eq_pow_sum]

omit [Fintype I] in
theorem optimal (k : ℕ) :
    (∃ code : States M → Fin k → Bool, Function.Injective code) ↔
      ∑ q, (M q).card ≤ k := by
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2),← states M]
  have size : Fintype.card (Fin k → Bool) = 2^k := by simp [Fintype.card_fun]
  rw [← size]
  constructor
  · rintro ⟨f,h⟩
    exact Fintype.card_le_of_injective f h
  intro le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  exact ⟨f,f.injective⟩
end Greedy

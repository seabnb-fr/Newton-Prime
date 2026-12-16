import FixedRanks
open Binary Arithmetic Ranks Equivalence Finset Module
namespace Full
open scoped Classical

theorem singleRank (f : Seq) (hf : PrimeSeq f) (D : Set ℕ) (u : D = {0} ∨ D = {1}) :
    finrank F (space f D) = if D = {0} then 1 else 2 := by
  classical
  suffices h : finrank F (space indicator D) = if D = {0} then 1 else 2 by
    rcases hf with rfl|rfl
    · exact h
    rw [← Equivalence.rank,h]
  rcases u with rfl|rfl
  · have eq : family indicator {0} = {indicator} := by
      ext x
      constructor
      · rintro ⟨d,hd,t,ht,rfl⟩
        have : d = 0 := hd
        subst d
        rw [show t = 0 by omega,origin]
        rfl
      intro hx
      exact ⟨0,rfl,0,by decide,(show x = indicator from hx).trans (origin _).symm⟩
    change finrank F (Submodule.span F (family indicator {0})) = _
    rw [eq,if_pos rfl]
    have ne : indicator ≠ 0 := by intro h; have z := congrFun h 2; exact (by decide : indicator 2 ≠ (0 : F)) z
    exact finrank_span_singleton ne
  let j : Fin 2 → J 0 := fun i =>
    if i = 0 then .inr 1 else .inl (some ⟨⟨0,by decide⟩,⟨0,by decide⟩⟩)
  have ij : Function.Injective j := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp [j] at he ⊢
  let g := fun t : Fin 2 => dec indicator 1 t.val
  have eq : g = basisRows indicator ∘ j := by funext i; fin_cases i <;> rfl
  have h : family indicator {1} = Set.range g := by
    ext x
    constructor
    · rintro ⟨d,hd,t,ht,rfl⟩
      have : d = 1 := hd
      subst d
      exact ⟨⟨t,ht⟩,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨1,rfl,i.val,i.isLt,rfl⟩
  change finrank F (Submodule.span F (family indicator {1})) = _
  rw [h,eq,finrank_span_eq_card ((basisLI 0).comp _ ij)]
  simp

theorem throughOne (f : Seq) (hf : PrimeSeq f) : finrank F (space f (Set.Iic 1)) = 3 := by
  suffices h : finrank F (space indicator (Set.Iic 1)) = 3 by
    rcases hf with rfl|rfl
    · exact h
    rw [← Equivalence.rank,h]
  let j : Fin 3 → J 0 := ![.inl none,.inr 1,.inl (some ⟨⟨0,by decide⟩,⟨0,by decide⟩⟩)]
  have ij : Function.Injective j := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp [j] at he ⊢
  have h : family indicator (Set.Iic 1) = Set.range (basisRows indicator ∘ j) := by
    ext x
    constructor
    · rintro ⟨d,hd,t,ht,rfl⟩
      change d ≤ 1 at hd
      rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
      · rw [show t = 0 by omega,origin]; exact ⟨0,rfl⟩
      rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
      · exact ⟨1,rfl⟩
      exact ⟨2,rfl⟩
    rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,by decide,0,by decide,(origin _).symm⟩
    · exact ⟨1,by decide,0,by decide,rfl⟩
    exact ⟨1,by decide,1,by decide,rfl⟩
  change finrank F (Submodule.span F (family indicator (Set.Iic 1))) = _
  rw [h,finrank_span_eq_card ((basisLI 0).comp _ ij),Fintype.card_fin]
end Full

import Full
open Binary Arithmetic Ranks Equivalence Finset Module
namespace Full
def family (f : Seq) (D : Set ℕ) : Set Seq := {x | ∃ d ∈ D, ∃ t < 2^d, x = dec f d t}
abbrev PrimeSeq (f : Seq) := f = indicator ∨ f = Z indicator
theorem deep {f : Seq} (hf : PrimeSeq f) (d t : ℕ) :
    dec f (d+2) 0 = 0 ∧ dec f (d+2) 2 = dec f 2 2 ∧
    (dec f (d+2) (2*t) = 0 ∨ dec f (d+2) (2*t) = dec f (d+2) 2) := by
  rcases hf with rfl|rfl
  · rw [(evenDeep d 0).1,(evenDeep d 1).1,(evenDeep 0 1).1,(evenDeep d t).1]
    by_cases h : t = 1 <;> simp [h]
  rw [(evenDeep d 0).2,(evenDeep d 1).2,(evenDeep 0 1).2,(evenDeep d t).2]
  by_cases h : t%2 = 1 <;> simp [h]

theorem principle {I : Type} [Fintype I] (D : Set ℕ) (b : Seq → I → Seq)
    (li : LinearIndependent F (b indicator))
    (eq : ∀ f, PrimeSeq f → family f D = insert 0 (Set.range (b f)))
    (f : Seq) (hf : PrimeSeq f) :
    finrank F (space f D) = Fintype.card I ∧ (family f D).ncard = Fintype.card I + 1 := by
  have sp (g) (hg : PrimeSeq g) : space g D = Submodule.span F (Set.range (b g)) := by
    change Submodule.span F (family g D) = _
    rw [eq g hg,Submodule.span_insert_zero]
  have base : finrank F (space indicator D) = Fintype.card I := by
    rw [sp _ (.inl rfl),finrank_span_eq_card li]
  have rankf : finrank F (space f D) = Fintype.card I := by
    rcases hf with rfl|rfl
    · exact base
    rw [← Equivalence.rank,base]
  refine ⟨rankf,?_⟩
  rw [sp f hf] at rankf
  have indep : LinearIndependent F (b f) :=
    linearIndependent_iff_card_eq_finrank_span.mpr rankf.symm
  have ne : (0 : Seq) ∉ Set.range (b f) := by
    rintro ⟨i,hi⟩
    exact indep.ne_zero i hi
  rw [eq _ hf,Set.ncard_insert_of_not_mem ne,← Set.image_univ,
    Set.ncard_image_of_injective _ indep.injective,Set.ncard_univ,Nat.card_eq_fintype_card]

theorem through (f : Seq) (hf : PrimeSeq f) (e : ℕ) :
    family f (Set.Iic (e+2)) = insert 0 (Set.range (basisRows (e:=e+1) f)) := by
  ext x
  constructor
  · rintro ⟨d,hd,t,ht,rfl⟩
    change d ≤ e+2 at hd
    cases d with
    | zero =>
      have : t = 0 := by omega
      exact .inr ⟨.inl none,by rw [this,origin]; rfl⟩
    | succ d =>
      rw [pow_succ] at ht
      rcases (show ∃ u, t = 2*u ∨ t = 2*u+1 from ⟨t/2,by omega⟩) with ⟨u,h|h⟩
      · rw [h]
        cases d with
        | zero =>
          have : u = 0 := by omega
          exact .inr ⟨.inr 1,by rw [this]; rfl⟩
        | succ k =>
          obtain ⟨_,eq,z|z⟩ := deep hf k u
          · exact .inl z
          exact .inr ⟨.inr 0,(z.trans eq).symm⟩
      rw [h]
      let i : Idx (e+1) := ⟨⟨d,by omega⟩,⟨u,by change u < 2^d; omega⟩⟩
      exact .inr ⟨.inl (some i),rfl⟩
  rintro (z|⟨i,rfl⟩)
  · exact ⟨2,by show 2 ≤ e+2; omega,0,by decide,z.trans (deep hf 0 0).1.symm⟩
  rcases i with (_|i)
  · rename_i j
    cases j with
    | none => exact ⟨0,Nat.zero_le _,0,by decide,(origin f).symm⟩
    | some j =>
      have d : depth j < e+2 := j.1.isLt
      have u : off j < 2^(depth j) := j.2.isLt
      exact ⟨depth j+1,d,bias j,by unfold bias; rw [pow_succ]; omega,rfl⟩
  fin_cases i
  · exact ⟨2,by show 2 ≤ e+2; omega,2,by decide,rfl⟩
  exact ⟨1,by show 1 ≤ e+2; omega,0,by decide,rfl⟩

theorem cumulativePrime (f : Seq) (hf : PrimeSeq f) (e : ℕ) :
    finrank F (space f (Set.Iic (e+2))) = 2^(e+2)+2 ∧
    (family f (Set.Iic (e+2))).ncard = 2^(e+2)+3 := by
  have a := principle _ _ (basisLI (e+1)) (fun g hg => through g hg e) f hf
  have size : Fintype.card (J (e+1)) = 2^(e+2)+2 := by
    unfold J Forms Idx
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => 2^j)]
    have sum (m : ℕ) : (∑ j ∈ range m, (2:ℕ)^j) + 1 = 2^m := by
      induction m with
      | zero => simp
      | succ k ih => rw [sum_range_succ,pow_succ]; omega
    rw [sum]
  rw [size] at a
  exact a
end Full

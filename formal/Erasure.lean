import Coordinates
open Binary Finset Module LinearMap
namespace Packets
variable {I : Type} [DecidableEq I]
abbrev Word (I : Type) := I → F
def unit (i : I) : Word I := Pi.single i 1
def clear (E : Finset I) (x : Word I) : Word I := fun i => if i ∈ E then 0 else x i
theorem single (i : I) (x : Word I) : x - clear {i} x = x i • unit i := by
  funext j
  by_cases h : j = i <;> simp [clear,h,unit,Pi.single_apply]
variable [Fintype I] {Y : Type} [AddCommGroup Y] [Module F Y]
theorem obstruction (B : Word I →ₗ[F] Y) (step : I → Y → Y)
    (ok : ∀ i x, step i (B x) = B (clear {i} x)) :
    ker B = Submodule.span F {e | ∃ i, e = unit i ∧ B e = 0} := by
  apply le_antisymm
  · intro x hx
    have hz : B x = 0 := mem_ker.mp hx
    have z (i : I) : B (clear {i} x) = 0 := by
      have c : clear {i} (0 : Word I) = 0 := by ext; simp [clear]
      rw [← ok,hz,← map_zero B,ok,c,map_zero]
    rw [← univ_sum_single x]
    apply Submodule.sum_mem
    intro i _
    by_cases h : x i = 0
    · simp [h]
    have b : B (unit i) = 0 := by
      have u := congrArg B (single i x)
      rw [map_sub,map_smul,z,hz,sub_zero] at u
      exact (smul_eq_zero.mp u.symm).resolve_left h
    have eq : (Pi.single i (x i) : Word I) = x i • unit i := by
      funext j
      by_cases ji : j = i <;> simp [unit,Pi.single_apply,ji]
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl,b⟩)
  apply Submodule.span_le.mpr
  rintro x ⟨i,_,h⟩
  exact mem_ker.mpr h

theorem noCompression (B : Word I →ₗ[F] Y) (step : I → Y → Y)
    (ok : ∀ i x, step i (B x) = B (clear {i} x)) (nz : ∀ i, B (unit i) ≠ 0)
    [FiniteDimensional F Y] : Function.Injective B ∧ Fintype.card I ≤ finrank F Y := by
  have inj : Function.Injective B := by
    rw [← ker_eq_bot,obstruction B step ok]
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl,h⟩
    exact (nz i h).elim
  exact ⟨inj,by simpa [Word,finrank_pi] using finrank_le_finrank_of_injective inj⟩

variable (A : Word I ≃ₗ[F] Word I)
def project (E : Finset I) (v : Word I) := A (clear E (A.symm v))
omit [Fintype I] in
theorem update (i : I) (v : Word I) :
    project A {i} v = v + A.symm v i • A (unit i) := by
  have h := congrArg A (single i (A.symm v))
  rw [map_sub,A.apply_symm_apply,map_smul] at h
  change v - project A {i} v = _ at h
  rw [← h]
  funext j
  exact (show ∀ x y : F, y = x + (x-y) by decide) _ _
omit [Fintype I] in
theorem compose (E D : Finset I) (v : Word I) :
    project A E (project A D v) = project A (E ∪ D) v := by
  simp only [project,A.symm_apply_apply]
  congr 1
  funext i
  by_cases e : i ∈ E <;> simp [clear,e]
omit [Fintype I] in
theorem commute (E D : Finset I) (v : Word I) :
    project A E (project A D v) = project A D (project A E v) := by
  rw [compose,compose,union_comm]
omit [Fintype I] in
theorem idem (E : Finset I) (v : Word I) : project A E (project A E v) = project A E v := by
  rw [compose,union_idempotent]
def transport {J : Type} (B : Word J ≃ₗ[F] Word J) (f : J → I) (v : Word I) :=
  B (A.symm v ∘ f)
omit [Fintype I] [DecidableEq I] in
theorem nested {J K : Type} (B : Word J ≃ₗ[F] Word J) (C : Word K ≃ₗ[F] Word K)
    (f : J → I) (g : K → J) (v : Word I) :
    transport B C g (transport A B f v) = transport A C (f ∘ g) v := by
  simp [transport,Function.comp_assoc]

def projector (E : Finset I) : Word I →ₗ[F] Word I where
  toFun := project A E
  map_add' v w := by
    unfold project
    rw [map_add,← map_add A]
    congr 1
    funext j
    by_cases h : j ∈ E <;> simp [clear,h]
  map_smul' a v := by
    unfold project
    rw [map_smul,RingHom.id_apply,← map_smul A]
    congr 1
    funext j
    by_cases h : j ∈ E <;> simp [clear,h]

def fill (E : Finset I) : Word ↥(Eᶜ : Finset I) →ₗ[F] Word I where
  toFun v i := if h : i ∈ Eᶜ then v ⟨i,h⟩ else 0
  map_add' _ _ := by funext i; by_cases h : i ∈ E <;> simp [h]
  map_smul' _ _ := by funext i; by_cases h : i ∈ E <;> simp [h]

theorem rank (E : Finset I) :
    finrank F (LinearMap.range (projector A E)) = Fintype.card I - E.card := by
  let L := A.toLinearMap.comp (fill E)
  have inj : Function.Injective L := by
    intro x y he
    have e : fill E x = fill E y := A.injective he
    funext i
    simpa [fill,show i.val ∉ E from mem_compl.mp i.property] using congrFun e i.val
  have eq : LinearMap.range (projector A E) = LinearMap.range L := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨fun i => A.symm y i.val,?_⟩
      change A (fill E (fun i => A.symm y i.val)) = A (clear E (A.symm y))
      congr 1
      funext i
      by_cases h : i ∈ E <;> simp [fill,clear,h]
    rintro ⟨y,rfl⟩
    refine ⟨L y,?_⟩
    change A (clear E (A.symm (A (fill E y)))) = A (fill E y)
    rw [A.symm_apply_apply]
    congr 1
    funext i
    by_cases h : i ∈ E <;> simp [fill,clear,h]
  rw [eq,LinearMap.finrank_range_of_inj inj]
  simp [Word,finrank_pi,card_compl]
end Packets

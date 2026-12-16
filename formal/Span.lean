import Ranks
open Binary Module Submodule
namespace Equivalence

def transform : Seq →ₗ[F] Seq where
  toFun := Z
  map_add' f g := funext (Binary.add f g)
  map_smul' a f := funext (scale a f)

theorem twice (f : Seq) : Z (Z f) = f := funext (inv f)
theorem inj : Function.Injective transform := Function.LeftInverse.injective (show
    Function.LeftInverse Z transform from twice)

def space (f : Seq) (D : Set ℕ) := span F {x | ∃ d ∈ D, ∃ r < 2^d, x = dec f d r}

theorem closed (V : Submodule F Seq) (g : ℕ → Seq) (r : ℕ)
    (h : ∀ t ≤ r, g t ∈ V) : (fun n => Z (fun t => g t n) r) ∈ V := by
  induction r using Nat.strong_induction_on generalizing g with
  | h r ih =>
    by_cases hz : r = 0
    · simp [hz]; exact h _ (by omega)
    let k := r/2
    have lt : k < r := by unfold k; omega
    rcases (show r = 2*k ∨ r = 2*k+1 by unfold k; omega) with u|u
    · rw [u]
      simp only [Binary.even]
      exact ih k lt (fun t => g (2*t)) fun t ht => h _ (by omega)
    rw [u]
    simp only [Binary.odd]
    exact ih k lt (fun t => g (2*t)+g (2*t+1)) fun t ht =>
      V.add_mem (h _ (by omega)) (h _ (by omega))

theorem inclusion (f : Seq) (D : Set ℕ) :
    (space (Z f) D).map transform ≤ space f D := by
  rw [map_le_iff_le_comap]
  apply span_le.mpr
  rintro _ ⟨d,hd,r,hr,rfl⟩
  change Z (dec (Z f) d r) ∈ space f D
  rw [show Z (dec (Z f) d r) = fun n => Z (fun t => f (2^d*n+t)) r from funext (digit f d r hr)]
  exact closed _ (dec f d) r fun t ht => subset_span ⟨d,hd,t,lt_of_le_of_lt ht hr,rfl⟩

theorem transport (f : Seq) (D : Set ℕ) :
    (space f D).map transform = space (Z f) D := by
  have a := inclusion (Z f) D
  rw [twice] at a
  refine le_antisymm a ?_
  intro x hx
  exact ⟨Z x,inclusion f D (show Z x ∈ (space (Z f) D).map transform from ⟨x,hx,rfl⟩),twice x⟩

theorem rank (f : Seq) (D : Set ℕ) :
    finrank F (space f D) = finrank F (space (Z f) D) := by
  rw [← transport]
  exact (equivMapOfInjective transform inj _).finrank_eq

def cut (N : ℕ) : Seq →ₗ[F] (Fin N → F) where
  toFun f i := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pad (N : ℕ) : (Fin N → F) →ₗ[F] Seq where
  toFun f n := if h : n < N then f ⟨n,h⟩ else 0
  map_add' f g := by funext n; by_cases h : n < N <;> simp [h]
  map_smul' a f := by funext n; by_cases h : n < N <;> simp [h]

theorem localZ (f g : Seq) (r : ℕ) (h : ∀ t ≤ r, f t = g t) : Z f r = Z g r := by
  have eq := Ranks.triangular (fun j => f j - g j) r (fun j hj => sub_eq_zero.mpr (h j hj.le))
  change transform (f-g) r = _ at eq
  simp only [map_sub,Pi.sub_apply,h r le_rfl,sub_self] at eq
  exact sub_eq_zero.mp eq
def finiteZ (N : ℕ) := (cut N).comp (transform.comp (pad N))
theorem compat (N : ℕ) (f : Seq) : finiteZ N (cut N f) = cut N (Z f) := by
  funext i
  apply localZ
  intro t ht
  simp [pad,cut,lt_of_le_of_lt ht i.isLt]

theorem window (N : ℕ) (f : Seq) (D : Set ℕ) :
    finrank F ((space f D).map (cut N)) = finrank F ((space (Z f) D).map (cut N)) := by
  have sur (x : Fin N → F) : cut N (pad N x) = x := by funext i; simp [cut,pad]
  have fi : Function.Injective (finiteZ N) := by
    apply Function.LeftInverse.injective (g:=finiteZ N)
    intro x
    rw [← sur x,compat,compat,twice]
  have eq : ((space f D).map (cut N)).map (finiteZ N) = (space (Z f) D).map (cut N) := by
    rw [← transport]
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨Z y,⟨y,hy,rfl⟩,(compat N y).symm⟩
    rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨cut N y,⟨y,hy,rfl⟩,compat N y⟩
  rw [← eq]
  exact (equivMapOfInjective _ fi _).finrank_eq
end Equivalence

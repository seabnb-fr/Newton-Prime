import Transfer
import Mathlib.Data.Fintype.Pi
open Finset Transfer
open scoped symmDiff
namespace Moments
variable {w : ℕ}

theorem restricted (J s t : Family w) (a : s ⊆ J) (b : t ⊆ J)
    (same : ∀ U ∈ J, row s U = row t U) : s = t := by
  by_contra ne
  have existsU : (s ∆ t).Nonempty := by
    by_contra h
    apply ne
    ext x
    have m : x ∉ s ∆ t := fun v => h ⟨x,v⟩
    rw [mem_symmDiff] at m
    tauto
  obtain ⟨U,hu,mx⟩ := exists_max_image _ card existsU
  have uj : U ∈ J := by
    rcases mem_symmDiff.mp hu with h|h
    · exact a h.1
    exact b h.1
  have e : hits (s ∆ t) U = {U} := by
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      obtain ⟨z,l⟩ := mem_filter.mp hy
      exact (eq_of_subset_of_card_le l (mx y z)).symm
    rintro rfl
    exact mem_filter.mpr ⟨hu,Subset.rfl⟩
  have v := (agree s t U).mp (same U uj)
  simp [e] at v

theorem optimalWidth (J : Family w) (n : ℕ) (code : Family w → Fin n → Bool)
    (ok : ∀ s t, s ⊆ J → t ⊆ J → code s = code t → s = t) : J.card ≤ n := by
  let f := fun s : ↥J.powerset => code s.val
  have inj : Function.Injective f := fun x y eq => Subtype.ext
    (ok _ _ (mem_powerset.mp x.property) (mem_powerset.mp y.property) eq)
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,card_powerset,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

def degree (w R : ℕ) := min w (Nat.log 2 R + 1)
theorem capped (w R : ℕ) : LightCorrect (rows w (degree w R)) R := by
  by_cases h : Nat.log 2 R + 1 ≤ w
  · rw [degree,min_eq_right h]
    exact rowCode _ _ _ (Nat.lt_pow_succ_log_self (by decide) R)
  rw [degree,min_eq_left (by omega)]
  intro s t _ _ eq
  apply restricted univ s t (subset_univ _) (subset_univ _)
  intro U _
  exact congrFun eq ⟨U,(level _).mpr (by simpa using card_le_univ U)⟩

theorem padded {I : Type} (R : ℕ) (lab : I → Mask w) (inj : Function.Injective lab) :
    LightCorrect (fun s : Finset I => rows w (degree w R) (s.image lab)) R := by
  intro s t a b h
  have eq := capped w R (s.image lab) (t.image lab) (card_image_le.trans a) (card_image_le.trans b) h
  ext i
  have iff := congrArg (fun S : Family w => lab i ∈ S) eq
  simpa [mem_image,inj.eq_iff] using iff
end Moments

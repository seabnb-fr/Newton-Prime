import Transfer
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Finset Transfer Real
namespace Cost
theorem count (B R S : ℕ) (code : Finset (Fin B) → Fin S → Bool)
    (ok : LightCorrect code R) : B^R ≤ 2^S * R^R := by
  classical
  let L := {s : Finset (Fin B) // s.card ≤ R}
  have emb (s : L) : Nonempty (↥s.val ↪ Fin R) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using s.property
  let idx := fun s => Classical.choice (emb s)
  let supp : (Fin R → Fin B) → L := fun f =>
    ⟨univ.image f,card_image_le.trans (by simp)⟩
  let seq := fun (s : L) (f : Fin R → ↥s.val) => fun i => idx s (f i)
  let pack := fun f : Fin R → Fin B => (code (supp f).val,
    seq (supp f) (fun i => ⟨f i,mem_image_of_mem f (mem_univ i)⟩))
  have key (s t : L) (hs : code s.val = code t.val)
      (u : Fin R → ↥s.val) (v : Fin R → ↥t.val) (h : seq s u = seq t v) :
      ∀ i, (u i).val = (v i).val := by
    have e : s = t := Subtype.ext (ok _ _ s.property t.property hs)
    subst t
    intro i
    exact congrArg Subtype.val ((idx s).injective (congrFun h i))
  have inj : Function.Injective pack := by
    intro f g h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    exact funext (key _ _ a _ _ b)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective pack inj
theorem logBound {z : ℝ} (hz : 0 < z) : log z ≤ z * log 2 := by
  have a := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have b := log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at b
  have c := log_le_sub_one_of_pos (show 0 < z/2 by positivity)
  rw [log_div hz.ne' (by norm_num)] at c
  have d : 1/2 ≤ log 2 := by linarith
  nlinarith
theorem proxy (B R S : ℕ) (code : Finset (Fin B) → Fin S → Bool)
    (ok : LightCorrect code R) (w C c l m : ℝ)
    (bw : w ≤ (B:ℝ)^2) (rw : (R:ℝ)^4 ≤ w) (rp : 0 < R)
    (cp : 0 < C) (mp : 0 < m) (lp : 0 < l)
    (ell : l = logb 2 w)
    (budget : c*l*m ≤ R * logb 2 (w/(C*B*m))) :
    C*c/4 * l^4 * m^2 ≤ w/B * S * l^2 := by
  have r : 0 < (R:ℝ) := by exact_mod_cast rp
  have wp : 0 < w := lt_of_lt_of_le (by positivity) rw
  have b : 0 < (B:ℝ) := by
    have : B ≠ 0 := by intro h; simp [h] at bw; linarith
    positivity
  have two : 0 < log 2 := log_pos (by norm_num)
  have cap : (B:ℝ)^R ≤ (2:ℝ)^S * (R:ℝ)^R := by exact_mod_cast count B R S code ok
  have v := log_le_log (by positivity) cap
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at v
  have x := log_le_log wp bw
  have y := log_le_log (by positivity) rw
  rw [log_pow] at x y
  norm_num at x y
  have el : l * log 2 = log w := (eq_div_iff two.ne').mp ell
  have width : (R:ℝ)*l ≤ 4*S := by
    apply le_of_mul_le_mul_right _ two
    rw [mul_assoc,el]
    nlinarith [mul_le_mul_of_nonneg_left x r.le,mul_le_mul_of_nonneg_left y r.le]
  let z := w/(C*B*m)
  have zp : 0 < z := by unfold z; positivity
  have le : logb 2 z ≤ z := (div_le_iff₀ two).mpr (logBound zp)
  have bz : c*l*m ≤ R*z := budget.trans (mul_le_mul_of_nonneg_left le r.le)
  have ez : z * (C*B*m) = w := div_mul_cancel₀ _ (by positivity)
  calc
    _ = c*l*m * (C*m*l^3/4) := by ring
    _ ≤ (R*z) * (C*m*l^3/4) := mul_le_mul_of_nonneg_right bz (by positivity)
    _ = (R*l) * (z*C*m*l^2/4) := by ring
    _ ≤ (4*S) * (z*C*m*l^2/4) := mul_le_mul_of_nonneg_right width (by positivity)
    _ = w/B * S * l^2 := by rw [← ez]; field_simp; ring
end Cost

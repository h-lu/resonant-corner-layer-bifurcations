module
public import Resonant.PairAxes.Two

@[expose] public noncomputable section
namespace Corner.PairCubic
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes
variable {D : PairAxes.Two} {z w₀ : E 4} {v₁ v₂ u₁ u₂ : E 2} {α β : ℂ}

def energy (D : PairAxes.Two) (B C : ℝ) (z : E 4) :=
  B/8*((‖D.fst z‖^2)^2+(‖D.snd z‖^2)^2) + C/4*‖D.fst z‖^2*‖D.snd z‖^2

def amp (B C : ℝ) (u v : E 2) := (B*‖u‖^2 + C*‖v‖^2)/2

def field (D : PairAxes.Two) (B C : ℝ) (z : E 4) :=
  D.join (amp B C (D.fst z) (D.snd z) • D.fst z) (amp B C (D.snd z) (D.fst z) • D.snd z)

lemma energy_eq (hu : ‖D.fst z‖^2 = 2*‖α‖^2) (hv : ‖D.snd z‖^2 = 2*‖β‖^2) :
    2*energy D B C z = quartic B C α β := by
  rw [energy,hu,hv,quartic,norm_mul]
  ring

lemma smooth (D : PairAxes.Two) (B C : ℝ) : ContDiff ℝ ∞ (energy D B C) := by
  have h := (contDiff_norm_sq ℝ).comp D.fst.contDiff (n := ∞)
  have g := (contDiff_norm_sq ℝ).comp D.snd.contDiff (n := ∞)
  exact (contDiff_const.mul ((h.pow 2).add (g.pow 2))).add ((contDiff_const.mul h).mul g)

lemma regular (D : PairAxes.Two) (B C : ℝ) : ContDiff ℝ ∞ (field D B C) := by
  have h := (contDiff_norm_sq ℝ).comp D.fst.contDiff (n := ∞)
  have g := (contDiff_norm_sq ℝ).comp D.snd.contDiff (n := ∞)
  exact D.split.symm.contDiff.comp
    (((((contDiff_const.mul h).add (contDiff_const.mul g)).div_const 2).smul D.fst.contDiff).prodMk
      ((((contDiff_const.mul g).add (contDiff_const.mul h)).div_const 2).smul D.snd.contDiff))

lemma radial (D : PairAxes.Two) (B C : ℝ) (z : E 4) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => energy D B C (t • z)) 0 / n.factorial =
      if n = 4 then energy D B C z else 0 := by
  have he : (fun t : ℝ => energy D B C (t • z)) = fun t : ℝ => energy D B C z*t^4 := by
    ext t
    simp only [energy,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  rw [he,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst n
    field_simp
  · simp

lemma gradient_eq (D : PairAxes.Two) (B C : ℝ) : gradient (energy D B C) = field D B C := by
  ext1 z
  apply ext_inner_right ℝ
  intro y
  have h₁ := (hasStrictFDerivAt_norm_sq (D.fst z)).hasFDerivAt.comp z D.fst.hasFDerivAt
  have h₂ := (hasStrictFDerivAt_norm_sq (D.snd z)).hasFDerivAt.comp z D.snd.hasFDerivAt
  have he := (((h₁.pow 2).add (h₂.pow 2)).const_mul (B/8)).add
    ((h₁.const_mul (C/4)).mul h₂)
  rw [inner_gradient_left,show fderiv ℝ (energy D B C) z = _ from he.fderiv,field,
    D.inner_join,real_inner_smul_left,real_inner_smul_left]
  simp [amp]
  ring

end Corner.PairCubic

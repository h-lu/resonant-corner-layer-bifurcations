module
public import Resonant.WeightRank.Change

@[expose] public noncomputable section
namespace Corner.WeightRank
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}

lemma control (hv : Calibrated v) (B : Sheet N) (hne : B.D.Nonempty)
    (hu : Reference v B.d B.D U) (hw : Expansion v B.d B.D U W) :
    ∃ C > 0, ∀ y ∈ B.D, |beta v B.d W y|+1 ≤ C * alpha v B.d y := by
  obtain ⟨u,hr,he⟩ := Effective.coefficient hv B.hd B.label hu hw
  have hr' := (Surface.c2 hr).cont.mono B.label.1
  have ha := data hv B hne
  obtain ⟨C,hC⟩ := B.compact.exists_bound_of_continuousOn
    ((hr'.abs.add (continuousOn_const (c := (1:ℝ)))).div ha.hw (fun y hy => (ha.weight y hy).ne'))
  refine ⟨|C|+1,by positivity,fun y hy => ?_⟩
  rw [← he hy,← div_le_iff₀ (ha.weight y hy)]
  exact le_trans (le_abs_self _) ((hC y hy).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

lemma shift (A : SurfaceSpec.Expansion s) (S : SurfaceSpec.Expansion q)
    (hp : ∀ y ∈ B.D, |V y + ρ y| + b ≤ δ * ρ y)
    (hh : 0 < h) (hd : δ ∈ Icc (0:ℝ) (1/2)) :
    count A (h/(1-δ)) ≤ (S.val ⁻¹' Iic (-b)).ncard ∧
    (S.val ⁻¹' Iic b).ncard ≤ count A (h/(1+δ)) := by
  apply squeeze A S hh (by linarith [hd.2]) (by linarith [hd.1])
  · intro y hy
    have h₁ := (le_abs_self _).trans (show |V y+ρ y| ≤ δ * ρ y - b from le_sub_iff_add_le.mpr (hp _ hy))
    have h₂ : (1-δ)^2 ≤ 1-δ := by nlinarith [hd.1,hd.2]
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (s.weight _ hy).le]
  intro y hy
  have h₁ := (neg_le_abs _).trans (show |V y+ρ y| ≤ δ * ρ y - b from le_sub_iff_add_le.mpr (hp _ hy))
  have h₂ : 1+δ ≤ (1+δ)^2 := by nlinarith [hd.1]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (s.weight _ hy).le]

end Corner.WeightRank

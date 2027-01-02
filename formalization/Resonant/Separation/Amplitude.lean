module
public import Resonant.Separation.Vanishing

@[expose] public noncomputable section
namespace Corner.Separation
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}
open Directional Corner.Germ
variable {P W : ℝ}

lemma shift_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : (ℝ × ℝ) × Y → ℝ} {y : Y} {r x b : ℝ}
    (hx : |x| ≤ r)
    (hs : ∀ u, |u| ≤ r → ContDiffAt ℝ ∞ F ((t,u),y))
    (hb : ∀ u, |u| ≤ r → ‖iteratedFDeriv ℝ 1 F ((t,u),y)‖ ≤ b) :
    ‖F ((t,x),y) - F ((t,0),y)‖ ≤ b * |x| := by
  let γ := fun u : ℝ => ((t,u),y)
  have hg : ContDiff ℝ ∞ γ := by unfold γ; fun_prop
  obtain ⟨u,hu,he⟩ := mean_drift (t := x) (F ∘ γ) (fun u hu =>
    (hs _ (hu.trans hx)).comp u hg.contDiffAt)
  have hγ : HasDerivAt γ ((0,1),0) u :=
    ((hasDerivAt_const u t).prodMk (hasDerivAt_id' u)).prodMk (hasDerivAt_const u y)
  have hd := (((hs _ (hu.trans hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u hγ).deriv
  rw [hd,Real.norm_eq_abs] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg x)
  have hh := hb u (hu.trans hx)
  rw [norm_iteratedFDeriv_one] at hh
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simpa [Prod.norm_def] using hh

lemma amplitude {g : RealPath N} {x c a b : ℝ}
    (s : Slice B (g.data 0) (g.ref 0) (g.graph 0) H L T t)
    (ht : t ∈ timeBox H p) (hx : |x| ≤ H^T) (ha : 0 ≤ a)
    (hv : ‖vecD B (g.graph 0) t‖ ≤ c)
    (hs : RealSmall B.d.Ω H p g a) (hb : RealJetBounds B.d.Ω H T p g 1 b) :
    ‖waveD B (g.graph 0) t x‖ ≤ a + (b+c)*|x| := by
  have hh : 0 ≤ b := by
    obtain ⟨v,_,h⟩ := hb.2.2.1
    exact (norm_nonneg _).trans (h t ht).1
  have hc := (norm_nonneg _).trans hv
  obtain ⟨v,_,h⟩ := hb.2.2.2.2.1
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  have h₁ := shift_bound (F := fun z : (ℝ × ℝ) × E N => (g.graph 0).z z.1.1 z.1.2 z.2)
    (t := t) (y := y.val) hx (fun _ hu => s.correction_reg hu y.2)
    (b := b) (fun u hu => (h ((t,u),y.val) ⟨⟨ht,abs_le.mp hu⟩,y.2⟩).1)
  have h₂ : ‖(g.graph 0).ψ t y‖ ≤ c := by
    rw [s.vec_real y]
    exact ((vecD B (g.graph 0) t).norm_coe_le_norm y).trans hv
  have h₃ : ‖(g.graph 0).z t 0 y‖ ≤ a := (hs.2 _ ht _ y.2).2.1
  rw [← s.wave_real hx y,RealChart.w,Pi.add_apply,Pi.smul_apply]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have h₄ := norm_le_norm_sub_add ((g.graph 0).z t x y) ((g.graph 0).z t 0 y)
  linarith only [h₄,h₁,h₃,mul_le_mul_of_nonneg_left h₂ (abs_nonneg x)]
end Corner.Separation

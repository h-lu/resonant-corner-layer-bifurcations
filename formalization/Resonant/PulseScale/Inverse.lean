module
public import Resonant.PulseScale.Scan

@[expose] public noncomputable section
namespace Corner.PulseScale
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open  RefBuild NormalODE
variable {N i j k n l : ℕ} {d : Data N} {x y z : E N} {v : Normal}
  {D E' K O S : Set (E N)} {p q ρ φ : Field N} {A B W : Coeff N}
  {U V F : Family N} {h t a b s r : ℝ} {χ χb : Line}
  {Y Z : E N → Line}
variable {f g u w : Family N} {o : Option (Fin N)} {c C : ℝ} {m : ℤ}

lemma act_inv (hf : Nice K f) (hn : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, f h x ≠ 0)
    (o : Option (Fin N)) :
    RefBuild.Near K (actD o f⁻¹) ((fun _ _ => (-1:ℝ)) * actD o f * f⁻¹ * f⁻¹) := by
  have hg : Nice K f⁻¹ := by
    filter_upwards [hf,hn] with h hh hn x hx
    exact (hh x hx).inv (hn x hx)
  have hr : RefBuild.Near K (f*f⁻¹) (fun _ _ => 1) := by
    filter_upwards [hf,hn] with h hh hn x hx
    exact ((hh x hx).continuousAt.eventually_ne (hn x hx)).mono fun _ he =>
      mul_inv_cancel₀ he
  have he := hr.act o
  rw [show actD o (fun _ _ => 1 : Family N) = 0 by cases o <;> ext <;> simp [actD,df]] at he
  filter_upwards [hf,hn,he,act_mul hf hg o] with h hh hn he hm x hx
  filter_upwards [(hh x hx).continuousAt.eventually_ne (hn x hx),he _ hx,hm _ hx] with
    ⟨t,y⟩ ht he hm
  have e : actD o f t y * (f t y)⁻¹ + f t y * actD o f⁻¹ t y = 0 := hm.symm.trans he
  change f t y ≠ 0 at ht
  change actD o f⁻¹ t y = -1 * actD o f t y * (f t y)⁻¹ * (f t y)⁻¹
  field_simp at e ⊢
  linarith

lemma Slow.inverse (hf : Slow K ρ 0 f) (hr : Size K 0 (fixed ρ))
    (hn : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, f h x ≠ 0) (he : Weak K ρ 0 f⁻¹) :
    Slow K ρ 0 f⁻¹ := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_,he⟩
    filter_upwards [hf.smooth,hn] with h hh hn x hx
    exact (hh x hx).inv (hn x hx)
  | succ n ih =>
    refine ⟨ih,fun o => ?_⟩
    have ht := (((of_stage (const_est K 0 (-1) n)).mul (hf.act o n) hr).mul ih hr).mul ih hr
    simp only [add_zero] at ht
    exact ht.congr (act_inv hf.smooth hn o).symm


end Corner.PulseScale

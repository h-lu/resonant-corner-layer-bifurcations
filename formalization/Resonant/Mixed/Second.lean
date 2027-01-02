module
public import Resonant.Mixed.Time

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}


variable {σ : ι → ℝ} {a c f₀ : ι → Line} {u v : Line} {t : ℝ}

lemma product_deriv (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun z => (u z)^2 * v z) t =
      2 * u t * deriv u t * v t + (u t)^2 * deriv v t := by
  refine ((hu.hasDerivAt.pow 2).mul hv.hasDerivAt).deriv.trans ?_
  simp

lemma product_second (hu : ContDiffAt ℝ ∞ u t) (hv : ContDiffAt ℝ ∞ v t) :
    deriv (deriv (fun z => (u z)^2 * v z)) t =
      2 * (deriv u t)^2 * v t + u t *
        (2 * deriv (deriv u) t * v t + 4 * deriv u t * deriv v t + u t * deriv (deriv v) t) := by
  have he : deriv (fun z => (u z)^2 * v z) =ᶠ[𝓝 t] fun z =>
      2 * u z * deriv u z * v z + (u z)^2 * deriv v z :=
    ((nearby hu).and (nearby hv)).mono fun _ h => product_deriv h.1 h.2
  have h := (hu.differentiableAt (by simp)).hasDerivAt
  have g := (hv.differentiableAt (by simp)).hasDerivAt
  have h₁ := ((hu.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have g₁ := ((hv.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hs := ((((h.const_mul 2).mul h₁).mul g).add ((h.pow 2).mul g₁))
  refine ((hs.congr_of_eventuallyEq he).deriv).trans ?_
  simp only [Pi.mul_apply,Pi.pow_apply]
  ring

lemma sub_second (hu : ContDiffAt ℝ ∞ u t) (hv : ContDiffAt ℝ ∞ v t) :
    deriv (deriv (fun z => u z - v z)) t =
      deriv (deriv u) t - deriv (deriv v) t := by
  have he : deriv (fun z => u z - v z) =ᶠ[𝓝 t] fun z => deriv u z - deriv v z :=
    ((nearby hu).and (nearby hv)).mono fun _ h => (h.1.hasDerivAt.sub h.2.hasDerivAt).deriv
  have h₁ := ((hu.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have g₁ := ((hv.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  exact ((h₁.sub g₁).congr_of_eventuallyEq he).deriv

def Initial (R : Regime ι) (σ : ι → ℝ) (u : ι → Line) :=
  Cost R true (fun i => u i (σ i)) ∧ Cost R true (fun i => deriv (u i) (σ i))

def Bends (R : Regime ι) (σ : ι → ℝ) (u a c : ι → Line) :=
  Cost R true (fun i => iteratedDeriv 2 (u i) (σ i) -
    2 * (deriv (a i) (σ i))^2 * c i (σ i))

lemma bending (ha : Path R σ false 2 a) (hc : Path R σ false 2 c)
    (hb : Cost R true (fun i => a i (σ i)))
    (hr : Path R σ true 2 (fun i t => f₀ i t - (a i t)^2 * c i t))
    (hf : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (f₀ i) (σ i)) :
    Initial R σ f₀ ∧ Bends R σ f₀ a c := by
  have hg := (ha.pow 2).mul hc
  have hp := hb.mul ha.val
  have h1 := ha.deriv.val
  have h2 := ha.deriv.deriv.val
  have h3 := hc.deriv.val
  have h4 := hc.deriv.deriv.val
  have ht := (hb.mul_left (Cost.const R (2:ℝ))).mul h1
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply (hr.val.add (hp.mul hc.val)).congr
    exact Eventually.of_forall fun i => by simp [sq]
  · apply (hr.deriv.val.add ((ht.mul hc.val).add (hp.mul h3))).congr
    filter_upwards [hf,hg.reg,ha.reg,hc.reg] with i hi hi' hu hv
    have he := ((hi.differentiableAt (by simp)).hasDerivAt.sub
      (hi'.differentiableAt (by simp)).hasDerivAt).deriv
    rw [show deriv (fun t => f₀ i t - a i t ^ 2 * c i t) (σ i) = _ from he,
      product_deriv (hu.differentiableAt (by simp)) (hv.differentiableAt (by simp))]
    ring
  · have hu := (((Cost.const R (2:ℝ)).mul h2).mul hc.val).add
      (((Cost.const R (4:ℝ)).mul h1).mul h3)
    apply (hr.deriv.deriv.val.add (hb.mul (hu.add (ha.val.mul h4)))).congr
    filter_upwards [hf,hg.reg,ha.reg,hc.reg] with i hi hi' hu hv
    rw [sub_second hi hi',product_second hu hv,show iteratedDeriv 2 (f₀ i) = deriv (deriv (f₀ i)) by
      change iteratedDeriv (1+1) _ = _
      rw [iteratedDeriv_succ,iteratedDeriv_one]]
    ring

end Corner.Mixed

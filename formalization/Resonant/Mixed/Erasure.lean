module
public import Resonant.Mixed.Chain
public import Resonant.Scalar.Bottom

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


open ScalarModel
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A]
    {p : ι → ℝ → Param A} {σ : ι → ℝ} {s a : ι → Line}

lemma erase (hp : Path R σ false n p)
    (he : Path R σ true n (fun i t => (p i t).1.2))
    (ht : Tendsto (fun i => p i (σ i)) R.l (𝓝 0)) (G : Param A → ℝ)
    (hg : ContDiffAt ℝ ω G 0) :
    Path R σ true n (fun i t => G (p i t) - G (clear (p i t))) := by
  have h0 : Path R σ true n (fun _ _ => (0:Core A)) := Run.fixed (Cost.zero ..)
  have h1 : Path R σ true n (fun _ _ => (0:ℝ)) := Run.fixed (Cost.zero ..)
  have hc := hp.map (clear_reg.contDiffAt (x := (0:Param A))) ht
  refine hp.delta hc ?_ hg ht ((clear_reg.continuous.tendsto _).comp ht)
  apply ((h0.prod he).prod h1).congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun t =>
    Prod.ext (Prod.ext (sub_self _) (sub_zero _)) (sub_self _)

lemma principal_error {G q : Param A → ℝ} (hg : ContDiffAt ℝ ω G 0)
    (hq : ∀ᶠ z in 𝓝 (0:Param A), G (clear z) = z.2^2 * q z)
    (hp : Path R σ false n p) (he : Path R σ true n (fun i t => (p i t).1.2))
    (hs : Path R σ false n s) (ht : Tendsto (fun i => p i (σ i)) R.l (𝓝 0))
    (ha : ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (σ i), s i t * (p i t).2 = a i t) :
    Path R σ true n (fun i t => depthValue G (p i) (s i) t - (a i t)^2 * q (p i t)) := by
  apply ((erase hp he ht G hg).mul_left (hs.pow 2)).congr
  filter_upwards [ha,hp.reg,ht.eventually hq.eventually_nhds] with i ha hp hv
  filter_upwards [ha,hp.continuousAt.eventually hv] with t hb hw
  rw [depthValue,hw,← hb,mul_pow,mul_sub,mul_assoc]
end Corner.Mixed

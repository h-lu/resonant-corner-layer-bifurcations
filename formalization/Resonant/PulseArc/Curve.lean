module
public import Resonant.PulseArc.Center

@[expose] public noncomputable section
namespace Corner.PulseArc
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ β θ q P Q : ℝ} {hh : Down p.H}
open Corner.Separation
open Pulse
variable {r₂ r₃ : Controls} {Ξ' : ℕ → Controls → ScalarChart N}
open Turning
variable {g₁ y₁ c₁ f₁ h₁ : ℕ → Controls → Line} {η ξ δ : ℝ}

def approaches (hh : Down H) (F : ℕ → Controls → ℝ) (a : ℝ) :=
  Tendsto (Control.point F) (indexed hh ControlLine).l (𝓝 a)

lemma approaches.of_error {F : ℕ → Controls → ℝ}
    (he : Vanishing (fun i r => F i r - a)) (hh : Down H) : approaches hh F a := by
  have ho := he.origin hh
  unfold Origin at ho
  have h := ho.add_const a
  simpa only [zero_add,Control.point,sub_add_cancel] using! h

lemma approaches.close {F : ℕ → Controls → ℝ} (h : approaches hh F a) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ r, Box r → |F i r - a| < ε := by
  filter_upwards [indexed_iff.mp (Metric.tendsto_nhds.mp h ε he)] with i hi r hr
  simpa only [Control.point,Real.dist_eq] using hi (⟨r,hr⟩,⟨r,hr⟩)

structure Curve (hh : Down H) (f : ℕ → Controls → Line) (q a : ℝ) : Prop where
  regular : Control.Interval hh q f
  tiny : FlatStart H f
  limit : approaches hh (fun i r => iteratedDeriv 2 (f i r) 0) (-2*a^2)

lemma curve (he : Minimum.Estimates hh Ξ g₁ y₁ c₁)
    (hv : Vanishing (fun i r => deriv (Ξ i r).b 0 - 2*a))
    (hi : Control.Interval hh q (fun i r => (Ξ i r).m)) :
    Curve hh (fun i r => (Ξ i r).m) q a := by
  refine ⟨hi,flat he,approaches.of_error ?_ hh⟩
  simpa only [neg_mul,sub_neg_eq_add] using Minimum.curvature_limit he hv

lemma mixed {f g : Line} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    iteratedDeriv 2 (fun t => f t * g t) 0 - iteratedDeriv 2 f 0 * g 0 =
      deriv f 0 * (2*deriv g 0) + f 0 * iteratedDeriv 2 g 0 := by
  have h₁ : ContDiffAt ℝ 2 f 0 := hf.of_le (by simp)
  have h₂ : ContDiffAt ℝ 2 g 0 := hg.of_le (by simp)
  rw [iteratedDeriv_fun_mul h₁ h₂]
  norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_zero,iteratedDeriv_one]
  ring

lemma Curve.product (hf : Curve hh f₁ q a) (hg : Control.Interval hh q g₁)
    (hu : approaches hh (fun i r => g₁ i r 0) 1) :
    Curve hh (fun i r t => f₁ i r t * g₁ i r t) q a := by
  have h₁ := Track.tame hf.regular
  have h₂ := Track.tame hg
  refine ⟨fun n => (hf.regular n).mul (hg n),hf.tiny.product h₁ h₂,?_⟩
  have he : Control.Rapid p.H (fun i r =>
      iteratedDeriv 2 (fun t => f₁ i r t * g₁ i r t) 0 - iteratedDeriv 2 (f₁ i r) 0 * g₁ i r 0) := by
    refine ((hf.tiny.slope.left ((Rate.fixed p.H (2:ℝ)).poly.mul h₂.speed hh) hh).add
      (hf.tiny.value.left (h₂.poly 2) hh)).congr ?_
    filter_upwards [h₁.regular,h₂.regular] with i hi hj r u hr hu
    filter_upwards [hi r u hr hu,hj r u hr hu] with a ha hb
    exact mixed ha hb
  have ho := (he.vanish hh).origin hh
  have h₀ := hf.limit
  unfold Origin at ho
  unfold approaches at h₀ hu
  have hm := ho.add (h₀.mul hu)
  simpa only [Control.point,zero_add,mul_one,sub_add_cancel] using! hm


end Corner.PulseArc

module
public import Resonant.Carrier.Strong

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


structure Circular (a : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ a
  per : Function.Periodic a period

lemma Circular.first (ha : Circular a₀) : Circular (deriv a₀) :=
  ⟨(contDiff_infty_iff_deriv.mp ha.smooth).2,Strip.deriv_periodic ha.per⟩

lemma Circular.diff (ha : Circular a₀) : Differentiable ℝ a₀ := ha.smooth.differentiable (by simp)

lemma Circular.mul (ha : Circular a₀) (hb : Circular a₁) : Circular (a₀*a₁) :=
  ⟨ha.smooth.mul hb.smooth,ha.per.mul hb.per⟩

lemma Circular.conj (ha : Circular a₀) : Circular (star a₀) :=
  ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.comp ha.smooth,ha.per.comp star⟩

lemma Circular.add (ha : Circular a₀) (hb : Circular a₁) : Circular (a₀+a₁) :=
  ⟨ha.smooth.add hb.smooth,ha.per.add hb.per⟩

lemma tensor_ok (hF : Radial F) (ha : Circular a₀) : rapidWave (tensor F a₀) := by
  have hu := hF.rapid
  have hw : ContDiff ℝ ∞ (Function.uncurry (angular a₀)) := ha.smooth.comp contDiff_snd
  exact ⟨hu.1.mul hw,fun z => (hu.2.1 z).mul ha.per,
    fun i j => (bounds hu j).mul (circle_bound ha.smooth ha.per) hu.1 hw i⟩

lemma Radial.first (hF : Radial F) : Radial (deriv F) := by
  refine ⟨(contDiff_infty_iff_deriv.mp hF.reg).2,?_⟩
  have he : dz (axial F) = axial (deriv F) := funext fun z => funext fun x =>
    ((hF.reg.differentiable (by simp) z).hasDerivAt.ofReal_comp).deriv
  rw [← he]
  exact dz_rapid hF.rapid

lemma tensor_x (F : Line) (ha : Circular a₀) : dx (tensor F a₀) = tensor F (deriv a₀) := by
  funext z x
  exact (((ha.diff x).hasDerivAt).const_mul (F z:ℂ)).deriv

lemma monotone_norm (hf : rapidWave f) (hg : rapidWave g)
    (hh : ∀ z x, ‖f z x‖ ≤ c*‖g z x‖) : waveNorm f ≤ c * waveNorm g := by
  have hu := read (Meridian.mem hf)
  have hv := read (Meridian.mem hg)
  rw [hu.normalized,hv.normalized,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu,hv] with p hp hq
  rw [hp,hq]
  exact hh p.1 p.2

lemma tensor_bound (hF : Radial F) (ha : Circular a₀) (hb : ∀ x, ‖a₀ x‖ ≤ c) :
    waveNorm (tensor F a₀) ≤ c*waveNorm (axial F) := by
  apply monotone_norm (tensor_ok hF ha) hF.rapid
  intro z x
  rw [tensor,Pi.mul_apply,Pi.mul_apply,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)


end Corner.Carrier

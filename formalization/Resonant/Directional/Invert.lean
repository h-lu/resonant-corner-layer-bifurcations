module
public import Resonant.Directional.Operators
public import Resonant.Germ.Powers

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away RankOne
variable {ι X Y Z W : Type} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {R : Regime ι} {D : ι → Set X} {τ : X → ℝ} {n k : ℕ}
  {f g : ι → ℝ → X → ℝ → Y} {u : ι → ℝ → X → ℝ → Z}


variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {G : A → A}
    {p : ι → ℝ → X → ℝ → A}

def LocalInverse (G : A → A) (y : A) :=
  ∀ᶠ u in 𝓝 y, ContDiffAt ℝ ∞ G u ∧ G u * u = 1 ∧ u * G u = 1

lemma inverse_deriv {y : ℝ} {F : ℝ → A} (h : DifferentiableAt ℝ F y)
    (hg : LocalInverse G (F y)) :
    deriv (fun t => G (F t)) y = -(G (F y) * deriv F y * G (F y)) := by
  have hi := hg.self_of_nhds
  have ht : DifferentiableAt ℝ (fun t => G (F t)) y :=
    (hi.1.differentiableAt (by simp)).comp _ h
  have he : (fun t => F t * G (F t)) =ᶠ[𝓝 y] fun _ => (1:A) :=
    (h.continuousAt.eventually hg).mono fun _ hu => hu.2.2
  have hd := ((h.hasDerivAt.fun_mul ht.hasDerivAt).congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_const y 1)
  have hh := congrArg (fun z => G (F y) * z) hd
  simp only [mul_add,← mul_assoc,hi.2.1,one_mul,mul_zero] at hh
  exact eq_neg_of_add_eq_zero_left (add_comm .. |>.trans hh)

lemma Jets.invert (h : Jets R D τ n p)
    (hg : ∀ᶠ z in (across R D).l, LocalInverse G (start (obs τ p) z))
    (hb : Cost (across R D) false (fun z => G (start (obs τ p) z))) :
    Jets R D τ n (fun i a x t => G (p i a x t)) := by
  have hs := h.base.stable (P := fun _ y => LocalInverse G y)
    (hg.mono fun _ hz => eventually_eventually_nhds.mpr hz)
  induction n with
  | zero =>
    refine Jets.zero ?_ (h.base.transform (G := G)
      (hg.mono fun _ hz => hz.self_of_nhds.1.of_le (by simp)) hb ?_)
    · filter_upwards [h.reg,hs] with i hi hj
      filter_upwards [hi,hj] with a ha hb x hx
      exact ContDiffAt.comp (f := p i a x) (τ x) (hb _ hx).self_of_nhds.1 (ha _ hx)
    · apply (Corner.Germ.neg_cost ((hb.mul h.base.var).mul hb)).congr
      filter_upwards [hg,h.base.diff] with z hz hd
      exact inverse_deriv hd.differentiableAt hz
  | succ n ih =>
    have h₀ := ih h.down
    apply h₀.build
    apply ((h₀.mul h.next).mul h₀).neg.congr
    filter_upwards [h.reg,hs] with i hi hj
    filter_upwards [hi,hj] with a ha hb x hx
    filter_upwards [nearby (ha _ hx),(ha _ hx).continuousAt.eventually
      (eventually_eventually_nhds.mpr (hb _ hx))] with t ht he
    exact inverse_deriv ht he

lemma Jets.inv {r : ι → ℝ → X → ℝ → ℝ} (h : Jets R D τ n r)
    (hg : ∀ᶠ z in (across R D).l, start (obs τ r) z ≠ 0)
    (hb : Cost (across R D) false (fun z => (start (obs τ r) z)⁻¹)) :
    Jets R D τ n (fun i a x t => (r i a x t)⁻¹) := by
  apply h.invert (G := fun y => y⁻¹) _ hb
  filter_upwards [hg] with z hz
  exact (isOpen_ne_fun continuous_id continuous_const).eventually_mem hz |>.mono fun _ h₁ =>
    ⟨contDiffAt_id.inv h₁,inv_mul_cancel₀ h₁,mul_inv_cancel₀ h₁⟩

lemma Jets.inverse [CompleteSpace Y] {T : ι → ℝ → X → ℝ → Y →L[ℝ] Y}
    (h : Jets R D τ n T)
    (hg : ∀ᶠ z in (across R D).l, (start (obs τ T) z).IsInvertible)
    (hb : Cost (across R D) false (fun z => (start (obs τ T) z).inverse)) :
    Jets R D τ n (fun i a x t => (T i a x t).inverse) := by
  refine Jets.invert (A := Y →L[ℝ] Y) (p := T) (G := ContinuousLinearMap.inverse) h ?_ hb
  filter_upwards [hg] with z hz
  filter_upwards [hz.eventually_nhds] with V hv
  refine ⟨hv.contDiffAt_map_inverse,?_,?_⟩
  · exact ContinuousLinearMap.ext fun _ => hv.inverse_apply_eq.mpr rfl
  · exact ContinuousLinearMap.ext fun _ => (hv.inverse_apply_eq.mp rfl).symm
end Corner.Directional

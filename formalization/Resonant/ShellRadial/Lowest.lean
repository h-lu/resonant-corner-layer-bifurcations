module
public import Resonant.ShellRadial.Transform

@[expose] public noncomputable section
namespace Corner.ShellRadial
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}

lemma rad_nonneg (N : ℕ) (hf : ∀ r ∈ interiorR, 0 ≤ f r) : 0 ≤ radialInt N f := by
  rw [unshift]
  exact setIntegral_nonneg measurableSet_Ioo (fun r hr =>
    mul_nonneg (pow_nonneg (band_pos (inner_band hr)).le _) (hf r hr))

lemma Channel.pair (hf : Channel N h L V₀ μ f) (g : Line) :
    radialInt N (op N h L V₀ f * g) = μ * radialInt N (f*g) := by
  rw [← rad_smul]
  exact rad_congr N fun r hr => by
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hf.eqn r hr,mul_assoc]

lemma UnitState.energy_eq (hf : UnitState N h L V₀ μ f) : energy N h L V₀ f = μ := by
  rw [energy,hf.pair,hf.unit,mul_one]

lemma Channel.lower (hf : Channel N h L V₀ μ f) (hp : ∀ r ∈ band, 0 < f r)
    (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band) (hg : Profile g) :
    μ * radialInt N (g*g) ≤ energy N h L V₀ g := by
  let u := g/f
  have hu := hg.div hf.toProfile (fun r hr => (hp r hr).ne')
  have he : EqOn (f*u) g interiorR := fun r hr => mul_div_cancel₀ _ (hp r (inner_band hr)).ne'
  have h₂ : EqOn (f * (f*(u*u))) (g*g) interiorR := by
    intro r hr
    rw [show f * (f*(u*u)) = (f*u)*(f*u) by ring]
    exact congrArg (fun y : ℝ => y*y) (he hr)
  rw [← energy_congr he,transform hN hh hc hf.toProfile hu,hf.pair,rad_congr N h₂]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (rad_nonneg N fun _ _ => mul_self_nonneg _))

theorem lowest (hN : 2 ≤ N) (hh : 0 < h) (hV : radialPotential (R h) h V₀)
    (hc : ContinuousOn V₀ band) (hf : UnitState N h (h^2 * eigen N l) V₀ μ f)
    (hp : ∀ r ∈ band, 0 < f r) (hY : Solid l Y) (hu : Angular.br Y Y = 1) :
    LowestRadial R h Y (angularLift f Y) := by
  refine ⟨⟨f,fun _ hr => hp _ (inner_band hr),fun _ _ => rfl⟩,μ,hf.mode hN hh hV hY hu,?_⟩
  intro c g hg
  have ha := retrieve hN hh hV hc hY hu hg
  have h := hf.lower hp hN hh hc ha.toProfile
  rwa [ha.unit,mul_one,ha.energy_eq] at h


end Corner.ShellRadial

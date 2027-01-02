module
public import Resonant.PulseMatch.Start

@[expose] public noncomputable section
namespace Corner.PulseMatch
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : Setting v B.d p R₁ W₁)


lemma from_jet {F : Controls → Field N} (hF : SquareJet d F 0 a) (hx : x ∈ d.closed) :
    Bound (fun r => F r x) a := by
  simp only [SquareJet,norm_iteratedFDeriv_zero] at hF
  intro r hr
  refine ⟨(hF r hr).2.1 x hx,fun u hu => ?_⟩
  obtain ⟨w,hw,he⟩ := (hF r hr).2.2 u hu
  exact ⟨_,hw.2.1.1 x hx,he x hx⟩

lemma weight_shrink (hd : Geometry d) (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed,
      c*weight d h x + |2/h| * (4*h^2) ≤ (h^2)⁻¹ := by
  obtain ⟨M,hM⟩ := hd.compact.exists_bound_of_continuousOn (PulsePrep.cont hd.gap_smooth)
  have he : Tendsto (fun h : ℝ => (c*(h+M)+8*h^2)*h) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((t.add_const M).const_mul c).add ((t.pow 2).const_mul 8)).mul t
  filter_upwards [he.eventually (Iic_mem_nhds zero_lt_one),eventually_mem_nhdsWithin]
    with h hi hp x hx
  have hh : 0 < h := hp
  have hq : |d.q x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x hx
  rw [weight,abs_of_pos (by positivity : 0 < 2/h),← one_div,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (show (c*(h+M)+8*h^2)*h ≤ 1 from hi)
  field_simp
  nlinarith

include q₀

lemma adjusted_weight :
    ∀ᶠ i in atTop, ∀ h ∈ grid p.H i, ∀ x ∈ B.d.closed,
      Bound (fun r => currentZ p B.d A₀ i h r x) ((h^2)⁻¹) := by
  obtain ⟨c,hc,C,hC,h⟩ := q₀.baseline.ref.2.2.1
  have hh := q₀.built.1
  filter_upwards [grid_soon hh h,grid_soon hh (weight_shrink B.ok hC)] with i hi hm h hb x hx
  have hz : ‖Z B.d V h x‖ ≤ C * weight B.d h x := by
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hi h hb _ hx).2
  have h₀ := from_jet (PulseLine.size q₀.past hb) hx
  have h₁ : p.H i ^ 2 ≤ 4*h^2 := (pow_le_pow_left₀ (hh.1 i).le
    (show p.H i ≤ 2*h by linarith [hb.1]) 2).trans_eq (by ring)
  apply (((Bound.const hz).add (scale (h₀.mono h₁) (2/h))).mono (hm h hb _ hx)).congr
  intro r u _ _
  refine .of_forall fun t => ?_
  rw [current q₀ hb,Z,Z,base,Pi.add_apply,Pi.add_apply]
  ring



include c₀

lemma common_weight :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ B.d.closed,
      Bound (fun r => fullZ p B.d R₁ D h r x) ((h^2)⁻¹) := by
  obtain ⟨c,hc,C,hC,h⟩ := c₀.weights
  filter_upwards [h,weight_shrink B.ok hC] with h hi hm x hx
  apply Bound.mono (a := C*weight B.d h x) _ ((le_add_of_nonneg_right (by positivity)).trans (hm _ hx))
  apply Bound.real.mpr
  intro r hr
  have hu := (hi _ (subset_wide p B.d ⟨_,hr,rfl⟩) D q₀.label x hx).2 0 (by omega)
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] at hu
  refine ⟨hu.1,fun u h₁ => ?_⟩
  simp only [fullZ,q₀.terms.line B.d hr h₁]
  exact hu.2 _ ⟨_,h₁,rfl⟩

theorem coefficient :
    ∀ᶠ i in atTop, ∀ h ∈ grid p.H i, ∀ x ∈ B.d.closed,
      Bound (fun r => secant p B.d A₀ R₁ D i h r x) ((h^2)⁻¹) := by
  filter_upwards [adjusted_weight q₀,grid_soon q₀.built.1 (common_weight q₀ c₀)]
    with i hi he h hb x hx
  have hz := scale ((hi h hb x hx).add (he h hb x hx)) (1/2)
  rw [abs_of_pos (show (0:ℝ) < 1/2 by norm_num),
    show 1/2*((h^2)⁻¹+(h^2)⁻¹) = (h^2)⁻¹ by ring] at hz
  exact hz.congr fun _ _ _ _ => .of_forall fun _ => by unfold secant; ring


end Corner.PulseMatch

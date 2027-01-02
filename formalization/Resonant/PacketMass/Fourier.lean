module
public import Resonant.PacketLift.Field

@[expose] public noncomputable section
namespace Corner.PacketMass
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N}   {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}
open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}
open ChartDomain
variable {δ₂ : Data 2} {δ₃ : Data 3} {Y₂ : ℝ → ℝ → E 2} {Y₃ : ℝ → ℝ → E 3}
  {β₂ : Field 2} {β₃ : Field 3} {L₂ : Slot → E 2} {L₃ : Slot → E 3}
  {s₂ : E 2} {s₃ : E 3} {G : Field N}
variable {u₁ u₂ : Field N} {V₁ V₂ : Fin l → Slot → ℝ} {F₁ F₂ : Slot → ℝ}
open ChartMeasure Locality
variable {W₁ : Slot → ℝ} {u : Packet l} {ξ : E n} {e : Fin n → Packet l}
  {ψ : Field N} {Λ : Fin n → Field N} {m : ℤ} {φ₀ : ℝ}
open PacketLift Meridian
variable {v w : Packet l} {J : Finset ℤ} {a₁ a₂ : Wave} {m' : ℤ}


abbrev Total := (ℝ × ℝ) × ℝ
abbrev μ := meridianMeasure.prod circleMeasure
def point (p : Total) : Slot := (p.1.1,p.1.2,p.2)

lemma mean_eq (hi : Integrable (F₁ ∘ point) μ) :
    mean F₁ = (∫ x, F₁ (point x) ∂μ) / period^2 := by
  have he := measurePreserving_prodAssoc (volume : Measure ℝ) circleMeasure circleMeasure
  have hu : Integrable F₁ ((volume : Measure ℝ).prod (circleMeasure.prod circleMeasure)) :=
    (he.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hi
  have ht := he.integral_comp' F₁
  refine congrArg (· / period^2) ?_
  refine Eq.trans ?_ ht.symm
  rw [integral_prod_symm _ hu,integral_prod _ hu.integral_prod_right]
  rfl

def term (a : Wave) (m : ℤ) (x : Total) : ℂ :=
  harm m x.2 * a x.1.1 x.1.2

def pair (a b : Wave) (m n : ℤ) (x : Total) : ℂ :=
  star (term a m x) * term b n x

lemma pair_eq (a b : Wave) (m n) : pair a b m n =
    fun p : Total => Function.uncurry (Meridian.prod a b) p.1 *
      (star (harm m p.2) * harm n p.2) := by
  funext p
  simp [pair,term,Function.uncurry,Meridian.prod]
  ring

lemma harm_int (m n : ℤ) : Integrable (fun x => star (harm m x) * harm n x) circleMeasure :=
  (((harm_smooth m).continuous.star.mul (harm_smooth n).continuous).continuousOn.integrableOn_compact
    (isCompact_Icc (a := 0) (b := period))).mono_set Ico_subset_Icc_self

lemma pair_int (ha : rapidWave a₁) (hb : rapidWave a₂) (m n : ℤ) :
    Integrable (pair a₁ a₂ m n) μ := by
  rw [pair_eq]
  exact (prod_int (Meridian.mem ha) (Meridian.mem hb)).mul_prod (harm_int m n)

lemma orth (ha : rapidWave a₁) (hb : rapidWave a₂) (m n : ℤ) :
    (∫ p, pair a₁ a₂ m n p ∂μ) =
      if m = n then (period:ℂ)^2 * bracket a₁ a₂ else 0 := by
  rw [pair_eq]
  change (∫ p : Total, Function.uncurry (Meridian.prod a₁ a₂) p.1 *
    (fun t => star (harm m t) * harm n t) p.2 ∂meridianMeasure.prod circleMeasure) = _
  refine (integral_prod_mul (μ := meridianMeasure) (ν := circleMeasure)
    (Function.uncurry (Meridian.prod a₁ a₂)) (fun t => star (harm m t) * harm n t)).trans ?_
  change _ * (∫ t in Ico 0 period, star (harm m t) * harm n t) = _
  rw [harm_orth]
  split
  · change (∫ p, Meridian.prod a₁ a₂ p.1 p.2 ∂meridianMeasure) * _ =
      _ * cylInt (Meridian.prod a₁ a₂)
    rw [cyl_eq (prod_int (Meridian.mem ha) (Meridian.mem hb))]
    field_simp [period_ne]
  · exact mul_zero _


end Corner.PacketMass

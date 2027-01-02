module
public import Resonant.ChartMeasure.Pieces

@[expose] public noncomputable section
namespace Corner.ChartMeasure
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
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


def mean (F : Slot → ℝ) := (∫ x in arc, ∫ φ in arc, ∫ z : ℝ, F (z,x,φ)) / period^2

def mass (V W : Fin l → Slot → ℝ) := ∑ j, mean (V j * W j)

structure Transform (δ : Data N) (Γ : Set (E N)) (P₀ : Feet N l) (𝓜 : Fin l → Cylinder)
    (ε h : ℝ) (u : Field N) (V : Fin l → Slot → ℝ) : Prop where
  cont : ContinuousOn u δ.closed
  off : ∀ x ∈ δ.Ω, x ∉ Locality.band δ Γ ε → u x = 0
  radial : ∀ j p, Rlog h ≤ |p.1| → V j p = 0
  chart : ∀ j p, |p.1| < ε →
    V j (compress (𝓜 j) h p) = (𝓜 j).U p.1 p.2.1 * u (tube δ (P₀ j) p)

lemma change_axis {F G : ℝ → ℝ} (hh : 0 < h) (ha : 0 < a)
    (he : ∀ z, G z = a * (Ioo (-ε) ε).indicator F (h * a * z)) :
    (∫ t in Ioo (-ε) ε, F t) = h * ∫ z, G z := by
  rw [funext he,integral_const_mul,Measure.integral_comp_mul_left,
    integral_indicator measurableSet_Ioo,smul_eq_mul,abs_of_pos (inv_pos.mpr (mul_pos hh ha))]
  field_simp

lemma stretch (hh : 0 < h) (hm : Strip.Frame M)
    (he : ∀ p : Slot, F₂ p =
      M.a p.2.1 * (Ioo (-ε) ε).indicator (fun t => F₁ (t,p.2)) (h*M.a p.2.1*p.1)) :
    raw ε F₁ / (period^2 * h) = mean F₂ := by
  have hh' (x φ : ℝ) : (∫ t in Ioo (-ε) ε, F₁ (t,x,φ)) =
      h * ∫ z, F₂ (z,x,φ) := change_axis hh (hm.pos x) (fun z => he (z,x,φ))
  unfold mean raw
  simp_rw [hh',integral_const_mul]
  have hp := Meridian.positive
  field_simp


end Corner.ChartMeasure

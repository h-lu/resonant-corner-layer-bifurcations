module
public import Resonant.ChartMeasure.Transport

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


def form (β u w : Field N) : Field N := fun x => u x * w x / β x ^ 2

namespace Transform

lemma scaled (H : Fit δ (P₀ j) (𝓜 j) β ε h) (hu : Transform δ Γ P₀ 𝓜 ε h u₁ V₁)
    (hp : |p.1| ≤ 2 * Rlog h) :
    V₁ j p = Strip.valU (𝓜 j) h (CylinderOp.pairOf p) *
      u₁ (place (𝓜 j) (tube δ (P₀ j)) h p) := by
  have hh := hu.chart j _ (H.inner p hp)
  rw [compact_expand H.valid] at hh
  exact hh

lemma pull_product (H : Fit δ (P₀ j) (𝓜 j) β ε h)
    (hu : Transform δ Γ P₀ 𝓜 ε h u₁ V₁) (hv : Transform δ Γ P₀ 𝓜 ε h u₂ V₂) (p : Slot) :
    (V₁ j * V₂ j) p = (𝓜 j).a p.2.1 * (Ioo (-ε) ε).indicator
      (fun t => pull δ (P₀ j) (𝓜 j) (form β u₁ u₂) (t,p.2)) (h*(𝓜 j).a p.2.1*p.1) := by
  let M := 𝓜 j
  let q := CylinderOp.scalePoint M h p
  by_cases hq : |q.1| < ε
  · rw [indicator_of_mem (abs_lt.mp hq)]
    have hf := hu.chart j q hq
    have hg := hv.chart j q hq
    have he : compress M h q = p := compact_expand H.valid _
    rw [he] at hf hg
    change V₁ j p * V₂ j p = M.a q.2.1 * pull δ (P₀ j) M (form β u₁ u₂) q
    have hb := (H.bounds _ hq.le q.2.1).1
    have hc := (H.bounds _ hq.le q.2.1).2
    have hh := CylinderOp.weight_eq H.frame hc hb
    rw [hf,hg,pull,form,H.weights q hq.le]
    change M.U q.1 q.2.1 * _ * (M.U q.1 q.2.1 * _) =
      M.a q.2.1 * (CylinderOp.jac M q.1 q.2.1 * (_ / (M.b q.1 q.2.1)^2))
    unfold M
    rw [← mul_assoc ((𝓜 j).a _),← hh]
    field_simp
  · have h₀ : Rlog h ≤ |p.1| := by
      by_contra! ht
      exact hq (H.inner p (ht.le.trans (by linarith [H.valid.log])))
    have hn : h*(𝓜 j).a p.2.1*p.1 ∉ Ioo (-ε) ε := fun ha => hq (abs_lt.mpr ha)
    rw [indicator_of_notMem hn,Pi.mul_apply,hu.radial _ _ h₀,zero_mul,mul_zero]

theorem pairing (A : Assembly ν δ Γ U P₀ 𝓜 β) (he : ε < δ.r₀) (hh : 0 < h)
    (H : ∀ j, Fit δ (P₀ j) (𝓜 j) β ε h) (hu : Transform δ Γ P₀ 𝓜 ε h u₁ V₁)
    (hv : Transform δ Γ P₀ 𝓜 ε h u₂ V₂) :
    weighted δ β (density N) h u₁ u₂ = mass V₁ V₂ := by
  have hb : ContinuousOn β δ.closed := fun x hx => (A.weight.1 _ hx).continuousAt.continuousWithinAt
  have hg : ContinuousOn (form β u₁ u₂) δ.closed :=
    (hu.cont.mul hv.cont).div (hb.pow _) fun _ hx => pow_ne_zero _ (A.weight.2.1 _ hx).ne'
  have hz : ∀ x ∈ δ.Ω, x ∉ Locality.band δ Γ ε → form β u₁ u₂ x = 0 := by
    intro x hx ho
    simp [form,hu.off x hx ho]
  have ht : weighted δ β (density N) h u₁ u₂ = density N h * ∫ x in δ.Ω, form β u₁ u₂ x := by
    rw [← integral_const_mul,weighted]
    exact integral_congr_ae (Eventually.of_forall fun _ => by unfold form; ring)
  rw [ht,piecewise A he (fun j => (H j).toWidth) hh hg hz,mass]
  exact Finset.sum_congr rfl fun j _ => stretch hh (H j).frame (pull_product (H j) hu hv)
end Transform


end Corner.ChartMeasure

module
public import Resonant.PulseMatch.Wide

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


/-- The common bounds are requested on the doubled box. This keeps both signs
of each unit variation available, including at vertices of the original box. -/
structure Setting (v : Normal) (d : Data N) (p : Pulses N) (R : Refs N) (W : Jets N) : Prop where
  bounds : ∃ χ χb b, ReferenceBounds v (wide p d) (fun _ => directions p d) R W χ χb b
  recovery : UniformRecovery (wide p d) R
  spectral : UniformLocalSpectrum (wide p d) R R

namespace Setting
variable (c₀ : Setting v d p R₁ W₁)
include c₀

lemma restrict :
    ∃ χ χb b, ReferenceBounds v (dataSet p d) (fun _ => directions p d) R₁ W₁ χ χb b ∧
      UniformRecovery (dataSet p d) R₁ ∧ UniformLocalSpectrum (dataSet p d) R₁ R₁ := by
  obtain ⟨χ,χb,b,hb⟩ := c₀.bounds
  have hs := subset_wide p d
  exact ⟨χ,χb,b,Tail.restrict_bounds hb hs (fun _ _ => Subset.rfl),
    Tail.recovery c₀.recovery hs,Tail.locality c₀.spectral hs⟩

lemma common : CommonRegularity (wide p d) (fun _ => directions p d) R₁ W₁ :=
  let ⟨_,_,_,hb⟩ := c₀.bounds
  hb.1.1

lemma at_mean {g : Field N} (hl : Label d D) (hg : d.mean g ∈ wide p d) :
    Reference v (d.mean g) D (R₁ (d.mean g) D) ∧
    Corner.Expansion v (d.mean g) D (R₁ (d.mean g) D) (W₁ (d.mean g) D) := by
  obtain ⟨_,_,_,hb⟩ := c₀.bounds
  have h := hb.1.2.1 _ hg D hl
  exact ⟨h.1,h.2.1⟩

lemma errors : UniformExpansion (wide p d) (fun _ => directions p d) R₁ W₁ :=
  let ⟨_,_,_,hb⟩ := c₀.bounds
  hb.2.2.2.2.2.1

lemma potential : UniformPotential (wide p d) (fun _ => directions p d) R₁ :=
  let ⟨_,_,_,hb⟩ := c₀.bounds
  hb.2.2.2.1

lemma residual : UniformResidual (wide p d) (fun _ => directions p d) R₁ :=
  let ⟨_,_,_,hb⟩ := c₀.bounds
  hb.2.1

lemma weights : UniformWeights (wide p d) (fun _ => directions p d) R₁ :=
  let ⟨_,_,_,hb⟩ := c₀.bounds
  hb.2.2.1

lemma unique (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hr : ρ < d.r₀) (hf : PulseFamily d D U γ ρ Y₀ p) (ht : Terms p)
    (hV : Reference v d D V) (hM : Corner.Expansion v d D V M)
    {e : Data N} (he : e ∈ wide p d) (k : ℕ) (hy : y ∈ D) :
    M k y = W₁ e D k y := by
  obtain ⟨r,hu,rfl⟩ := he
  have hg := wide_mean hd hf ht hu
  have hm := (Means.jets hd hl hr hg).2
  have hh := c₀.at_mean (g := (twice p d r).p) hl ⟨r,hu,rfl⟩
  have hq : Linked v d (twice p d r) D V (R₁ (twice p d r) D) :=
    ⟨hd,Means.mean_geometry hd hg.1,hl,hl,fun _ _ _ => rfl,hm,hV,hh.1⟩
  exact hq.coefficients hv hM hh.2 k y hy

end Setting


end Corner.PulseMatch

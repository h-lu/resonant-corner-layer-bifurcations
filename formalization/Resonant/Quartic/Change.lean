module
public import Resonant.Quartic.Plane

@[expose] public noncomputable section
namespace Corner.Quartic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}


lemma eliminate {p q r t x y : ℂ}
    (ha : α*p + β*q = 1) (hb : γ*p + μ*q = 0)
    (hc : γ*r + μ*t = 1) (hx : α*x + β*y = 0) (hy : γ*x + μ*y = 0) :
    x = 0 ∧ y = 0 := by
  have hd : α*μ - β*γ ≠ 0 := by
    intro h
    have ht : μ = 0 := by linear_combination β * hb - μ * ha + p * h
    have hr : γ = 0 := by linear_combination α * hb - γ * ha - q * h
    simp [ht,hr] at hc
  constructor
  · apply mul_left_cancel₀ hd
    linear_combination μ * hx - β * hy
  apply mul_left_cancel₀ hd
  linear_combination α * hy - γ * hx

lemma change (E : Duo e d) (G : Duo ξ ζ)
    (he : Spans ξ ζ e) (hd : Spans ξ ζ d) (hf : Perp e d f) : Perp ξ ζ f := by
  obtain ⟨α,β,h₁⟩ := he
  obtain ⟨γ,μ,h₂⟩ := hd
  have ha := (combine E.fst G.fst G.snd α β).symm.trans
    ((congrArg (bracket e) h₁.symm).trans E.left_norm)
  have hb := (combine E.fst G.fst G.snd γ μ).symm.trans
    ((congrArg (bracket e) h₂.symm).trans E.orth)
  have hc := (combine E.snd G.fst G.snd γ μ).symm.trans
    ((congrArg (bracket d) h₂.symm).trans E.right_norm)
  have hx := (perp_iff hf.1 E.fst).mpr hf.2.1
  have hy := (perp_iff hf.1 E.snd).mpr hf.2.2
  rw [h₁,combine hf.1 G.fst G.snd] at hx
  rw [h₂,combine hf.1 G.fst G.snd] at hy
  obtain ⟨hu,hv⟩ := eliminate ha hb hc hx hy
  exact ⟨hf.1,(perp_iff hf.1 G.fst).mp hu,(perp_iff hf.1 G.snd).mp hv⟩

lemma Perp.test (hw : Perp e d w) (E : Duo e d) (hf : rapidWave f) :
    bracket w (Quartic.project e d f) = bracket w f := by
  rw [project,bracket_sub hw.1 hf (add_rapid (smul_rapid E.fst _) (smul_rapid E.snd _)),
    combine hw.1 E.fst E.snd,(perp_iff hw.1 E.fst).mpr hw.2.1,(perp_iff hw.1 E.snd).mpr hw.2.2]
  simp

lemma Duo.contract (E : Duo e d) (hf : rapidWave f) :
    waveNorm (Quartic.project e d f) ≤ waveNorm f := by
  have hg := E.project hf
  have hu := read (Meridian.mem hg.1)
  have hv := read (Meridian.mem hf)
  have ht := hg.test E hf
  rw [hu.bracket_eq hu,hu.bracket_eq hv,div_left_inj₀ period_ne,inner_self_eq_norm_sq_to_K] at ht
  have hd := norm_inner_le_norm (𝕜 := ℂ) (rep (Quartic.project e d f)) (rep f)
  rw [← ht,norm_pow] at hd
  simp only [RCLike.norm_ofReal,abs_norm] at hd
  rw [hu.normalized,hv.normalized]
  exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (rep f)]) (Real.sqrt_nonneg _)


end Corner.Quartic
